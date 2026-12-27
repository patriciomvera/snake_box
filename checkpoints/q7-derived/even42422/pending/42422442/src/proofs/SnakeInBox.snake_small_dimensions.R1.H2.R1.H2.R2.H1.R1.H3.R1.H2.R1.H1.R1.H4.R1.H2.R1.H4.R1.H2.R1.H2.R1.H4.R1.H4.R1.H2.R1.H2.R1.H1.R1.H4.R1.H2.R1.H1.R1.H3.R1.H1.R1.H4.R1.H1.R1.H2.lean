import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s37273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 9002758795676143108132) (lf 57349)) (node (lf 11745419399) (lf 918834384642531382) (lf 11745419399) (lf 11745419399)) (node (lf 1040447) (lf 698136016963354636) (lf 1040447) (lf 1040447)) (node (lf 761885) (lf 1130534364192292972) (lf 761885) (lf 761885))) (node (node (lf 13355835527) (lf 3195205) (lf 7674737355146901635140) (lf 13355835527)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 1130504671472320532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 8707908112678497615880) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 7822230218754297856024) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306155323589) (lf 2097307) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 101165002326036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301653) (lf 954870333587488792) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 7379517383576880857140) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364884) (lf 891813891691561016) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 130852890460196) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1204359) (lf 3408159) (lf 7674728331454972461094) (lf 1204359)) (node (lf 15637880999) (lf 918844280247222307) (lf 15637880999) (lf 15637880999)) (node (lf 106115691389105) (lf 936833944040112140) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095056) (lf 5534689829625983565832) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13490004101) (lf 3359063) (lf 9076870048736472842308) (lf 13490004101)) (node (lf 61026049810471) (lf 100067638165556) (lf 61026049810471) (lf 61026049810471)) (node (lf 7047028805) (lf 16845553686) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 114358605185036) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 11543273516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 7895981168451274506268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449698319) (lf 1130534359360454692) (lf 7449698319) (lf 7449698319)) (node (lf 7315529777) (lf 1153035863748902932) (lf 7315529777) (lf 7315529777))) (node (node (lf 101165338640520) (lf 918820090991370268) (lf 101165338640520) (lf 101165338640520)) (node (lf 499755) (lf 9371864823832450269238) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 936856485035114564) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753864818872) (lf 129754184122416) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 7231952435987167510576) (lf 4630618117)) (node (lf 1044936280432230536) (lf 1144030862041055299) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630403) (lf 10403037198) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 108860778528776) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 3162467) (lf 1153049061915164752) (lf 42333143932939)) (node (lf 8781505959783715651750) (lf 112163071557696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035209) (lf 1130531059885998102) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908937) (lf 1153049057351761932) (lf 1908937) (lf 1908937))) (node (node (lf 117110136283269) (lf 13690830915) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 9371756731943835041836) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 1044926383417786406) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 9076536757075279380502) (lf 2007157) (lf 2007157))) (node (node (lf 19193643030) (lf 918841537910636588) (lf 19193643030) (lf 19193643030)) (node (lf 1400987) (lf 698136016694919176) (lf 1400987) (lf 1400987)) (node (lf 6510157849) (lf 1044943975603830854) (lf 6510157849) (lf 6510157849)) (node (lf 141304358887647) (lf 127556503011396) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 8781713125362212110384) (lf 1006706695)) (node (lf 59926403964941) (lf 123155503644696) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377247941) (lf 1071941932995690510) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 8781478916191355863048) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828892453707908) (lf 3195253) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 42336231399437) (lf 12349300792) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 8781388847497343172622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546404981246148614) (lf 734172511369134104) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 9371756733043346669614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8929188018558074372242) (lf 891809493645049904) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975162423) (lf 1153029266813255702) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12148121765) (lf 819754099167117364) (lf 12148121765) (lf 12148121765)) (node (lf 12953559213) (lf 891797947497889800) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1130534362313244752) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 135253889826896) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 3522835) (lf 1153022670682914852) (lf 548871)) (node (lf 15503515783) (lf 1144014371850010678) (lf 15503515783) (lf 15503515783)) (node (lf 12819292335) (lf 10403020812) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1130537662861443182) (lf 14832804045) (lf 14832804045))) (node (node (lf 7305658333200028598407) (lf 3211591) (lf 9002902928456405270596) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 117659287601196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 936833944576983060) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 9003074032256896827400) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299813) (lf 7527136356769936703512) (lf 64325524299813) (lf 64325524299813)) (node (lf 130305886822541) (lf 792723704772952100) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 127553281785876) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825410071) (lf 1143997876692082712) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 7527136372163099492404) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 1130531062167699512) (lf 1761367) (lf 1761367)) (node (lf 16577896633) (lf 101166210285606) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1153029267886997542) (lf 1335435)) (node (lf 15637815461) (lf 963880284506996808) (lf 15637815461) (lf 15637815461)) (node (lf 141300197695665) (lf 1130533258238197772) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589652176) (lf 1153002877594271752) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1006739467) (lf 3359067) (lf 1153035867104346182) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416009) (lf 1130494776001740822) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 17181016076) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 12080930868) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 7527172387765978988572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1504262754050555918) (lf 140748495478820) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657384043480219696) (lf 96767089967126) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1269899) (lf 963856087936163868) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 7896107289032050409536) (lf 1564861) (lf 1564861)) (node (lf 1108003719927611542) (lf 1062957274601717828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208914994790492) (lf 17181311024) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 7305793455477668479024) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1144031966183538774) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412161093) (lf 747682759824424974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 130851011411976) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3178857) (lf 1153052360450097232) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 139650862661696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 1098963531296833558) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 8781316789903305113614) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230218758660702340) (lf 14228676692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097864) (lf 1071947981182058534) (lf 15034097864) (lf 15034097864)) (node (lf 7852433461) (lf 7305658333195195957270) (lf 7852433461) (lf 7852433461))) (node (node (lf 319523) (lf 810743601377476654) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 1130485978969063432) (lf 1548349) (lf 1548349)) (node (lf 1549291054145536024) (lf 1071965573368102982) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445881521099734106302) (lf 17181474884) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 7305793459875714990136) (lf 1543626759)) (node (lf 59926672416781) (lf 98966515908636) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 140747891392526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239499) (lf 3252619) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 6346382606463792283672) (lf 12148170899) (lf 12148170899)) (node (lf 51132458639373) (lf 13288824902) (lf 51132458639373) (lf 51132458639373)) (node (lf 1067481769849749676) (lf 7305793436785970806798) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879239) (lf 774702703288090648) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 7822239238048180518958) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852433477) (lf 1044931880975925296) (lf 7852433477) (lf 7852433477)) (node (lf 13798700558169410289718) (lf 8781541974282720559126) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15369412773) (lf 900818886352986164) (lf 15369412773) (lf 15369412773)) (node (lf 12684992669) (lf 1044920334828765192) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 140751448268880) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 1153049058962374692) (lf 548883)) (node (lf 11879637157) (lf 900825483422752832) (lf 11879637157) (lf 11879637157)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 140754334629998) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9002947964452679057476) (lf 9740205143286557491204)) (node (lf 8707709976289488437388) (lf 100067235512366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 1130533258775068692) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1153056753664835592) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944596496403) (lf 10200834072) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 7822338305145354944536) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132620) (lf 882795697320525860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 17181081620) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825410057) (lf 878297595318222876) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 7896107282434980642868) (lf 12416622745) (lf 12416622745)) (node (lf 7986667543) (lf 1098979474550980664) (lf 7986667543) (lf 7986667543)) (node (lf 17248985321) (lf 130853024677926) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1153030367398641702) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 954875276826345539) (lf 12416589961) (lf 12416589961)) (node (lf 1153027620231151792) (lf 1130537656284774412) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843843) (lf 6789077433839769534472) (lf 843843) (lf 843843))) (node (node (lf 9814001136676590682123) (lf 3490139) (lf 1153049061244076102) (lf 9814001136676590682123)) (node (lf 91277957943849737030778894) (lf 105565330604086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128106595147973) (lf 1130504671606538262) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 8707655913298387664908) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796951) (lf 7084333445201925619756) (lf 31339772796951) (lf 31339772796951)) (node (lf 663629) (lf 828753601303609382) (lf 663629) (lf 663629)) (node (lf 13651122103080490516530) (lf 127553416003606) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1279072875734867980) (lf 783720904101576748) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 2056381) (lf 7896161332227578953792) (lf 2056381) (lf 2056381)) (node (lf 5839167561) (lf 1098986071620747332) (lf 5839167561) (lf 5839167561)) (node (lf 1711431637323710524) (lf 127555697705016) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 8781541988576371720240) (lf 10000375941)) (node (lf 11745452171) (lf 95667712540696) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 1130504671069667342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 8707601867903835865096) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093893) (lf 3342697) (lf 1153051262549065832) (lf 112710479093893)) (node (lf 4362477615) (lf 123158724870216) (lf 4362477615) (lf 4362477615)) (node (lf 630859) (lf 140747891458070) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 96766553096206) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 14362894422) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 9371846803936382615596) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933395) (lf 1107976778201088038) (lf 5704933395) (lf 5704933395)) (node (lf 134706483601589) (lf 1153018271696814102) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368227) (lf 900815593925050414) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 1130493675550572552) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 1107994370387132486) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 130855172161606) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 9076680890955053170744) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 112160655638556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839069255) (lf 16845537300) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 8560181037701221892104) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667109314694) (lf 3187075) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308920467) (lf 7084324427007554584600) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 16846225512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 8781541969884674048014) (lf 1957999) (lf 1957999))) (node (node (lf 819738705199775878) (lf 864780748853870616) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1405154423445291032) (lf 7527136368864564609070) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 102762974726246480931749908) (lf 1071953478740197424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880247) (lf 1153035863883120662) (lf 16577880247) (lf 16577880247))) (node (node (lf 8412526040113556504708) (lf 963869282075697204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 1071941932593037320) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1071984265065775208) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 135255768875116) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1153018272770555942) (lf 1204357)) (node (lf 12416589991) (lf 954870336271843392) (lf 12416589991) (lf 12416589991)) (node (lf 1441187619047702584) (lf 882790748511567884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 140754334679156) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110511187370119) (lf 3457359) (lf 9076843027138708570180) (lf 110511187370119)) (node (lf 26941189316623) (lf 116559910174766) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 1130537656821645332) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1153003977374351372) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190542357) (lf 10469531676) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 6641602571436743295004) (lf 134702591025301) (lf 134702591025301)) (node (lf 7449747527) (lf 1044925283906158628) (lf 7449747527) (lf 7449747527)) (node (lf 7449944113) (lf 9076626827968315326484) (lf 7449944113) (lf 7449944113))) (node (node (lf 101715094446217) (lf 864776894858919964) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581241) (lf 7379562420672666271798) (lf 1581241) (lf 1581241)) (node (lf 135804116164807) (lf 140749837656120) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134952) (lf 107763951239216) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 1153049059096592422) (lf 2483101701)) (node (lf 828759099600830600) (lf 963886879429279828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 581699) (lf 698139315632504846) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 8707538817509052563464) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3408225) (lf 1153056757825585222) (lf 13624270987)) (node (lf 131403519221903) (lf 117659958689846) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 1130512368188047382) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908967) (lf 7674728317161321299980) (lf 1908967) (lf 1908967))) (node (node (lf 117110136316053) (lf 13422362691) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 891803996086911014) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 17181098006) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873428) (lf 864785697394393132) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056383) (lf 9371864833728054919240) (lf 2056383) (lf 2056383)) (node (lf 5839069209) (lf 140750642962500) (lf 5839069209) (lf 5839069209)) (node (lf 210015244632126) (lf 135252279214136) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 8781587024572645507120) (lf 13221666949)) (node (lf 26941055131685) (lf 109961363914776) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840344261) (lf 1130512367651176462) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 8707610875103090622472) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095354028164) (lf 3457393) (lf 1153052362329145452) (lf 918820095354028164)) (node (lf 12953460911) (lf 123158993305676) (lf 12953460911) (lf 12953460911)) (node (lf 13758980235) (lf 11141341222) (lf 13758980235) (lf 13758980235)) (node (lf 893005) (lf 130851414065166) (lf 893005) (lf 893005))) (node (node (lf 5838659603) (lf 15033983072) (lf 5838659603) (lf 5838659603)) (node (lf 135801968320663) (lf 9371909854331165917228) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309199059) (lf 828759098861748272) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 7305793441184017317910) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10773132750418740527108) (lf 918841538044854318) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4094009373) (lf 828747552714588168) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1044949473161969744) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 127557308317776) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 8781541992974418231352) (lf 11208302727)) (node (lf 130303739125925) (lf 139648446742556) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023044231) (lf 1130494775867523092) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 8707800026287440527368) (lf 15906676901) (lf 15906676901))) (node (node (lf 11678113926) (lf 3416479) (lf 11678113926) (lf 11678113926)) (node (lf 64325255864371) (lf 9371720692151699734552) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724082829) (lf 16846274670) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 6789077440436839301140) (lf 909359) (lf 909359))) (node (node (lf 963870386017198214) (lf 900827138058944536) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416639157) (lf 7896107279136445759534) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 1130538758212337712) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975))) (node (node (lf 10847144912193109418018) (lf 864791194952532022) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 516151) (lf 1107970729612066824) (lf 516151) (lf 516151)) (node (lf 761941) (lf 1108013062084804712) (lf 761941) (lf 761941)) (node (lf 3293449) (lf 135256305746036) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 9076545771971115532324) (lf 155653)) (node (lf 15503581351) (lf 954863187500105782) (lf 15503581351) (lf 15503581351)) (node (lf 12953575607) (lf 698139315498287116) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045))) (node (node (lf 11208417415) (lf 3293509) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575395639430) (lf 882790749048438804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 8781695088973470040072) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7084369463003828371480) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 2097403) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 107762072190996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910037) (lf 963859940656201752) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 7896026217641687826484) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 1130512370469748792) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372058511608756486326) (lf 135250937036836) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335431) (lf 3473695) (lf 8560172046994641551398) (lf 1335431)) (node (lf 15637733513) (lf 918844288233209928) (lf 15637733513) (lf 15637733513)) (node (lf 141300197744817) (lf 1044920335097200652) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668572) (lf 81372987424776) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490135177) (lf 3178841) (lf 1153055658179723332) (lf 13490135177)) (node (lf 61026049810447) (lf 105565196386356) (lf 61026049810447) (lf 61026049810447)) (node (lf 4899512329) (lf 738675561106538518) (lf 4899512329) (lf 4899512329)) (node (lf 16040911047) (lf 127552744914956) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 13087637548) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 9371720694350722990108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449665551) (lf 1098968479434702884) (lf 7449665551) (lf 7449665551)) (node (lf 7047094321) (lf 8707908119275567382548) (lf 7047094321) (lf 7047094321))) (node (node (lf 101165338624136) (lf 918841536836894748) (lf 101165338624136) (lf 101165338624136)) (node (lf 516139) (lf 7896161326730020814902) (lf 516139) (lf 516139)) (node (lf 1108007568553951430) (lf 1130517868833275972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 130853695766576) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 7305739412282139934768) (lf 2483200005)) (node (lf 1044936280432214152) (lf 1144030866671910996) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663171) (lf 16845488142) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 114358336749576) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3195235) (lf 8781713142954398154832) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 116561118134336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747652) (lf 1130533258909286422) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1153051256375050252) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 13691805772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 1130531060959739942) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679253) (lf 6494001593950499291158) (lf 7852679253) (lf 7852679253))) (node (node (lf 19193643022) (lf 954857684640038947) (lf 19193643022) (lf 19193643022)) (node (lf 2056363) (lf 1130481580922486792) (lf 2056363) (lf 2056363)) (node (lf 1549291054145634376) (lf 1130531063107223622) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304358887615) (lf 129755526299716) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 1153051258790969392) (lf 1543577607)) (node (lf 33538393350181) (lf 139648178307096) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111747289221) (lf 1130534357884059662) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1153022668803866632) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 123159664394326) (lf 3691405331) (lf 3691405331)) (node (lf 59928820162629) (lf 16845832248) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1153012773601722382) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834835) (lf 702645109250031640) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 1130512369932877872) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 7674737329858134196246) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11611185285) (lf 864790095440904244) (lf 11611185285) (lf 11611185285)) (node (lf 12953559197) (lf 1130512367248523272) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 1098992668690514000) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 17181573200) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 7305793448880598712356) (lf 155659)) (node (lf 100617059360903) (lf 1144014369366499382) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 738675560435449868) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 1108016360619688046) (lf 14832803997) (lf 14832803997))) (node (node (lf 1122313) (lf 3293511) (lf 1153030369411907652) (lf 1122313)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 1130517865612050452) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1153051256106614792) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161436819) (lf 3473791) (lf 14161436819) (lf 14161436819)) (node (lf 64324987297813) (lf 7822284261949826400280) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 1130500274499485732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663150) (lf 129752305074196) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 31337759285257) (lf 1144021517937393688) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 7822284277342989189172) (lf 12953526453) (lf 12953526453)) (node (lf 5839151175) (lf 1130533261190987832) (lf 5839151175) (lf 5839151175)) (node (lf 17249001705) (lf 107763280150566) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597579) (lf 3195173) (lf 8560181054193896308774) (lf 1597579)) (node (lf 12416491657) (lf 1008916280780783688) (lf 12416491657) (lf 12416491657)) (node (lf 869299194305118384) (lf 1071941932861472780) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 82472499068936) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3391835) (lf 8707908146763358076998) (lf 2885787659)) (node (lf 91277957880799342247591950) (lf 117659824472116) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874249) (lf 792718756635082774) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1153011673955860492) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 12215148598) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 9371846795140289593372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 140754334023716) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286173) (lf 1144003926019784732) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 9371846814931498893376) (lf 1548467) (lf 1548467)) (node (lf 1108007568553853078) (lf 1130533261996294212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 208914994790460) (lf 107764488110136) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 1153029268558086192) (lf 10000343173)) (node (lf 11745468587) (lf 1144037461594194016) (lf 11745468587) (lf 11745468587)) (node (lf 55531042086981) (lf 1130494775464869902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 135249057988616) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3211625) (lf 1153055658985029712) (lf 112710479093899)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 1044949476249747592) (lf 1130537656955863062) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 1153003977508569102) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 14362001443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 9371810775139363586092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159329734856) (lf 1130534359494672422) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 6789194535126662774806) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 352291) (lf 819750800632234030) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 10402988040) (lf 4362575925) (lf 4362575925)) (node (lf 1549291054011318296) (lf 1130534361642156102) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445881521099733975230) (lf 114362497499206) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 7674728341350577111096) (lf 2617368583)) (node (lf 59926403915789) (lf 100066027552796) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 140754333843470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239495) (lf 3277175) (lf 3154239495) (lf 3154239495)) (node (lf 16308936883) (lf 7084252369413516525592) (lf 16308936883) (lf 16308936883)) (node (lf 59928551661581) (lf 16845946950) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833036972) (lf 8560172033800502018062) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118209782161559) (lf 783715955561054232) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 7896026214343152943150) (lf 31339772813337) (lf 31339772813337)) (node (lf 5704818709) (lf 1130531061630828592) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086115580952630) (lf 1153030366324899862) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99517413499013) (lf 900827139937992756) (lf 99517413499013) (lf 99517413499013)) (node (lf 864795044384964764) (lf 1130531058946473992) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1663131) (lf 140754334384208) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 135255500439656) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 1153051257985663012) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 900827140743299136) (lf 12416508069) (lf 12416508069)) (node (lf 35738222010417) (lf 792718755963994124) (lf 35738222010417) (lf 35738222010417)) (node (lf 17114603743) (lf 1108019659154571380) (lf 17114603743) (lf 17114603743))) (node (node (lf 1188989885655097350) (lf 3490125) (lf 9076734940747651481668) (lf 1188989885655097350)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 1071941933398343700) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 81373255860236) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 10939990040) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 7896125281440327368728) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 1130511269615927332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 6789149498030877360148) (lf 7449976913) (lf 7449976913))) (node (node (lf 84122774184073) (lf 810737553593761820) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515701) (lf 9371846808334429126708) (lf 1515701) (lf 1515701)) (node (lf 65426781003799) (lf 1130537659237564472) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985273) (lf 135251071254566) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8560226090190170095654) (lf 1089541)) (node (lf 15637881009) (lf 954875284275494988) (lf 15637881009) (lf 15637881009)) (node (lf 1153027620231119024) (lf 1107970729880502284) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942187) (lf 7305586267904576503816) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3539291) (lf 8781713137456840015942) (lf 9597722763)) (node (lf 97318524510375) (lf 109963377180726) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 882790749182656534) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258185) (lf 1153018271025725452) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638441930791) (lf 7822203208151649861676) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223433) (lf 1130504672680280102) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 129752439291926) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038557708) (lf 878297596391964716) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564851) (lf 8265096213702441074752) (lf 1564851) (lf 1564851)) (node (lf 5839167513) (lf 1130537660042870852) (lf 5839167513) (lf 5839167513)) (node (lf 2089087) (lf 129754720993336) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 1153030368069730352) (lf 11074117765)) (node (lf 15772016811) (lf 98966247473176) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 882790748645785614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3285391) (lf 1153052362060709992) (lf 112711552835717)) (node (lf 4362477613) (lf 139651399532616) (lf 4362477613) (lf 4362477613)) (node (lf 876619) (lf 140754333909014) (lf 876619) (lf 876619)) (node (lf 893035) (lf 101164599672846) (lf 893035) (lf 893035))) (node (node (lf 5838675991) (lf 15033172003) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 7718232147) (lf 1130538757541249062) (lf 7718232147) (lf 7718232147)) (node (lf 16443547861) (lf 7231952421693516349462) (lf 16443547861) (lf 16443547861))) (node (node (lf 1400995) (lf 900815587818102830) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 747682759421771784) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 1130538759688732742) (lf 1810643) (lf 1810643)) (node (lf 17249067201) (lf 134153707094086) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1153029269094957112) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 116558702215196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 738675560972320788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 8707754990291166740488) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597698182) (lf 3219847) (lf 9597698182) (lf 9597698182)) (node (lf 8929043885775664726162) (lf 7527046284777389129752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 15838961772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 1153051256509267982) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 864774695835664408) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1405158271937331224) (lf 7822284274044454305838) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 134704470319301) (lf 1130534360165761072) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783975) (lf 8707908120375079010326) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 1008905283517022260) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 1130534357481406472) (lf 532543) (lf 532543)) (node (lf 794717) (lf 1130534363923857512) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 17181802604) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 7231952430489609371686) (lf 1335429)) (node (lf 11879637129) (lf 963875879145463872) (lf 11879637129) (lf 11879637129)) (node (lf 1441187619047702576) (lf 1130511268005314572) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345490641) (lf 7674476113383164837896) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490004103) (lf 3539279) (lf 1153049061109858372) (lf 13490004103)) (node (lf 61026184060967) (lf 117659421818926) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436416069) (lf 1130538756333289492) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 6715389547731715719196) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436399631) (lf 1062939682415673380) (lf 5436399631) (lf 5436399631)) (node (lf 7449747505) (lf 1153022669609173012) (lf 7449747505) (lf 7449747505))) (node (node (lf 84122707067016) (lf 878307490923020316) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526425) (lf 7822284278442500816950) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 140754334187576) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134904) (lf 108863462883376) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 1153051258119880742) (lf 4630585349)) (node (lf 1044936280432230564) (lf 963886881576763476) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 614467) (lf 1130484879860072462) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1153003977105915912) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 8707908152260916215888) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 123157516910646) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 936833944711200790) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1153030365653811212) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448841) (lf 1130512369261789222) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 6125057705276382412822) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873420) (lf 878307491996762156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 9371909869724328706120) (lf 1466539) (lf 1466539)) (node (lf 6510256201) (lf 140754334285892) (lf 6510256201) (lf 6510256201)) (node (lf 1720444884563640382) (lf 17181376568) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 8707908134668730171440) (lf 13221798021)) (node (lf 59926672416811) (lf 112160387203096) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713432342661) (lf 936833944174329870) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1153012773199069192) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460909) (lf 139651667968076) (lf 12953460909) (lf 12953460909)) (node (lf 15772246155) (lf 16845684774) (lf 15772246155) (lf 15772246155)) (node (lf 892973) (lf 135249460641806) (lf 892973) (lf 892973))) (node (node (lf 47832446984211) (lf 17046683683) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 7084360467899201519662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 1130504673351368752) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 8560172038198548529174) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10773348927599370608674) (lf 1008901984982138926) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 499757) (lf 1130504670667014152) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 1130531063778312272) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 8560226100085774745656) (lf 13355786375)) (node (lf 97318390243469) (lf 95669054717996) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 792718756500865044) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 8781587002582412951560) (lf 16443547845) (lf 16443547845))) (node (node (lf 95667109314694) (lf 3441021) (lf 95667109314694) (lf 95667109314694)) (node (lf 29140480991253) (lf 7084333434206809341976) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871749) (lf 16846323828) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735147) (lf 1153003977911222292) (lf 8523735147) (lf 8523735147))) (node (node (lf 963870385950048390) (lf 918823944382414872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 9371846805035894243374) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704470204565) (lf 140749300785200) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 114360215797796) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144907794593103878) (lf 900819991971561526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341879) (lf 1130538755527983112) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 1130538761970434152) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 17181868148) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 1153012775078117412) (lf 90119)) (node (lf 12282290311) (lf 963870386754863158) (lf 12282290311) (lf 12282290311)) (node (lf 12953575599) (lf 1130484879725854732) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 140754334613612) (lf 15101305037) (lf 15101305037))) (node (node (lf 13355901063) (lf 3342661) (lf 8707755023276515573828) (lf 13355901063)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 891797948303196180) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 9076842994153359736840) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 7527091320773662916632) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 747687708499165220) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663206) (lf 108861583835156) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 31337759301641) (lf 963853888912908312) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 9371765743541136310324) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 936849887965347896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001717) (lf 17181212708) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597575) (lf 3490079) (lf 8707745999584586399782) (lf 1597575)) (node (lf 12416589989) (lf 954873083104755784) (lf 12416589989) (lf 12416589989)) (node (lf 106115557171377) (lf 1130531059214909452) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564942032) (lf 8707529810309797806088) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900803497552822404) (lf 3211609) (lf 8560226107782356140102) (lf 900803497552822404)) (node (lf 34637770711055) (lf 109963242962996) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 1130493676490096662) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190675) (lf 11678277678) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 7379481341585722294300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1504262754050588742) (lf 1130537657895387172) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657385143260282928) (lf 1153051256911921172) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1286299) (lf 954852741669879836) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 9371900852629469298742) (lf 417835) (lf 417835)) (node (lf 999917328870719638) (lf 1044942876092203076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 134152230699056) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 9076626843361478115376) (lf 4630683653)) (node (lf 1400875) (lf 1144031964036055126) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 738675560569667598) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270128132100) (lf 3228003) (lf 9003074071839315427408) (lf 9887797121270128132100)) (node (lf 8781505959783715651726) (lf 117660629778496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936859236700815496) (lf 1071941933532561430) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1153055654421626892) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 14228414548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 9371765739143089799212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027423944) (lf 1062940781927301158) (lf 14027423944) (lf 14027423944)) (node (lf 7852679221) (lf 6789149499130388987926) (lf 7852679221) (lf 7852679221))) (node (node (lf 157234323701774) (lf 1008900885470511148) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056347) (lf 698139315229851656) (lf 2056347) (lf 2056347)) (node (lf 1549291054145634328) (lf 1062958374113345606) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140203773386943) (lf 134153572876356) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 1153055656837546032) (lf 2617319431)) (node (lf 26941055082509) (lf 94568469331996) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 1107970730014720014) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154239499) (lf 3162487) (lf 3154239499) (lf 3154239499)) (node (lf 7717969971) (lf 139652339056726) (lf 7717969971) (lf 7717969971)) (node (lf 44535388872717) (lf 13154607172) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 8781442890692871716878) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 118207768879251) (lf 774702701744513048) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7379517380278345973806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852433491) (lf 936845489918836784) (lf 7852433491) (lf 7852433491)) (node (lf 13798732086116386390102) (lf 8560181045397803286550) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15369347237) (lf 900818886352863267) (lf 15369347237) (lf 15369347237)) (node (lf 12685058221) (lf 936833943771676680) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1130537660848177232) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 129757942218856) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 1153029267752779812) (lf 548875)) (node (lf 127005875364007) (lf 1144021519950659638) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 1130493675819008012) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1130538762373087342) (lf 14832738461) (lf 14832738461))) (node (node (lf 1188963496369373188) (lf 3342663) (lf 8560226106682844512324) (lf 1188963496369373188)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 1044920335634071572) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1153052355618258952) (lf 7986864231) (lf 7986864231))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 7896071238244798824472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 828752501791981604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630382) (lf 134150351650836) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1677893641) (lf 774708756574732316) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 7896071253637961613364) (lf 106115288703129) (lf 106115288703129)) (node (lf 7986667591) (lf 1071957876786708536) (lf 7986667591) (lf 7986667591)) (node (lf 17249001657) (lf 108862791794726) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335443) (lf 3227941) (lf 8707755006783841157158) (lf 1335443)) (node (lf 15637880997) (lf 1144024264971190339) (lf 15637880997) (lf 15637880997)) (node (lf 9445602264933595545776) (lf 1130534357749841932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 827427) (lf 6124994647185017716744) (lf 827427) (lf 827427))) (node (node (lf 2885804043) (lf 3440987) (lf 8781695123058330501190) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 123157382692916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047028745) (lf 1130500273559961622) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 1153012773467504652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 9371864809538799108124) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 792724804284579878) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 108861718052886) (lf 7852679219) (lf 7852679219))) (node (node (lf 1279072873654419468) (lf 1144000075715338268) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1548459) (lf 7822338327135587500096) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 1071964473856475204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994659388) (lf 108863999754296) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 8560181059691454447664) (lf 11074084997)) (node (lf 11611234443) (lf 85772107743256) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 792718756098211854) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 17180983304) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 3260777) (lf 8781713156148537688168) (lf 112711552835723)) (node (lf 35737416622125) (lf 116561655005256) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044949476249731208) (lf 1107970730551590934) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 90169483231246) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 14362632278) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 1098969578946330662) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 8707655918795945803798) (lf 16443662549) (lf 16443662549))) (node (node (lf 417827) (lf 864786796906020910) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 16845438984) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 1098987171132375110) (lf 761931) (lf 761931)) (node (lf 9445881521099197104318) (lf 127556637229126) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 8560172056890246201400) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 105563585773596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172895966150788) (lf 698140415546802196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733))) (node (node (lf 122887) (lf 3342711) (lf 122887) (lf 122887)) (node (lf 12282388627) (lf 6420241640352802766872) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947140) (lf 13959913552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 1153029266276384782) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782145171) (lf 810737553325326360) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558553) (lf 9371765740242601426990) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852433429) (lf 1062946279485440048) (lf 7852433429) (lf 7852433429)) (node (lf 17114783987) (lf 8560226081394077073430) (lf 17114783987) (lf 17114783987))) (node (node (lf 125906229502117) (lf 918833285130903604) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 1062934733338279944) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1062977065811017832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 17181769832) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 6789194543922755797030) (lf 1106053)) (node (lf 11208532105) (lf 918839882200670272) (lf 11208532105) (lf 11208532105)) (node (lf 11806208975238779568176) (lf 1130500272888872972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114587351) (lf 1130538762775740532) (lf 17114587351) (lf 17114587351))) (node (node (lf 1188989885655097348) (lf 3539277) (lf 1153035866970128452) (lf 1188989885655097348)) (node (lf 26941189349415) (lf 109962840309806) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028807) (lf 1130534358286712852) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 8707529812508821061644) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190509587) (lf 13087473688) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 9371864807339775852568) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 891802896575283236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976881) (lf 1153018271562596372) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715094462613) (lf 819744752848519196) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 9371864822732938641460) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 1107986673805738040) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 17181229094) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 872488965) (lf 3162407) (lf 1153035864956862502) (lf 872488965)) (node (lf 15637815433) (lf 1144026463994478659) (lf 15637815433) (lf 15637815433)) (node (lf 1153027620096901296) (lf 140747891376140) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 876611) (lf 7674521149379438624776) (lf 876611) (lf 876611))) (node (node (lf 11476770955) (lf 3318163) (lf 1153052359779008582) (lf 11476770955)) (node (lf 131403519221927) (lf 112162400469046) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 1130511268676403222) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 8707691942095406694412) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516071190661) (lf 13422362659) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930775) (lf 9371729710346070769708) (lf 34638441930775) (lf 34638441930775)) (node (lf 663625) (lf 882796796832153638) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 130851950936086) (lf 16443662547) (lf 16443662547))) (node (node (lf 846763051944411276) (lf 810742501865848876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 9371900858127027437632) (lf 1564843) (lf 1564843)) (node (lf 6510272585) (lf 1107993270875504708) (lf 6510272585) (lf 6510272585)) (node (lf 210015244697710) (lf 130854232637496) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 8560226095687728234544) (lf 13221601413)) (node (lf 15771984011) (lf 100065759117336) (lf 15771984011) (lf 15771984011)) (node (lf 97926681115943859833552900) (lf 1130511268139532302) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1153011673687425032) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552966797) (lf 3375473) (lf 1153055660595642472) (lf 112711552966797)) (node (lf 11879702701) (lf 116561923440716) (lf 11879702701) (lf 11879702701)) (node (lf 614411) (lf 11007123492) (lf 614411) (lf 614411)) (node (lf 7315742765) (lf 108861181181966) (lf 7315742765) (lf 7315742765))) (node (node (lf 47832447000599) (lf 15033720928) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 7896161321232462676012) (lf 135801968418967) (lf 135801968418967)) (node (lf 102158438002440724053245970) (lf 140748629696550) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547829) (lf 7674674279463350894614) (lf 16443547829) (lf 16443547829))) (node (node (lf 1466531) (lf 900827139535339566) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 1130494775062216712) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 140750777180230) (lf 1810635) (lf 1810635)) (node (lf 141304358772929) (lf 135253218738246) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 8560181064089500958776) (lf 9597689991)) (node (lf 90673421238059478307602444) (lf 117658213859356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023060679) (lf 1130493676355878932) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1153030365385375752) (lf 16443613413) (lf 16443613413))) (node (node (lf 95667109314694) (lf 3375485) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 7822194189957278826520) (lf 1482805) (lf 1482805)) (node (lf 114912724082885) (lf 16846258284) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040495) (lf 1153052356020912142) (lf 1040495) (lf 1040495))) (node (node (lf 963870386017198226) (lf 900809545872900120) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1405158271937314840) (lf 9371810776238875213870) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 117112149942421) (lf 1130537658700693552) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 96768029491236) (lf 17114783959) (lf 17114783959))) (node (node (lf 56628003266567) (lf 1144013272338382900) (lf 56628003266567) (lf 56628003266567)) (node (lf 8523358271) (lf 1098963530357309448) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 1099005862830047336) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1153022670817132582) (lf 1597573)) (node (lf 15637815463) (lf 1008913531800387648) (lf 15637815463) (lf 15637815463)) (node (lf 1441187619047669808) (lf 891797947766325260) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474257) (lf 1152998479547695112) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268778629) (lf 3342675) (lf 9003074065242245660740) (lf 10268778629)) (node (lf 61026184060943) (lf 123156980039726) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874309) (lf 140754333892628) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 96766418878476) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465157) (lf 11543085091) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460757) (lf 7084324429206577840156) (lf 134702859460757) (lf 134702859460757)) (node (lf 7449747471) (lf 1130533259848810532) (lf 7449747471) (lf 7449747471)) (node (lf 7315726417) (lf 7674728321559367811092) (lf 7315726417) (lf 7315726417))) (node (node (lf 101165338640532) (lf 900805692213452828) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515673) (lf 7896107283534492270646) (lf 1515673) (lf 1515673)) (node (lf 135804116164759) (lf 891820488761327684) (lf 135804116164759) (lf 135804116164759)) (node (lf 135256306679992) (lf 114361021104176) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1153052357631524902) (lf 1409392645)) (node (lf 1044931881714614408) (lf 1008922875703066708) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 680003) (lf 698140415144149006) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 101164197019656) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3514795) (lf 8781695128555888640080) (lf 1155085)) (node (lf 131403384938639) (lf 139650191573046) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 1130517865746268182) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 8560226075896518934540) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670533) (lf 13690830883) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223437) (lf 936839992360697894) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 7231862349700968775702) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414155484147122316) (lf 900827139401121836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 698134917183275016) (lf 1466523) (lf 1466523)) (node (lf 6510256153) (lf 936857584546742342) (lf 6510256153) (lf 6510256153)) (node (lf 141304358953199) (lf 108864805060676) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 8781695110963702595632) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 116558433779736) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377215173) (lf 1044920335231418382) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1153018270757289992) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707914) (lf 3424627) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105564995961004) (lf 117661971955796) (lf 105564995961004) (lf 105564995961004)) (node (lf 1053954476615417994) (lf 11812429872) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315497005) (lf 17181032462) (lf 7315497005) (lf 7315497005))) (node (node (lf 5838659591) (lf 17046986878) (lf 5838659591) (lf 5838659591)) (node (lf 9076653869361651925158) (lf 7527082325669036064814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 882802294390292528) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 8707745990788493377558) (lf 2023543) (lf 2023543))) (node (node (lf 10773348923200854310916) (lf 1144009973803499566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 499741) (lf 882790748243132424) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 1130533262801600592) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 1153051259327840312) (lf 10134610055)) (node (lf 130304007577765) (lf 98967589650476) (lf 130304007577765) (lf 130304007577765)) (node (lf 963880284776317062) (lf 1130500273425743892) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 9076734907762302648328) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 7527055291976643887128) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886871693) (lf 16510050422) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 90169885884436) (lf 7449960495) (lf 7449960495))) (node (node (lf 1253401) (lf 918817891968114712) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 9371864819434403758126) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364932) (lf 882806692436803640) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 127554355527716) (lf 16577650871) (lf 16577650871))) (node (node (lf 10847144912192639614982) (lf 900819985864613942) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516143) (lf 140747891343368) (lf 516143) (lf 516143)) (node (lf 761933) (lf 140753058881640) (lf 761933) (lf 761933)) (node (lf 3457291) (lf 17181884534) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 155655) (lf 3358995) (lf 1153018272636338212) (lf 155655)) (node (lf 15503646887) (lf 1008906383028650038) (lf 15503646887) (lf 15503646887)) (node (lf 17114341567) (lf 698140415009931276) (lf 17114341567) (lf 17114341567)) (node (lf 15101304989) (lf 1099009161364930670) (lf 15101304989) (lf 15101304989))) (node (node (lf 13356032135) (lf 3162439) (lf 8781541999571487998020) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 116559775957036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 1130512368053829652) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1153049057083326472) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 7896026202248525037592) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 1130494776941264932) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 114359142055956) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910025) (lf 1144003925751349272) (lf 1677910025) (lf 1677910025)) (node (lf 1515703) (lf 7379562419573154644020) (lf 1515703) (lf 1515703)) (node (lf 1098999269653250196) (lf 1130517868027969592) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896681) (lf 96768163708966) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1204363) (lf 3522847) (lf 9076680881059448520742) (lf 1204363)) (node (lf 11879620745) (lf 954873085252239432) (lf 11879620745) (lf 11879620745)) (node (lf 141300197728433) (lf 1062934733606715404) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589668560) (lf 8781316786604770230280) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1138699) (lf 3277145) (lf 9076734941847163109446) (lf 1138699)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047094345) (lf 747682760361295894) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 135249326424076) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235091) (lf 13087653934) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1504262754050588686) (lf 1130538757407031332) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1657385142991847472) (lf 1153055654958497812) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1269907) (lf 963859940924637212) (lf 1269907) (lf 1269907)) (node (lf 1414164371881738282) (lf 9371909859828724056118) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1108007568553951382) (lf 1130531062973005892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 135251742343216) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 1153022671488221232) (lf 4630814725)) (node (lf 3154485291) (lf 1144031961552699459) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 1130493675953225742) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547))) (node (node (lf 9887797121271134789636) (lf 3260771) (lf 1153051260938453072) (lf 9887797121271134789636)) (node (lf 8781505959783715618958) (lf 123158187999296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560226109437932765320) (lf 1130534358420930582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 81373390077966) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309074) (lf 14227767363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 7822284272944942678060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15034097868) (lf 1130533259983028262) (lf 15034097868) (lf 15034097868)) (node (lf 7852564533) (lf 7231871356900223533078) (lf 7852564533) (lf 7852564533))) (node (node (lf 303139) (lf 1144008874291871788) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 1130484879457419272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1549285556453179416) (lf 1130533262130511942) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445881521099734106334) (lf 135253084520516) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 1153056756349190192) (lf 4764803079)) (node (lf 59926672416805) (lf 95667980976156) (lf 59926672416805) (lf 59926672416805)) (node (lf 7822338331541218279556) (lf 1130538755930636302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 7674728314962298044424) (lf 7852564549) (lf 7852564549))) (node (node (lf 122891) (lf 3211639) (lf 122891) (lf 122891)) (node (lf 12282405043) (lf 139653010145376) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 16845930564) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 8781478919489890746382) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 7527091332868290822190) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 1130517867491098672) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086116386258998) (lf 8707754997987748134934) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12148056197) (lf 900818892459933748) (lf 12148056197) (lf 12148056197)) (node (lf 12685058205) (lf 1130517864806744072) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1130538760359821392) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 130857453863016) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 1153030367264423972) (lf 286739)) (node (lf 8486322024707295297670) (lf 900825489529700416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019871287656622) (lf 747682759690207244) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1008927826794610844) (lf 140753461534830) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1188989884648439812) (lf 3375437) (lf 8707800059272789360708) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416071) (lf 1130531059751780372) (lf 5436416071) (lf 5436416071)) (node (lf 7449927751) (lf 1153055654153191432) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 8265006119719660945432) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707800064226900869260) (lf 1130504672546062372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 135249863294996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410069) (lf 783715955829489692) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 7822320306140008218676) (lf 12953526453) (lf 12953526453)) (node (lf 5839052823) (lf 1130534360702631992) (lf 5839052823) (lf 5839052823)) (node (lf 16577798329) (lf 114360350015526) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597587) (lf 3260709) (lf 8781541983078813581350) (lf 1597587)) (node (lf 15637717129) (lf 1144024269602144328) (lf 15637717129) (lf 15637717129)) (node (lf 1153027620231151800) (lf 1098963530625744908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942183) (lf 6493929528659879837704) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3473755) (lf 9003056051943247773766) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 139650057355316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614661) (lf 828747553654112278) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 7674638245168773726220) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 12886237248) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796967) (lf 6641611587432091074604) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 1130500274633703462) (lf 6510223437) (lf 6510223437)) (node (lf 7986896979) (lf 114359276273686) (lf 7986896979) (lf 7986896979))) (node (node (lf 1279072875734867988) (lf 1144021518205829148) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1548443) (lf 9371864829330008408128) (lf 1548443) (lf 1548443)) (node (lf 6510272597) (lf 1130534361507938372) (lf 6510272597) (lf 6510272597)) (node (lf 208914457788476) (lf 114361557975096) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 8707755012281399296048) (lf 13221568645)) (node (lf 15772000427) (lf 94568200896536) (lf 15772000427) (lf 15772000427)) (node (lf 97926090784102505085681668) (lf 828747553117241358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3309929) (lf 9003074085033454960744) (lf 95118293049477)) (node (lf 3288719405) (lf 117661166649416) (lf 3288719405) (lf 3288719405)) (node (lf 1663051) (lf 1130538756467507222) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 91268994875406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 7896107278036934131756) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 1130537658029604902) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 9076590800270807924758) (lf 16443662517) (lf 16443662517))) (node (node (lf 1351843) (lf 900815587817930787) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 738675560167014408) (lf 4362575901) (lf 4362575901)) (node (lf 190221686292554) (lf 1130537660177088582) (lf 190221686292554) (lf 190221686292554)) (node (lf 9408965512754617893054) (lf 129755660517446) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 8781532985775163473976) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 109961632350236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 10403086356) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 7674737322161552801800) (lf 16443580645) (lf 16443580645))) (node (node (lf 385039) (lf 3449251) (lf 385039) (lf 385039)) (node (lf 16308953267) (lf 6715389545532692463640) (lf 16308953267) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 15570526312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307430383788) (lf 8560181040999756775438) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 118209782145159) (lf 819744752580083736) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 7379562416274619760686) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327135043605) (lf 1130533260654116912) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 9076734915458884042774) (lf 16577880279) (lf 16577880279))) (node (node (lf 125906229436549) (lf 954862087988478004) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1130533264412213352) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 134156257230956) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 9076590809066900946982) (lf 1138821)) (node (lf 15637733541) (lf 954868679756505152) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779568176) (lf 828747552983023628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 140753864188020) (lf 1843297) (lf 1843297))) (node (node (lf 10268778631) (lf 3408207) (lf 8707908145663846449220) (lf 10268778631)) (node (lf 26941189349391) (lf 112161863598126) (lf 26941189349391) (lf 26941189349391)) (node (lf 4899528713) (lf 1098963531162615828) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 8707538819708075819020) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004497941) (lf 10940022812) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 9371900836136794882072) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436432399) (lf 1130512369127571492) (lf 5436432399) (lf 5436432399)) (node (lf 7449944145) (lf 8781478922788425629716) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094462601) (lf 864780749122306076) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 9371900851529957670964) (lf 12953526425) (lf 12953526425)) (node (lf 12618104419007622332438) (lf 1130538758749208632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248886969) (lf 101166881374256) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 15637880969) (lf 1144026468625399884) (lf 15637880969) (lf 15637880969)) (node (lf 565315) (lf 140754333827084) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 8559964864919107715080) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3375457) (lf 1153055658313941062) (lf 13624254603)) (node (lf 131404458762415) (lf 116560447045686) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614601) (lf 891797948437413910) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 7305793435686459179020) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235077) (lf 13423108168) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 7084360466799689891884) (lf 31339772698647) (lf 31339772698647)) (node (lf 794705) (lf 1130511269750145062) (lf 794705) (lf 794705)) (node (lf 16443662515) (lf 135249997512726) (lf 16443662515) (lf 16443662515))) (node (node (lf 990878240020267148) (lf 819749701120606252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 8265105220901695832128) (lf 1564827) (lf 1564827)) (node (lf 6510272537) (lf 1130538759554515012) (lf 6510272537) (lf 6510272537)) (node (lf 210015244697662) (lf 134152767569976) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 8707800048277673082928) (lf 11074183301)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 891797947900542990) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3408241) (lf 1153056760107286632) (lf 774704907278172292)) (node (lf 106114751783085) (lf 117661435084876) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 16845668388) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 114358739402766) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3691175955) (lf 15033172035) (lf 3691175955) (lf 3691175955)) (node (lf 105015642742935) (lf 9371900847131911159852) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150867) (lf 140754334040102) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 1153022669743390742) (lf 16443416757) (lf 16443416757))) (node (node (lf 1351717) (lf 918829992434565166) (lf 1351717) (lf 1351717)) (node (lf 499765) (lf 1130500272620437512) (lf 499765) (lf 499765)) (node (lf 2056413) (lf 140754334302278) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 17181491270) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 8707755016679445807160) (lf 10134560903)) (node (lf 95119232770189) (lf 123155772080156) (lf 95119232770189) (lf 95119232770189)) (node (lf 118210990497927) (lf 747682760227078164) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933))) (node (node (lf 11678113930) (lf 3391869) (lf 11678113930) (lf 11678113930)) (node (lf 31339638579237) (lf 7895981166252251250712) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323595) (lf 15973179502) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 82473304375316) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026202252887867526) (lf 900803493190197272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 7527172397661583638574) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206597) (lf 1107982275759226928) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 101166076067876) (lf 17114783927) (lf 17114783927))) (node (node (lf 10846928735012479320070) (lf 1144013269854871604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 1130537656016338952) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 17181818990) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 7305793449980110340134) (lf 1138823)) (node (lf 12416508041) (lf 1144019866924638272) (lf 12416508041) (lf 12416508041)) (node (lf 1441187618913452080) (lf 1130512367516958732) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214564942032) (lf 1152999579059339272) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370117) (lf 3424597) (lf 1153051260133146692) (lf 110511187370117)) (node (lf 25841409253391) (lf 139649654702126) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 10403102742) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 107761535320076) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 11544059948) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 7527046286976412385308) (lf 134702322458773) (lf 134702322458773)) (node (lf 7449698375) (lf 1071946881670430756) (lf 7449698375) (lf 7449698375)) (node (lf 7315726385) (lf 1153030366190682132) (lf 7315726385) (lf 7315726385))) (node (node (lf 828746454143238280) (lf 900827138327379996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 9371846809433940754486) (lf 516157) (lf 516157)) (node (lf 135804653068487) (lf 1130512371275055172) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999036600) (lf 127555160834096) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 1153055656166457382) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1008922877850550356) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1614019) (lf 1130485979371716622) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 107761266884616) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 3539297) (lf 9076843033735778336848) (lf 24740957888523)) (node (lf 7010555477762724118670) (lf 109964048269376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 1044920335768289302) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908965) (lf 8707800028486463782924) (lf 1908965) (lf 1908965))) (node (node (lf 117110136348821) (lf 13691543628) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 7896017206044386557996) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510223433) (lf 1130517866820010022) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 9002749780780306956310) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 157234323701774) (lf 918828892922937388) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371)) (node (lf 5704851481) (lf 1130517868967493702) (lf 5704851481) (lf 5704851481)) (node (lf 141304358953151) (lf 114362363281476) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1105927) (lf 3178809) (lf 1153049059767681072) (lf 1105927)) (node (lf 59926403964965) (lf 117657945423896) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111478853765) (lf 1062934733740933134) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 7674674271766769500168) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980775231620) (lf 3539315) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 16845766704) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 8560027918612425900046) (lf 7315497005) (lf 7315497005))) (node (node (lf 5838921751) (lf 17046683715) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 7822230230848925761582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 1130511270421233712) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 9076680872263355498518) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10773348927598900822020) (lf 1144021519413788718) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559221) (lf 1130511267736879112) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 1071971070926241872) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 134154378182736) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 1153052358839484472) (lf 11208351879)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 828747553519894548) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1153035862943596552) (lf 15369543845) (lf 15369543845))) (node (node (lf 10109185075051545919507) (lf 3506557) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64324987412501) (lf 9371729699350954491928) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510062301381) (lf 16846340214) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 96766955749396) (lf 8523735087) (lf 8523735087))) (node (node (lf 13745439023113) (lf 954852741401444376) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 9371909855430677545006) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 1130511270958104632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310421687) (lf 129753378816036) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282355879) (lf 900827140072210486) (lf 12282355879) (lf 12282355879)) (node (lf 8523341871) (lf 140754333794312) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 1071986464089030764) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fe2ba85eca4fb1bd48f9527b88120d6a93cc10102e549c63d180f8a21f443c15648d190de2342424d271109149de33b916883bb071c01f826b03b949d60808148a4e702cc07850598166036a82ad05720b21c4482a5227874e489c47a527191f2241a931c12b24c549be0e8820f8d52083a936c7d70c4d13ce20284f2a4d710fc301860508d949a616d8629873210ca313c6290ba2189a933c90f10db0e9c43e886ca4cb242442ec8ef10b9498e305841ea4c31e8c8a4525f887e19fc8e5812b08d906ee0d281baa4bb0e6421547c38f86496e2028706a4b302cc06c52578352069406c48e191e6238292ac0b301e5494e3de8704a4a3074c1268030a49f0ce40fe524d880a10aa925c2930e1149260118654a48f10e40398472a48b20bc471c8d311c5490e17383c6a4830ebc1e08286a47f01640a2523d83a21a9432a523b83fa48e638687f2a46f023c415c82b246b23cc3fa52338e1a2322918c08f245f221c47887f2a45b364c1818c98913f23ec477889ea457013c23552298caa1e9439c85eca44f2414432522587e2105a911c3d10f55114621b8450a44323c4443521f8bb217ac286521d800a031290dc1c703b9486603b80a4a42f0afc384521594be057c52a521384021c22908c3d70f5548263d29208a41f10dc32e849d08a14836401882ca4171c2412583c6a4131cd42f652078606197c02181dea40b197425086b4a4070724037833703f648061b8883511e2217a070c1010289037606e801701c147fe30484570a1947f61fc8151038147ee1fe80ef0385475e1f891d6a3f30f6c36f87aea3ef186420d91f5917622f443c44358c2610d2279c24b05ae0b12277c4ef0b9a13ca8f9c5fd0db2235a21ac7a30faa101c3e6414d8ada06ba0a3c14700320532219c435075210ca8f8c05908cd1f86013802101e51f7e00987e10fbd47be36584dca3db02dc27c80da8907021424151eb8f461db43e585db0e7d47a630c87b923cf43e445b515185ae4542241c4410b421a9c24151e5881a1f3a8f1c67108c9478632f81dc8f93102c3e445778ae615dc2f651b5801200048da51df8eae1e728eec441096a1a7424051db85ce0d728ecc0590291475e1e8841aa3ab46ec43051d3804e05ca8e8c8f11191473e12b82dca39b04040bb47cf8f461f3a431c8d310c5472e21f81cf00b600c28e4c5570bd9471e25891b6a38b19dc283846ca38746fc35a51c198c631842f651bfa376232a8dec67f00b611a2441c8b5110546ee479882aa37312d48dbc69d236120ce02b831f02911fa63f48832817706a405d51b58cba1ad48b78452914f234c45340b9817203ca8d9c44108f946c6220847ea35f1a8c35582c0a35311048d4519d83c600c240fd19d103d46b637882c4a22f1fac4114899a22e22628d5c6c70e0946a6355847ea34f074410751a5820205c28d1c5410c41439e30390e6a343092c16a82c4a33f0fa40dc519d920a22da8cdc13d025600c209bc127026e00c20dcc60b03714666304857ea32f1a9c8cac4410905464e8c08618a32311043558482a31f0744355820ea31b0f8c218518b8c0a1504286480391d2200a8c4c60b0266161a8bfc1a522fd202e469880aa30f1814286518591e62202450c90511411fae3f58898a30723e4424518191ee22e28bfc3e3037545f616c842ca2f7220c45a8830a2f30f848a251778d821332874c60d21d1205e42b88ef102d45d61cc91738d821e7a3e4c7a30f9145c635a916f910223cc465516d835203ca8b5c2d1152945a636386e6a29f0b648a7490392061c928b3c85711de23ea8b2c6a10e09458e12582c0a2c3092c37181e50511457e322864b0e09457631c863b0e09456e3f688fea2b302f43689144a2af1c9c481c903120a23520a0c14108c6161a8aad12f0db623f439288d98fd62362897c3d9225d454e87c88f48f6b1bd43da515187c210aa8a7c397085545361b283bb0591452e06881baa293074c0ea83c6a28f0fd437a9143a28610628a2c24b0519450e87587b8a2831bd4877513f89b217b288fc3ef223d44f68928418a27721cc40ac8f9102944e6892841690830f9412582d503c244dc28282888fbb1f744208248a26f07841f282869277110c22285ec926f24ec49b8030a26b034c0f5828ea267043c3a08580a2631b6c139512f8c021b6c3d7512d85ce44ae12583e5078d44a630081aea24f0b4c541512591ee21ca891c3e70262107a890c1bb036e0f9c0a4511f85c20d2288ec6010f59446e33d846aa23320a4386c8f110691c2e875841c81f31c2c321870c81ef03dc00f80f890f7243c20b87ef8fde21ea42ac7ef10a923063ee88c10c6d443e88787b8a22f236c4855115870a444e04b911182ce0682887c90b10a3236c428484d920a2132886c1010061442e2ab858091af1c943d788d711ef23e447b510987e6106c0e1910790e24416482881ea2071bd4880c40121ff1ee487ec1c321f72434412c8bd104943e64828902a1ef02f414650f587560d723f8c90312161fc43f588f511321ebc2e68526a1e70e2c1ef842aa1e30f9414450ef87ea1ee4876c41b21d7240c4828870a1d3069406a90e787d206ea3f6c7ed1035439629b86188373069409981b8883f06940dc441d883e0e7c20e50e38bea0f3c0d750e187e6070286fc0a3034543761b683ef0839436e36783c10bd9) (ReplayFast.packedGroup 6 0x10fc9aa48d3892a4cc2463c06126691a3619c868c918b019496c462d80de18b245ec43f257922ee03992f88b2b10e42ca48b580e64c52459c1c723c105063048140916318348a541db838e076a0ecc1c703b1077e0e381de889b10dc226444f886e113a22ac43708a922be1b4911e83ef07240fb4473887211ca0fdc1c903f507e60e481f8915b0b548b0487d89424d323f1c87d0fc5209e43e8826903b21f440e4843917a210a449c8bd117521be45e88928fcf21bc3f347fb90de1fea3f2c8b50fc9222e45a888a900b22d440240b191b602c2448c8db112122a647788a890af23bc42b480991f22022403c8f9100d2116482884481ff241407f4859920a2162455c8d311d5092647482488ffb23cc3fe480191e620023edc8f10fb51cc646f8730915323743984637918e18da44ec8c50c6d173e45985ce90d322b42e74867915e173a422c8a90b9d210e45885ce901322ac2e74555913a15521d3c869074d201e43383a68493211412447fd9086092207fc80701fd1f8e40480fe81631ff405840138fc6004a3edc7db00251f963f280128fcf1f9c00953598c961b9a985c1a526154d5e351847aa5b701cc96d52ed892e4bb2951c44125454a0e0e7928283bb19940ee51ef888647ba8f8c43f23e145462029150a38b10fc8e251e3887e478a873c1a521cd04360d3810c8e7f1e9439f47c78f461f1a3e5c7a30f951f363d187cc89bb110c26e41b5834a06d20dbc1a5036d06f60d281bc83e3073c0f84467887e119a236c43f08d91b3e3d386ce8903110424042f383aa0bca2b0c4450ac144761ee911c88d310fc2344465887e1192953c6a7254d463e043918ea37b10fc8de53558a0611a29a9c3bb076a0d729a8c5570b454d06250934083fb1a2c0e4923303f94b3618983c685230404966428b85160eb41485329896646c2954c07b232921ae2e783a710d622c2952c06f03924ca495292a8a577128495d534f8d4e46c223ec4410b1211f29a6c04525754d2e03d91d18d4646c241ac689106a474494452f58cee4bd2896c4092259206e40d83a710d722f443553498d4a1c129a3c2f5029120fe437883e910f174c2d14835839210e441a888703fa11cc196858902ed4d1630a91e4a68710441ba5341808a48148b792baa67f493c919d2330d691bbe30686eea57710dc32e92ba91a3019435a88d126714cde21c9336a323021c8c8527f820a17b22bcc57924fd4cf633a86e488a710dc229533b839207f2981c1c90d164c0a107c08303a20d641075339806e063404853378b1e11ca960c1c925814cd634592d8a66702048ca53318cb64a22929c6c724a54cbe36485eca65b1b1c37248d191a21fea995c76b01214ca607e818302c14c9e91c808c8b33167c2cc530f8d3a12148d852a7888202142d0848091cf01bc95348c38c121602408c69d08ff110403d847e8d1b019434a930e801f1a34362876911ce23b4479886f1186204431b800f02c1480619c9201249d4c9601380faa647184c3124865920a21941d353218d7e195298fc0fd030615ac0228120a5b3072496c531d81aa051298dc32d02e94b2e2c792caa63319b404a53178c961c22965c4390d2e4b2c98ac33725b54c4e36080a4a623110434e84b908fd4c3e927872b25d71da4975883e8b0f1df41b045838b06174c2c3530180e64c02986c77d0b5111ae21f846aa5974b2c239530b8c1606da984c63b0e114c1e2f185dd0b454c161d682be901b23c4406462d8c5a18ac981c33703f94bd621f805525e94c0696a92cb249f072492752ff8632051a97ec0fd02c14bee32386490061474e8e980f2a5f310e41a1859525b64b2e965888aa5ef1104336805509624bd628484688b3316642f652f382d60682978c70525df1db432a52ed80ce4b52975c86f11d94ba647988c30c6d239647888e4a5cf000c0b052e583920194927c695249d025636386e88127024c0008094a5c710dc01d8452a5c31b1c38451cd832a473291ac8151041220612983c68ed748d444047678ed618bc3b352df807648aa96ec1c90d2a0d0c0fe52db83921a5c0fe523b8392061419b923b01254b6614c81faa5af0a4c07d52d588721a4c2c68472a5a701640cf52d1857203da967c8cf0d694ace90092b2a59b0c640a452cb916a20f2964c5dd0a154b1e32c86b4a58b1a843c1864b0e1d4b0e91088c8a5830a6c0fd522b886e199c2b484528b571104259922a8b5316a42ed85aaa353021c8d452bf8aae169a95ec7330cf6195295dc56b08a5446e21f911aa573018c0b0800301214ade1a192b28b2b1a4c2ca8472a56b4a2403388cf0ff302441b1c8b50ff10d861b083b306c5481e0e39206a567072495452b1852603e2957c019002a05c2956c01502e54aae0e481fb24720242954c68b00de07f223dc44108f54a9e0e480fd03020cdc0fe8161254b20ec407c8d3101d4a8e040847e86571dd43bb8174864f0cac1d58326a543100494fc7b7253b43ec0e0529b8c064a663088620a52f04cc3058580a52b15049474b3787a20f6c59b417983220634780417582f200840ba47c98eee1f22949d2931e02062477b5293831e060c79552918202050a947c6030c411bbe01380cb22411bae377863b0dd54a3647e884b91b6212a945c1b702024482944c6890d694a1e3c28580a50b091c15652838cfe07c2940c26b1679)) (q (ReplayFast.packedGroup 6 0x52261f082d72911531e2ab85a4a98b1d0419254c389a2149aa60d36d0a2152fe0878326a97b04e419254bb80fe00c2a5cc6f7120552de1cd8432a96b1f5ca59c5450c4d52c63f887b8a95f03bc0e254ad880e1f4c21854ab810a4692481c9030f713b863508ee0a953100c1c1842aa94f1b6c89794a5a51a09baa51c403070610ba87ec40121fa1edaa50c6a708f5226644c8524a93f1f5c218549d89a2525aa4dc6ff0f7151eea3d8526a933045c0d75167a2ce0c32a4bc7b91132149aa4ac3bb0511524e2ab857ca92302f40d9548d8fae5232a47c13f083d52361c78432a917454c3d65489880a10c2a43c40505894dce3039372a90b1d8c3db54838fae51f2a40c6110c4551fe08f81b2a8fb180c31146298fae18a2a3dd1170389215642a889aa8f31a9c23f486f90de23faa3bc8fd112213c2a3ac059256951ce1c18432a8e30e0c945546f829e1d741af546d83fe0afa8bfc60722fd3d2630381ba9caf02148d94e3388060e042174e2d9e9238cc03980711c5938ce7a48e5700de38ca7a4c06300ca019c7a4546b80ca125c34b8091245e11caa34c66b27c5519e0c99278a6c312e49b043a7a7f60c148ea434180c20232131c18b27c20966415809282b7011c9fd917b245502c60e384390fea1fcc8dd870d2442486c96d847304c609641a0833d02b60e9c3ef84d5016151962c4945aa21b01f488654638d2e07eaa30d23727c5517e1b18092a75b01fc9d6545d8526516e03e932502f5514e32f80390fea1fcc8dd870d1166077c98a83d3048e514aa2cc039246e509aa2bc2bd01f551560c88092a8a71a2c032931526760b841fb82ad10a20e9aa28c70d03f6513e14980f6a89b184c3e5544b81024742a24c03b03224cae995922aa57700dc99c876b25754df62b7937ca88f00ec48254458fd6219aa21c68b0d694ac695881faa8831a2c902543f8b1211eaa1ec0ef14a150ee05481f72873055c3ef54378cbe00e434580610fea1fcc8dd870d1166077c463931526760b841e9829f054a50d6432884704e5492e92581faa62f191498b5433806e128c9e5511f8fe61c343fa81c927be0cdc07e8631223e07daa18c4a5272150be18181d8a83719fca0d542d8cd20c2c046942b9056077a9a3c66b268d50a602a8466a84f197c9f154258cfe016c23651ef816e47baa11c03b0121508624c9288a83f00d4a0ec061011d506e02d846aa7774eec0ef52cf86c64b3aa0cc4af11b5505e0bf8090a82b19ac9e554138cd6114490d84df04ae4162a08c6710976236a9b2c05926c9236e02a88daa81f114c22885f70a9e5036278889110cd502e33493e2a81319c49f452c18d224b02a03c2650189501604391c6a8071a4446253fb860a4feaa00c085236d4ffe26f93fd8cd611429f5c69d27d54fbe348803527dd4fee33481dea6ab19ac9aa53f989ae1b3a9fbc2e706bd4fd60ef91d5a3aa0dc29ddd3bb02414fce34881faa7e31a4403293ef854e4fb6047923903f54fae25a92a2a7d312c423453e78fb61ffc06253e580ea02cc9d753e3807e099490d53e1808a0c0c0ef53df80de0cdc99d53d3808e122c9e981dea77f4efc46553dd85ce10241af53db8ba2169a9ecc63923614f5e1f29144a7ab059408653d3a376232c94453d18bb618829e7c0470cd64f2c18188850fd2077a9e6c86306e94f2e2b58452a78b12849e253c98606481c8ea8374a78f013414553c58cd6486c8bd8452a7872b3c0a98a58a4cf499c3dd53c18d16470e903865f23854c7e022843701fa004c98f53bfa376077a9dec07b26214eee405882ea7730cdc9c353b782624ed61f3860d083d4ece03a9254a68f011c22981df0ac64d1a9d8c80710b60d2228ac0652671143e28785d50a294af602292bca75f1a5c039870d25ae07ea9d6c2bd27571a948d3533780e24cda9d4c38108554e9e201842ca74b0b9c190425384a619529d1c10d00614e862c88768a73f15ec236539d8c861b929cdc7231ef54e663c58626a6ff1d5c2be53678d324b8276fc57d02913b36766937f1dbd4af62b5844e9dbf4d9c76f84b91ef13e0620583c69dbf3b7c7664ee1a2be1e0a76fd2bd00f63dec7c08edf0e2e4e5c770530380de4c0a7c0c07b1ef614748ca86a31f014e5e3519194a72b180c2bf5393870e05d2583c1890676164458353918cba1ad29c7c32d03f94e36302850a8b97229c2e5538b91924a229c4c6c711794e1e32e81fca70b46144659204a70704b408653818cb61ad2965c04125954dfe28d8f7aa6fb199c229537b82a605445ce537982aa11ca9bbc04f26eb19c4234537387c6107a9b3d3671d994dc630681b6a6df15fc2f1850ca6db1774310536b88d2119c33d8580a6d30b4c8a05367a6c64af695e8f7aa6cb15ec88d536380f646ca9b0c07b22414d7e26c80baa6bb345468b85eca29b10248a64f41866e0ce47a0535b8fca20f29aac4e508a14d3603b8172a67f44140e0533580d64cd298ac68b03f54be687a842ca597139490752bd8a363de295ac67708d14aae204835ca5171f5c219525f8fa2189a8f0c607036d45862ed85808027202c009514b8f2210ca898c6ab0901448634e8480a23f03943ef414d8bea053286dc0652555241624c92b491f3069494548f3834a4482478c68b267d23be032920091d701cc96548e980b6497a46fc7a721b523761ed913091b7) (q (ReplayFast.packedGroup 6 0x515a62fccf704d226440198c4518be02a46f687f5100203142758d11097635126f6c03303220d026a2c4df0a89348e69487911a4533de10b82211a19317e1d783c1051a17ac2ec85111ef6139c5424c278ade0c2c59e49d980c605fc97e49bf81f647024d9c71519ed26460d381a9136626fc0e791cb2b5e00c462f899104d256524c8c5d90bd6144c1e081a5076e309c6ff8ded0582351414d89d9018626426f6c2170e3237b262fccf3075e0f0414685d90bd606a40d389bf2396144c0e780312b5e075c4d983b72b220b04ac649bf93660ebc1e0828d034e0edc0d489bf25ae317c16081d12b1e00c2acac7151855563e68d892298bf346c0d4958f2b1a37fc14e80f118bd5636ac781a901f6069c0d48dc503a200c421f95a29a37346cac68c26a5af26fc4d983af07820a342f581a7076e17640d48513087e00c40e882c11ada3714ac78d1b2b2a309a68dc26504d2346a6e2cdc5053a0a646a44dc58bd617842ec85e718920a6c8e04d6d835203ea4dfc9b3075e0f0414685eb034e0edc2ec81a91ada304c6b88d09137e09ac289843f006207441608d2d2b1e0a9c07d8c4c93670ebc1e0828d0bd6069c2ec81a9136635b460995af1a1226fc289843f006207443248d2d1b8a07746b088290d2e01cc38681fb052603ec0778c4c937f342413581a7035226fc27384eb1aca357421f803103a2190496b8468ab5f304c6b685eb034e17640d481cf239600c42898d5d09d6250aacfcd350532314aacacc0f1802302c14c82672b1d26ce4d983af07820a34aca81a70352567c13382691816073c018916d0c9a191cad6c3c1076e485aad5d239011d567e1d783c1051a26ccacf85d90bd6144c36c89beab530f3cad3c3f3083126fe0d381a9137e270401855a5ab4a139c2718c18ab4b30842758da0ab4727040778c5309d63002ad0c7750b45567e0d481a7087e00c43278649076e45b4ac18708ab2f45b415f49b3834e06a461389b30062073c68d82652b2d56763c887caab2f0ebc1e0828d123d4b5e25d84bd047937168d88da9896612c411e4bed84ca247a4d9c3af07820a34aca8d45184e1bc40d4843f088236a46e280410d2e01cc4d98d1b04ca19ac90d92d7105126ce6a284411b8a01cc34b843f1b5201040d489b31bda08bc5f6848d011e1fcc96bc70d25b24b5a4d9cd45088237140398697087e36a402083c1034a0edc245865d2b2e220c445845308a24b2c23985f709c2153c40488970a4e038c14c82bf1322030c4d9559780e61a5c0d4883d266a4b5e0fd92d718bd56560d381a903a200c421f84412b2a309c6d48dc50082565c68d8215042e2fb46f684a52b37019c344865d2b334b3c047559784ca248aacac5d90bd610fc28995910bb217ac21f851304ce1b644e05591887e564413489c109d6344410b95938e3e3692ac8cc0b042e1c7c611558f834e06a44d989b1006156361338c0aab1706a41a080f31801562606181b0ab0f111422085a4ab0b19dc33a857c90eb217443a46cb8f4e1b2c2f6558383a6074415f55818bea5262abfc31f2add443e1ff910eaafb19ec9b2846b2af703440de42758bc617742d3427184ea0e8413855798c0e188aabbc2cf0dee4182a89c5fd28ee544aa93c4012a4d55d60988326aacf0f341669566aae719d437395718c961d6aab7c67d03e155b61008238aad71034163c7750c2a1f2a161c2c7076a0b0aab4c133261554ce1f39532aacf091c13955658a9e134442155638a9e2112ab0c1ff06c153d6a7a87aeaa731e04a9c555f829e038c0e2555d826615faaadd3530581556636d82d329d9555e0b481a0aaab0b4c36e853129d9554e30987d1081a1f32aa8c607224553f61f994fca1d743ac3db554f880e1f54a9f554d8abe0432887c6f7221d453e202914eaa9754148975549880a0f8caa3c39b0fae10baa8bc39b2a2d551616c842aaa5310043b19528aa87181caa0c7d52a6954fe1ef838d085d54f612380ef055954ee37b9536aa7305ac1af553788021ee2a9ac6130c4552c637a94b0aa6704c40da4855855a215429354c5821e5312772c0ef1dc954c62fe87aea86b091ca1a552f820a54b639c8560aa570d3404191a4a9730b3ca5c552982be1eeca93d0fb03894c8e3ea9322a35b038c8d6552590ca211c13754f9880253e2a3dc3fd01de1be4268853128f5548e1c7842eaa431ddc3e54853904a214aa8fc60329015476897951b91ea43e41fd94d2aa330eb41d483ab03fe0b043de835caa2f0f8c217443185b210c2a8ac247059e09caa89c6df0bfa1ec2a88c6130fa2188a8fcc5fd23f1543e33e879c89e31344278550d8c221892a76c3f529d953e63d794f911e9542e105927aaa130fd43db53a988064ea2945c39b2515541e1eb87490f59541647a90f92a01540e2688844aa031004a6954ff83c20c82a7ec41729f721c4a7cd0f929a553de33b846aa9eb210c47f54f3a2721eb2a71c2e129c553c620b94efa24a1ebaa76c6f5120553ae36c87aa90df1ebc276c86f09d953a63b194e78692499693287b6a9cb134427654e38e92459aa70c1390b01537630394dca9bf1b6427654dda1ce107c02880c9024600c28b3c3d722ce1eb2a6dc67b08d15366303841ea9af43e43dc54d58ab60432a69c6f50f7153461cb94cf812e0682a66c3dd0c021b443d754cb82620c92a64c1e10645) (ReplayFast.packedGroup 6 0x2f04162829d165d2f1626f93eb17c21a3c10b8bf50cce010421b8bcf038e4f8c41488311182220c3a18454965f2fd41d783bd042e08845e78bd9064609941828b2e96bf2f745fa866717e20f041d783b70bb20ef42f38bd305820a6c6b68bc100d656cc02b822d178a16141928b5f17b156ce5e98bcf27c644649604b5f8ade0c1c5af55b186fa0c92abfd11903f5017606086c700ba5694abf4c0b807200d460555a58cda1b9aabfc00519dd4bc602b957e80bb001402e8ceea463019c91892ec992f16241a7405d8d32030436383af07820a1cad885e1076e4bc402e85e70d3206a40d383af07820a1c8e580c10cf2073c36385d9077a1e442be873f0caa00743c883c1226e325a978c69901821b1c1d783c1050e19e4ad881a9034e472c0e785d9077a179c3c787870afa4bc40188c97064a569438281a10eea1ddc0bd4c97834e06940a586c1144e27ac64b899ea5e31a640e7801d25e156c60d481a7239612148e88d4d17c212245ee4d4d8946125c6ce400581820f040d383af035200146a695b12b66472c1438dccab6712148e884ad17c2122c5ee55b1800a56c42538be4ab6312b40024d4d800a12b46a655af818629eaad1c7191b59564e2918c52ab171c646e452ff86c6233c9c84dcd8cee37328dfc2931ad9382e39187191bbd35365f8871919b9300e350925280bb1f2c382400599ba069c0d4805d000a2ef45ee91cb179e509c38c91bb17e2232c0d481a723962f3c32f92890e462f846a68be4800b339466e80c10782069c1d781a50352472c14380051816197c01c8e0b1196233c8dd836303be562c17a817d030e06346038c031c2701649484e0b8352069c8e58c0b0cbe1c649448723185630746108d4d895e4742002c6771c1635340024e0b8352069c8e586770e321c8c68f8f7b1b9b140404a4d4d8cbe509c5fcd1bf2b1d001601a8265284e516438c882d10620014033806510060d8c06284df0dd22fe43638dc880bb337402e80c09993332435286a11aa1332670586a91a912fe66a686a30d4e382a1a7c06708e5017602e87f506c646144678dcd24090176ad18bf90cba01748c288cb0e324814ac792890d061a2c6648d4d183a37246e88d39283e0d3c9d68c569a9b06a46a68d511c1630cca2b941f18c935362418d4d24a6564c6624d4dab263342664cd8d1b2a494c6cc405d80761974223887d08a648ac2b18ce10126023c0be805d00ca06946a692ff18ed017604780670126061c0be81a7035207441098cc9190a01747094cc9834a54ac0a38319199156960d381a500ae0512ad1cbf9177a2f64ad1868b17a6084c5e794271062220c6e655a3808219740d381a50d6a4d044658bc5230a46ec229922b28d2158c5fa8bcf0632015c0a54bf98cba069c0d28bf90d6a4d0446588cf230a46ec1b19455177a2f14020946908a648ac5e7856317ea015c703c31f02952fe634186850d0e568c3fa8e0728aa2fe2ad1d1851b99384e22080309c0f51545f84dcd8d161a2434386850d0619746e68e0717e22fe65fc925317f9381e01d92df08a2137cad18e071c26494c70b55a38cea568c9968e0aab4719d439987851c1e3554acec6c7247937362208be11ba2375496f87851b99565633b92fcab27061c04955918cba197c6ae805b1a11563e34386b4a5fb140423452fb80ce4b5e0c880909b7314343744d1b834e06a497d4b538eda567439f4b4d989a148c6b84b1f8a4631324d9c6430dd92646415808c84b309640ee40c181823372088c4e5150903066798991075e0f0414685eb0bb226cc060811104d22c7c0278513169a2d4c68d95a51509346e260959296a709a42758a84969b179c2ec804f009615fc2f58513022209a468d84eb16a615ac5a691d11909346e0278ce4984f02a40624b4d8bd6176422384890a262d3258fc0c117952c66674848b19dd04465de804f009a012c68d871f184604443c88c348223300c6058c19075e17641de85e7185e0ca42c28c26818330240608110924313ac252845082231c7c67740c184d226cc4c88033075e0f0414685eb034a17641de8b1f03ae071c33293e3105220c41b192d725fa1444490843900ce5184046848d092636846f18059065232241858b191676030408887da924317ac2ec85110cca4f8c4188363105a200c41481c704d200cc1d783c1051a563c2428db9011a00cc0d28a8514ca248427395a5018201643ed8111191136e60028061018a139c6dc558f8cca4f8c4188363105a200c1349461283e001406284e72b4a316c6de84b128954bf658f866527c620c41b189b3132200cc0d491b925fa5184a0f806700ca563662b94571a714bf696b8497075e09a41e0828d1b9a075c1d785d9077a179c2518d9d00b20ca46428581061615b459e52d78cca4f8c4188363105a200c13480330db2031400280a928c202342428795092e06446c0944b189d37fe24b84a91b7936e662d944b1b79317e3c88db8963f09a44c88033075e0f0414685eb034e17640d48c5f1bfe472c02b81e7045a144c96b8b1f09d635f469a8c830316019404687f30e1a493c3c38db4963f069458f8b3b0bb2179c97e811f0afe2d4a97ecc830d82128c5a652d78bb217ac28981a50bce161436c8b3b163e2d4c64bc749023e325a6ffc08b04721e5c6944ded88a21dac0474c5f9366085c62f8cf78352)))) (q (q (ReplayFast.packedGroup 6 0x300414c8441034e06a44c88925006126462f585d9009e143454b852d01422a5207dcced17da03ec1e08bed0bd626441d780bf050e33b40028cdd0bb236e428684c7185e472e13281109b730edc1e082bf034e06a40278d1b0062193c49287091b8930be28d8c4497db26441d783c1017e0a1c676800519ba17ac2ec8c09177a2f145f6850d17b212442438da497b306945ec80a117e32b2c53780c315052f660d381a917b12fb60d381a9009e2f660188bed19a92f3e1328cd4978b030436383af078202fc14395a4977b0f041db8bd893230ebc1e080bf050e03042f585d9087e18fc3268db88d87099468844c78a36314a07dc51b180102fe67681a9034e472c2f585d90a1a001460481a9034e073c026803123963394272894280bb1104674400587820edc0d486c3177a131c6de805d1bbe001416080fb0a46316a002c6c3098e2f945de8dbd00ce2f3c66e8c21000a02fc0d381a903a22fc47bd8265044236144c88c2f006210fc6d0848d178930be0338c2f00b212346d049919b0a3224adb8991285d30be132808f28c21fd433591bb1b4250bcadc4bf199ba1b0c0028bbd042e02fa594c3c1075e2ca410b8286898f14c42634be1985e30725e7c1a70352302c8e58bc0898f030466e80050d862ef405f85eb034e17640d484c717e22f3c8e5850d17c24af6336932c97e30ebc1e081d7050e131c66e80c1000a1b0c5de80bf0cda45a45f0cbe10a322fc2594c66d22d1131e3618bbd1bfe2ef42638b29183930be28c8c2a9653146c8b68c00898f337400286c3177a02fc06085eb07820ebc2ec80351652075c6178287098e14346ce93191441131e2638b29075e0f040eb8287150a10fc1d783c103ae0a1c0d381a9257a247c01852bd875e0f040eb828708b62a0a594ccdd0d8600145de80bf018217ac1e083af0bc217642f38b29050e4d7433685192b652ca6263803519ba1b0c0608005177a02fc2f581a70bb206a48e5850d257a085c69c8065011e1fd43f988010e1a309c9608b28a57b019c2f586c30bb206a40d391cb0a1a131c01a8cdd000a2ef405f80c1011e14643fa8801184e2ca610b81cf034e06a44df931903c600c43608a22937f17ac1e085e1076e17642f381a9058226fa510c5191b59131e51087f30e1a337413282570d8603040028bbd017e19b42638b290a324af4ad9d1691a3d4af628c82570bd6069c2f085d90bce06a48e5850d2632146c646d16d23812ca613282570bd6069c2ec81a91a2a472c28693191b924b0410b8d38898f33743618005177a131c05f4a2199ba09943618005177a02fc08a84c780ce019469c82171a29045601a808e817f17ac0d381a50bb206a46118be91bb2370401a84930872019c29892bd04ca34640e791cb0a1a131c6d28b291442288c05f803100ae323408a844f8fea023a08ad1850fbe045422752bd98462fa46ec8dc10a62019c2498035011e1fd44008c2722da31725dec005177a33ba617c49f2b652ef65de80c107820ebc3368c2f0d8e085c707c2870dcd30be5de8221261e30ba6f1c4a309523682617ccdd0d8630bc6f4871b1c1d30beadd91c70352069c2208bbd03a200c40198de3182e3064a2a87f5230a48ac3c88c2e9bc756ec8e381a9034e11045de81d1006200cc36192bd1b423614a2a87f5230a48ac3c88de2a57b3374add91c70352069c2208bbd03a200c495e871b1b594af6272803319ba1c6c6c694550fea46149aa92bd1a3e015c64951f5850e1baa8dfc1911af92ef68df930f0d8646fc060866d088217ac0d385d9035247d43638bbd039e472c018850d03c61ba25dec0c1237e47d43638cdd0d8619b42f583c1075e17641438bbd1b7147d68fa95bb8d862f9466e871b17e147d666e86c3237e030433685eb0bb247d460780652b7a56ec2868bc1011e1fcc38692c1265a30aaaddd5bd23ea303c0328cdd237e069c0d491cb096256ec6058c2b2b7f023c91c92c0ab7b47d436184a9184147d68df930f23e956ee1d783c10352069c8e5828719ba0edca2582bf04720e645e955b980b23222adbcc8903163612993c065264e4b028faccdd0d8646fc060866d0bd617648fa850d265a00d422081a7035248340e7803100ae56dc032808f0fea1fcc8c2870d2582377c6d68c9309ca4af2adbd20d0352069c22081cf0062015c69e8d3518ee1394ada87f5230a4af2adac18d0125483601a920d1a7a34d468295b3a8d245ec9aa520d806a019404787f50fe646ec38692c11a3e51a46d651f5a38e46fa5dec4b104720e645de51bf8d86001466e81a70352308c5f48dd91a8246fc6d291cb047946fe032803509ca127c04787f50fe6461438684510c5623140fd91bf18b91b0e00286c319dd35b66a48d39165f148c62446c380ba2cbc66e83c1076e0b140d481a7075e1b0c14381cf03c6085c0188dc5124d2fd620c8bdda3ea43925ecc2c11ad92f0601a803b18312cbe1d783c10d860a1c02e81a907820edc07d821705811b0e02e80c1165e1b0c3608cdd07820edc5ec82c1058a08845e083af076e10aa5eccbd9075e0edc92e4bd999ba2f4e5e982d1059e2a025e9ca7b05a62a4a5e2c66b28c12f069f58d4d177b449c55f4b2f8a021baa361ccdd00ba03043368bbd0dd61b9c36181a9034e193c3268031165e1e445fe4b5fa41a0312597cbdd17e20f041db8b5f178a) (ReplayFast.packedGroup 6 0x23c3f9870d244257946539315052657149188ccc997f37046118d41197e00d434b88bb011e37e43f995bd2b8931766118c07181e30cc24c88ba98af1ef46fa8c5d1b82315c6b08c1d19e63194a0f87f30e1a4cd469c80052426562a632c4ab1b7a121425295d71b3931763de800500be317424c8c650106576401a808f0fe64884af380832bca30f2af3c005010633cc29195e524263312af2c689266d578e36395db8a021b92aecc6890932300460395d91aef1fcc664d221266d31963448499000a017c67983c1076e0afc63280351826300460788c70a4620f4615888b0d8e11ccae2858d186531961db83c1057e001424c805f19e617ac2f085d90bce023c3f9870d1992313462492c123821b1c91895c518c9332624c800500be023c3f9870d076e0f0415f8cf30a4633246b886c72b8a48c46bb4cc9893233cc99a8d6d0d8e1c249188cc8a71319742284c5d800a017c6b48c2318ba00d424b808f0fe61c349c48cbf01063504a01c69711894e2662e80050f7a022c0a7808919e6148c6f892138d4a1b1c9094df58f7a001402f8cf307820edc6058ced011e1fd48dd93891bea080415f53899b8235845f688b31a2937d6002808b047a082402f8cf30f7a33b46fa9389131e2d34a2c8a20a7134b846794df5800a022c11e82090106017c6058cf30f7a33b404787f324421fd48dd80231ad234646118c5d197e51a4a3085230b2a36943348df11bf24e246fa4ceda48233b424b8dc1095612946de8d9d1b9a562a5a6cb4d1ac11ef6002808b010e1ef411e53ef895e5652630c691258207ec1538c4c8f7b0edc00280810782021c15f805f19e61ef458c95dd18c235c46ae8d2d189a35a460984a527dd3186aed940318c21c6462e5403abb21fcc38695e1118e500c6f855e19a82577e38c8d48abbb12bcaeb55db99e61214aeb84ad2b77128c6d247bd800a1ef4add84ad09523762addc081010a021c02f95db184632fc62e8d4113ae56eaaedc05f010e0214040872302af316c65d8c211a7a576401a80a90532055aaecd41f18111ef61db800501020f0404382bf010a33cc6968c4d1ad2304c6558d65006a12ac9f8941f1ae21fcc36386a30e1a4adc6bb87070f7a35ea8c9d1930f5d575e28091bcabab34f414c8c5aaba70df41ca8174aba31e5c6bd55cd89be1baa6c6d5cd1b19573e35282b525c157362918c4e98332f8460c85231bbd572e2829256ab9317842ec8620ab8f069c0d4864d0c9e00c2ae2c6a10e11570e32186e6ab7b0a4cade4e078af6381aae0c18d12094eee334830b277556f638681faab7700d4a0f80a902af055c3f955b98532061419b8341247207da88cd119243556de0d381a903a2021c01852378cd6011c318d2372435055e0e4870d03f607dc31881570fb556ce14c8a96ab3f35946ef92c11a794bf66e492cb998a01746a451cb8c020f743d74db9a20e1062676cd6909323582670cc1917c133664258876988314746154c198a3a2fc628d8dc897c317ac2f085d90bce316c8e0851918ad2f3e6248d490a3a34f2009c01302412c6635192e0926f46f4060c501051902fe24b88ea80bb061c2c7946a800b001449b80a119ba0f040d383af0352017401881cf050e02fc48f405d80ba001449b84b701821b0c05184c1090a33741e083af034a245448d8c0919ca33bc674865d16320a1c5f080c312452c661d783b7042a08ac66c842b19c201cc499836d03f924de060800500ba069c0d48b19039e0134117803108821b0c0d381a901f624da58cc0c1000a01743618ce519ba2c6460484df008233541329469105a200c6138bce97c333546728bd9808e19ac5ec9468979f45b46204b198a8a01724c7cd1f0a463112361c677009e12f497e40fb9632339202ec00500ba074461786c3018203ec36385eb0bb2143466e83c1034e0ebc0d4821f042a0a1c4c78bcf006218fc3744bcf9ef636141d783bd00963224190830314f91b0e2f585d9000a01740e88c2f0a1a33741e081a7075e06941de81a9179e088c10f8215050e2f8422080310096028404e832117e2306424e86c319062994527811714f930666d291cb1a312f863918da51a323704272804104ca19ac90d848717b345ec2284bcf80ba03ec06086c70bd6176400281d1185e14340888c23178b19b437241118e46337207dccdd01f604446118a218e3230aa088ccdd000a017407d821514422f3c0888bc517d904462f58cdd000a01742ec81d1185e143407d83af078208541438a2102222f3e0e881a7035211043558031014246c2510cddf0e323762088cbe1022228846ce4bc584ca146468f498f984209947bd46c38d86306207dc05d0446001202ec98f00ba2ef205fcbcf181101764c780fb000a017467484b32895017666e800519da02fc1d783c1050e03ec5e285eb0bb2143402e8c0919ca33bc24e8bd897db17ac2f085d90bce3074132935c931f0ebc1e080bf050e33b40028cdd01820edc15f8bed131e37149b3899104ca275ca138831110636e4965959e9b73247c61749d798ba0a646a049919a0a0a64622498f99ba2fb41db83c1057e03ec1d780bf050e00140d289910c9226c44c78265018634544eb9329243d264667683b707820afc07d8005034e06a402e8991006130be0d381a9087e013c0184bed876e0f0415f80fb19da001466e8c1d181e)) (q (ReplayFast.packedGroup 6 0xa4c60982bd246e131e2638da0982733cc2848067011e48dc3f98d350e1a518a5f8c0671ef6023c3f9870d0a361c246228293057a518c6824bbd804a49224c7c00519e604444c78b2900fa01fc011866d0d320094363865500ce023c3f992210e1a1c24382829328c6329c2ca876d1aa12ca634c86c707820edc594921696a702a4a1c498f80ce023c3f9870d000a33740888bbd16a6020c5f8862b0d1e30aca308217131d2fc6033808f0fe648842398bf10b1e33125f8c5230b1e30f25dec067011e1fcc910870d000a01fc03e8bbd08e62fc4960858f194d2fc6002807f00fa4b2a5dec68f0d2e35225a9c46f1ada3714a314b2f8046009433686c70d32195438288c78bc20edc1de85e716a5231667981a50352036406b84df04ae0a14684866b10fb11448bd921a8fd312ecaca444f802a001402a844f1aba128c00a800500a2113c63d80531a1201546ae81112ba24f3c6ac444f802a0014029805100aa00cc088844f0fd221f446288c704422cbc0338d8d177a2fc43fc898e97e3564c6d64bbd802a00140288c930a4630e23fccb4d03161fe44184b2f9b3a321468a82631b01231e00a92550009231600a800500aa353243ec111002a00144628cf28fd31fa42278015000a33cc088866d10fa005469c8d49177a2cba3f4c44f002a001402a811119e607cc0328d4d0fd22ef46e288c70fe61c3496081fb0d2e3722463c033011d1fa600a88c500091cce03281f3011e1fcc38692c117e2567a227c015000a0444045844f03e61fa4032869d00a6014402a80330036005400e8cf30cda378c39988c718e6023c91b87f50fe6095c8c2870d27fa4b0426f93191925231e02a8de300ca00cc04787f50fe6461438692c12866014c679866b1a3e2316336887d8d8e1b9406986e68e67378c0328cf3190634440c69339264e50b43f98dad1b621c3436386550e6636d434a88c522da314a227c111002a46e40888015000a014c227887d00aa00cc4638221031a024c3fa91852376304c6be94151a19304e00a800500aa014c0198c131a224df46914c13969a4fec62f8db084c719ac1314b4d8cd64f824dfc9bf14a6046453449bf823e046c52648c782220054002844f10fa0144463822118fd231e00a800500a601446398055190619ac6448033022233cc0c880930fea46148dd93fd2436137c12b9319002a0014028871b192521f62278015000a014c0288055006634d463b8d050cd656d43fa918527951fa600a800500a6069c2f085e723ba08e41ce878f070e1ef60b885a6889f00549878111822212b408887bd19e6121497a95ba822333bc3de808b19e606940d4844f0882044443e8033007600e401b95b7189a1fa406f8c5b18ad21f6088844f0f7a21f446389bf18ca231c6798c4d088256dc67b805500a2014c6298c831a220184047818d0fea50b48dd8b4d1b6126fe3de844f10fa11044df95b700aa568c6ae49bf8f7a113c088887d118e33cc4df8c5b1bbe1c646b249bf9aba34d46098065137e023a62dc677283126fe6ae8dc518b9231e6798c4d002a495a43ec111089e1ef4679887d137e005402f80812b9635944638d3c937f21f42278c65137d231e62d95ab118d319667983c1076e565c58c49bf90fa04443de89bf1a5a35940328c6500a24aec63d4c65ab9633ca4dfcc131b8a26fc030808f18bb1fcc38693152bc1304e07189bf8e3226fa43ec7bd089e1104adb805300a2021c0888cf310fa31ec6398c890e3214146498cf71872018491b82570dd521f6ada87f5230a21f25a6c8b30cea095c04a49bf8bd617842ec85e719191fa66888c830cf20a140f883150481113e3de808b19e626fc5a6844f006600ec01c87e90a56304c611c50919c9304e0d281a901be0a1468884cb25e91fa662e8cf2889f33cc0d281a9089e1c8c06c95cb01ae304c12b8285110a1fa47bd4c1389be4e24626444f99e600546118c1309be113c8c293890e463132611c053002a095c22791bb11663352227c44f0352019c03280612b19304e0d280dc969b33cc0d281a91ac2019c5a6808f0fea0d8c8c291bb119e304c61180df2b224a22611c4df0a0a14246b2920f1ab9304e6798257050a22cc6844b4d834a06a461147e98fd222ca4dfc7bd137e304cac580bd19e606940d480670d12023c3fa87f3230a46ec91084730e3232fc6328dad169a1424459825701bd319632e872318ca114265fc0bd00aa014c6d68d1f0cba4ff43918c6589a2503a62ecc4d24ad315e1428f7a989b14142848da0982733cc019803b00721c645a6c1a5035236b46098d1e937f26fc6268b4c984700cc6114c4d80fe45b24dfc3c1076e0b044df8d611ae2148c07b8c4c984700ec01c8d5d1a12304e2848a21850a037a4dfca2100ca1ef405e8719182600540198053011e347ca1b89be982733ccae58e0a9443577c69647bd800a315c03f8c5d0f7a578469647bd800a315c03f8c5d19e61ef46328c23197e00d45108c12997f001402f808f0fe61c3498a86f9000a01fc03e92fc9847001402f8d69184635046f880352b7d31763de8cf318ba3196676849718ca370262ecc5719e61b1c002807d00fe1ef402f8cbf18ba307469c8cb7006a023c3f9870d262a4adc14995c51ba13176002805f0f7a315c03f807d19e61b1c65f8ccd18ba1a846fad2531869333667986c7006a) (q (ReplayFast.packedGroup 6 0x30ae0a890e098471ddc1af4013815200f40094c2182a6070260ed1e70f6d3066204946c982f13442fb85ce981f17442ed8c0b8eae5382603c3bb075607841444c0185820b1405994ba97e30f94a4a94c897db18040d84be18c1a06ea3b9c77325dd2f3e37f8b788a0f014c14281f089f713ec28385ec979700ecacd4bc18072197c4824b2f8ada0c2c0904b2980ca4c524ebd18523764d1a4e9c059273d204625f881093a3011c3358452939f01dc080819302ed2646363898f8d461c12463c30b03bd231600a91b08bd7185c3ec44c788ae1332227c7050eea528207dc33703f9037e06f80fb17950446672848919d103ee4e98cf3034e06a408880052b96495c28480fb03a200c42208223139d03ee088800524aa044400289d319e6274407d848524ae142446281a90782069c1db82bf089e264449289270061113e07d848519e6274c08880052b96274492b84df0a1206a40d280d704ae2314263887d0972263c6d24111813603ee67983c10bc20edc2f3844f000a01ec03c807500ee0afc2d281110bd6231c6b48d61195603ec2c78ace918f113c00283b700f20f0403a82bf0bd6044403d85e10bce01dc2d28cf313ae03ec46380972785231e6538299187903ee07d86c3094e231a2f5c07b0bc2179c03b85a5152a2a6c04b85b914a10446227800500f617842f380770b4a33cc5978111045e17aa088c07b022117ae002807b00ea0edc03c83c1057e37142f58a95153611c45f6444f93a633cc2f085e72b96274497a8b291a3601ec03c807500ee169476684c701f61a6422744c78352069406b825724ae137c43e84c6965333cc4e992f513a2572c5e08b29014a273c22095b7073a08ea4e7d25719e606a40d280d704ae137c4e880fb118a273c68c8da510fb19ac43e4b2993a6495c67981a9034a035c37095cb00f601e403a8b289783274c67995cb044611fc5e08b2f00ea113a5e0ccf313a6274497a81a508fe08dc11181a7075e17841db85d9077a179c0528d010f221e2c2be83230b460d740a58b5382f60672594d5ad089d2c7e0a88c9e944303bc54a49d3802a012400249d1834a06a414280d6898f131c6ce49cf834a06a406c84df01ae095c4c7865d10fa4e6a4c7c7231b4121f6023887c918b34246ae80471189231eaea8d648e671a5c039870d249517ae1e083af14f608bc143444f889e17ac2f085d90bce377c6e4851b2381113e1e083b705821cca0abc0470cd6486a088cd611ae201d458f40df99e6113c06f8157022235343f48dfe8e6703dc6708be10a4636f20abc0df090a3374227811119e60f042f083b70bce110434e95b702ae00140428081057e28846e2873308f62f3c2d388c70952377a463c3b707820afc1de878f06b62a44463851d19760cdc6c248c7987a0cdc62747338882113cadb8cf30222037c3f48733094634d2399c11119ba037c220844f2b6e055c0028085010233cc1db83c1057e28843f4898f0d3a12142f085e70e661e3c2d3847a8e67128c6d691bf264d055e06f848519e64bd42518ce481bf33742278cf302220f040d383b70352037c4c78157088256dc25a93eb057e2c646e289d10062017c04295cb076e0f0415f8dc5139e274c1de808f0fea1fcc386873318c2303c6248ca71aaa2d4c3cb835b16c91cce2f585e10bb2179c6158d49238250ec66240df81be055e3998ce881bf037c8b68441089e56dc0ab806500c231220abc3b70882113cadb83c1057e33740d481a701be00c40e795c702ae044467992f70d3a1c2446340df82ae044467992f70882113cadb8cdd078206941db81a900be021404082bf144237144638285045a037c26f8b290076023c3fa87f3230a1c34228959f0c5607ec624851d1a912ca66598d351b5a35f4348923a94431a7497048c7918e1c6c6d0959f007656aa463c1a50352347c6d68039246e023c12b87f501be46149ff41578e6633742278cf3022219b4002802502ae231c59495b701024fa45109241263248346208c009653113c66e8733000a055c463805f19e604443368c1d006a023c3f9870d165201fc69c92c1265a3722594cb2919c128862278cdd0e6600140ab88c700be009467981110cda0f041db95b7010a02049f482bf1782023c3fa822d1442303c6038c012b72305a510c3bd076e0d6c5108d35194e312421b84e5015224f4a1c8ab49443302c5108cb317e230f2605cd7d189e2fc627295b294430edc1de8367066e56e41ad8c5309ca2ad20abc05f004a36f4adb80850102055a463c0050046009466e844f19e6044433683c1076e2fc4510869d2b6e020415f8a951b8a1b1c38388c70ca92886002805f0e6633740888cf3183a2cbc01a808f0fe61c345104bf1a43e001402f873319ba044467984b1183a00d404787f30e1a288434c8b2900fe01f469c8cb71baa494c96e8dd09443017c6e492c11a7201fc6704733889e044467980670e6600d44c78a21181630841168c170322024c3f9922125aa30cc34d85191bea30aa510c73300723354679844f0e6600ec0d281a9050a308c06f498f807200ec0d281a90fd22f04688850514411cce2278cf3131e572c5f8898f08de33743998c19182701fc92a473387820edc16080f708de2f8467087331a792fc64c78cf3022219b436386990dca1b9c2828257050a2fc467985090a0a1a6436380670e12) (ReplayFast.packedGroup 6 0x5836339866f064d582e28286eaac131bc407182c2ac0f155c8ccc4572331581633a86e683df04ec0f78326ac07020c161560183a60744160528da51a1eaaaffc0f32b0557f633c86e6abf7080c16155f98ec61eeaafbc2e70eaa1d3c10648818f4e2202afac5572be7182422b857cabdf43e4af786f12a6d57be1fc910521f2070c19f80e32bde2192af8d0f92a6d57be12282c4abdb32ac11c55eb8c12442a19fc3fb0f6a0cfc0e055e980a2014c19351c98c1247229ffd3ff11614bf630683e725f9483e2af85ec91630f3420d46ef994e0f9c0d2860d276e22c4377920f1ac1579e0e781d50645579637b8e00abab1d5c30595d4abc323d43d753d388024f4aa90c40b2a41577e190867d064957663a087a0abab04fc88540798476090c03c91a69033012c0a24273903209caae8c3f50835572e03e817085430fdc87c885905422192ae3c24704d956fe892841aab7b449488e55bb89c63332adcc6090a1556de3f6890cab6b17942eb857eab670e4c67b55b1a2761062ad6c24b05aa0a22ad5cfdf0ad23efaacfc5fb2b3d568e2fd83cf2b3f04640d7559780ea01e415f559582ce542a0f5c3e503d651b2ac9c6470c9a1c12ac8c6a50e0d563620082e706ba55f494fc75d029e4a7aac5c3dd225156262ae876f0e9e1cfa94ec401253a54daabfc6f51fed43fe20090feaafb0b9c1ad54bb817a52eaabdc1831c51559e1f2813b019e06d2a9cc8f521f23352a98cf871da20a9c7d1552b85363fd244fc89f0f51541e03b8170a4cf0cbc93354e1809202926cec60b1b3953762b085eca9971ed41a18f88a993100466a815f25390c4618883c6a98b2164409526787ee0ce414f9266a9771fb45f647b78f6e315c48354b985ce1ddc1ae54a78d8208fa87fc24b057e458c07186f121fd52660f68bf0a92b1014879c2db21e5523e16d8432a90b121435a53ab80f24eaa90bc40d242d51be3ec8fbaa8db033c1434df58c1637d2a33c5fd09ce1ebaa17c2e7270e44b43d2942ea8c70fbc1b68418a87749143a5543985d20404190543787a21eb2a19c7810f9d0a8615087baa85f0b9c89684090f4e0832a16c75702720c9aa0ac7772481485e3818701242d503e3aa81e9064d4ffe66c9566a7fb174c2d253f980de55fa9f4cdc5121d4f860b484770b514f4e88290f90f6a51bc0e053cb8ba6178c28953c583aa487a9bec3f526f946b6a9b91ad03854f0e8ad8bec85bf091c16f539f87a245029cdc7a7049e0f1a9c3c3e503da1d54191537d91ea24049bbcc411b89484606a9210a6ab1c4c3d7534783da1d541935345a20e070299cc557252d0e9630087ae85bf0b7c43242a1874a0a841a3531d91ee1eba98ac1a705d244aa97dc60107ba4bec0d7530f8d7a1d543ce530983d604d419352fd827655ea97dd15b223920664258818a5ef04a409d8030a5df44ec20d4df98c1237e296fc02b01e54b6605192d7829e067a965c0bd2acd4aee8eb8871220a47ea954c63926114a0e028931ca4af02f45f6525383c20c9a129c3bb075a0f04129524b87760eb4191524985ce49060ff835ca4770554795473f85d61cfa8f5c2eb0e9e47aa918c7752689487e1748030a42f0f94895914905d61952909c60908ae36842be52118c1a06f2907c1290061479e20f91e70375094e8a48253078d483604084c8a3cf014406d51dd8376107c0289058a3832ef432a802b01e935b66b68328a37f0f1c8a4824f0ca946266dc91fca2db441c20a513180aa11b288fc02702ed382e36c8ff29bff133495484c29bf3115c2854df5827e06f26f8c8f71bc70f446c64ddf8e0619526eac4572311374612793f89b930fbc89e4dc58fde10626e0d11d021e1d042c14dbd87e6070a6dac3e901aa0a326d8c7ef083536b60a7819c994f0f9c6534da582be07026d0c5e30a1536761f2813f01aa06f26c6c6d92a61361609c85829b0304fc6be445988b21a026bec4570b05083632a8771041a0d726b8c6db1fe535b61dd828e9ad30c441474d658d821e823bdc3f308351dc63b8877b0ca935861f3841e9abb01bc88f4d5987fe52e26a8c3dd294d3536021942c9797122c5e54b2f80862cba6a4c0652b71350603292d69a7b125c97d4d3989424aea69ac047278934b633593d29a4712849c34d1f80ca48ea377c0170ddd316e3ab8c5a988b19ec6224c3d8c1630f268dc65b2b1d231e33488c69a33102ca9c4d158aae5572688c3e7299534261ea949899ef0f94a644515895a1452677c043285d33b601f9354808b01149e54ce180d64b622aac43d0aa91f760e587dc8493072c12447fd83961ff2639c2d518e5317e1ec8c5e99ab0feca424bed87ba2fb2666c04727f933160399462997f17e4a834cbb89464b7a65bc04526f932ce0ca952a995701dca334ca78c16523a2cac0710b29327e89c9210916306944584c9387c606e2283c6790a0d274e33d89d2991b12fc9bb4c89810e44c2642c05b250531ee200910521f231ea641d50123ce439263dc7b503821d740a785a698e71034381820322c531962f88c618a7a186262fc5ff2b1131768de92f5050d04f609e81bc98b70b9c09f95b098af0f74300881511ee06bca62911c98a717e408c83dd035d313e0ff927a989b184c20587ca9893232cac74c4588ca1834abe4c41a20a43e40e0833b0f6d30f609f8c398eae1602619c3e929b9))))) (q (q (q (ReplayFast.packedGroup 6 0x315c5f683bb21ed5cbe8fc8a80ae5b22e430c572b810a120240fc81f0c315c5e3558654ae232be42e08b5080ab015423451318a1244c2b6ed71114b216dc56746cfae2e5b7212ac2550d9d5bbeb778466ae5321cc20b5727983a1862b92c3b307520c8ab91c0270032036a750c4eb1d415c860828144ae37073cb8d571f87ea47a2b88c5c12e2149361ef924c9beb0f9c6fa53838ab64e0ab6ed6dd14b14bde97b841eae3b0f3c0d8571b83a60a22b8cd2a70f3957461e895d0ae2f17042dd8a5cabd357a482c571594ae5c4e2de8ac2ae2316d452f570f8da2037a9eac55f27a95c362f885ef15a93afe13382651d7d5c2e3489202ae135bac56052658ce211aa5d8d26506952c2eb848b0b0b6e2ec2b84c5bd0b5e2c32b83c3f52b7d5c16a128322addf016cb7754dd85d20efc17594dcae070f9c9e283250646073c97b57018c1a142ab7fc3d12b4d5bf60e781d1047d5bee1c8813921bd5bd60e796f4adf311a400d8654a7070ba49c153d585d24f524d9c63913655bde3ac8322a37f0f948df56f583a208e2b79c67708c944c633b91308eff102c3bf82eea74706640cb93a2903f207c0e04f818f460b9c7c056f180de03eab77c3e500aa01646b656ed80fa01fcabe56eb952e0b3454256e9a20a47f290fc3e7034a452490f83c6adcf0a7414c8f90adcb449420e56e38e8256fe1e895bf286d5b861f996df8c32207c0e156dd8b7a2b3288fc01f223d544e36f83db2a255b6eb1992351b495b660108015029506fe1fe81beac4b057c0e2474d8e9a5892b45cc5f227622c2424d515109254ea1d2c3dd102a23dc5f683a5017a5a2ab6bd53b053f454c6c641bfa20a216443281bf053e0d12154c6f705c20fec16796a5048e241c410884f0f7607041a182a8adab155c63d56d3a2a61ebab68c6752ae355c437256cf82ce082c1b056cd826606f268ac60b1a291fe601d87f8ad970244415921aad93182c0dd51c181e24702b63c38703fe4d4c60c56c580fa05cab61c67903e1469e04191a6ad2b32140f886790a15572eb4a95caa81f0e4ca07546d83c651b21aac0cf025e06d2083c355020d5b0602492588e77005c00a80f286cb0754016802302e60d92083c1070e760bcaa3fc3d528fd5afe1ce81a0a8ff17eca3f548f872e523ab5ec6750eb55ac6306812f2d6159360b1964c90f721ec66a56bb8eae52f2b5cc15f29d148461f49210827b182c1f480cf02795ade3688db4ac8f054479c55f987f657e28acc40922b109761e9825d060a0bdcb2356b58efa05ca186c3cb06195ace1d581baad6303440db56af90e25ab687c961ead570f443d756a98ede15742d152298d4e48a2b53d1ad11e95a9612383d3100d5a8e1eb87b0989f0e1c62756a186d60c32b4fc0f90d594a7e20481ff0802313c94f835c90eb460c40382fd04dd0d1e17083ef2c5e21d41a3568983c65a22affc029004657fab4ed1072c5d58de0f28286a25358dc89456918c12144cb488510ad370a1c36386790dc95a6608b81431dfd5a5e7d08fa30e223e7a078c029004603c2b4ac027004203d2b49c775257d1f3e3bb87cead23115c2a4568f87c20b5ca56434986d60d22b46c3e105b652b2b45c6d10515205e40b8d08ad13034c14342af85ae10141f082aead0f10048c442ef85de0d72b42c2d503fe102487f568385aa07fc2049162a2870fd48a15681896e0292b3fc57f0b021d4c234567d8a923f8a989d31304710bc63d282f1078d59ee324864f0e0959e6013801901b146b688290f92359459e3a485f90236459a92ec40507c20b5492e5655a25244740879654abb3576488e567787964502b3ac3d71b1959ceb19915b197d59c636091b6acdb0f74b36566f86de56c4684566d920e243c6e2d63d1b8959ae0e781d1047559a63be879eaccf012406c415582aa53a2b32c2ed06bd0a8615088f4acc70d0c3da48af8ec622ba9adc43926b5597e88290f92c2654dc071965eacc30e1c1ae564b8476592c120565f8de20b22a19c235034510c62028430885b102ca19437f88060dfc216565d8d3a195217dd0f92a7509b617d826ca6b701cc9ad8cc4acb71b04120565383fe0b641bf9652aab710240ff82d906fe596c412890d0f6a54dc3ae86f12ab5596e1bf82d90802584c0e0965981c6053cb27d64f1831595e20587770fa61f2ab2ac7412215594e20187d30eee4be2b28c1f301c60afab27c3bb189d58f61ee963cac9b0bb4627564b809a55ba46ec24711b953a61fd94e8ac930b64219564790da24043d5564584160afa159c2b326a5456688290f927a60eec8d642af84964564483882123590aae15783a30555590e339828aac831d743cf563fa332178c8ff563d902a23dc8948307223958ee3a9874d1bbd58e6337875aac6f0c2c88e56358ea61e82b19c3d50bf6047c0d7563190e658be1f78418a2b30f74300881511ee45628d6c401235958b602581429b4b0fe46d2515997da45643d7562b8d361e0ab14c815035d589e20282d7085958963a98654ac4700a400d80d8ac43111421f857c80a7014c0288320ac3f0fd4a694ddf8e02377ab0ec0150289304e192805706450b161628c130581586e00f801501b55866015801d01ad585e20081c0ac2b100462056138802070a2c2c6090a26178c2c25611a34a107aaa2c3df080a5512b07c25101964d7aa5fc741297d) (ReplayFast.packedGroup 6 0x12142518489000e4a9cbba8e75216e08bc33385692eaa011c9fd88311106351422a40078f16128c00380c7045e3932003c78b0f0e5ddc002878f000e122425190b721965dc474740c78f165ddc00284890ad20484baa8f6b060a031a090c78b0f0e5ddc002878f000e15a433384a30242011c18293fb018e20a44178f711c761c3447193eb046a1d2c7658f510c5e3382090c78b090a1a6c23f8e54800f121429597812eea08bc1119361254e1624003849b214640348398f6110be0cdc0378189101a4b9c1d34007893640a2002c78b000a001c090848f06ea5e1c111903086eb204425494051cb5048681a8223280a5e1a003c0050f16001c7f140c78312104a003c78b000e123c7eb4007800a1e1c3c5844f018e001c6f48d29095208bc5fe40078f161e1c0028007089e031c24292a706ea5ddc35f869b0312167c2548f7b039e506c8de856308260c1c790847b087e04822cfc00710221e2c3c38005089e031c24292a706ea10fcbbb86bf0d3639540e7941b237a158c20983071c5211ec090c76f0b3e048432a4413866e0dc442f84130e1a18b2227d0cb0952204474740c7aeee1e2c0028485254e0dd419b86bf060a19a440880c708d6158c209818906e1104e430885f11c21c34bb943759ee212a44088e3a8243135c2bc40c780660164bc283a6800f001421f84852eee1afc3c787870d361e2c1d887a50f4e38646f586550952123c0e781d12bce2ffc6eb8d2b1aae4d8495383050efa334c19b89e0800b10fc24286bf0d361e2ca08800727d6048400283b907621e941e187a718d6113c32a96f91c22073c0e88501051e34ac6ab82c91c0a09ac15389b0800b048400393eb090a4a9ca0897770f0e1e2c0638e1719a231a40c494051aaa0dd45fe823500f600121bac337006a35241d38d7b045234a2063c485000e031c00384850d362312090c00728221e2c09094051d590486a08878b2eee121400392a71d32062461a87871d8a30dc19b80c70066016c1d38eaa818f002c35f87870d3611ac23484ff09ea15e4bbe400b8b3e5282003d4112eee1afc3c787870f16001c063822f046a1b0c145800b1d8a3aec7558eb31d863ab4182866904ce076c414870d198a10cc1688a8080171afc24280c7009e11ac64684df28221b0c117823505161e2c3c39777000e002c81f9019200a40ec182803f04ca07744168803184e3b8c03a80a5285a29f2005c0c7009e1214bbb878b001605f40c492191e71002e063822f0f16002c01f8f8480171afc24280c7009e11ac64684df046a1e2c3c3977702423fec2b18fa9060a4fec417886311c6202c416880310521c347eb807300150486117878b1f09031e06384128017002c0fd862b0c5e1d2a005c37106660cbc14a800a818f1e2c24b8fd680170dd41e882cd018a031c005860110ca048440981ae88271e2c72642e399c2309c4018838800f50442428223042e0874bc19789000e016423487e909be0b8c0c88e4c85c70b8c01c93fb105a20c440183630826019c04644138072414c75d8265243a0232171ce5d1c3a3a2c0ee8265007e20b41d38803065a309c70f93ad0e2a3a32003d7851e4e001c7148e1d007a231c1d3882f05c64f32003c039000e4fea171c3ef105e238c40588290cd207cc3ae80071cba38a470e84130ada2cbc132874b001603f417186331c760d2c107885b05261f74403400790620d8c417880b1a7a3c7c59780071a995e267478497216d5e1ebc38497095242a2bc3ce7f091e39d2bc2c191031e38a2bc1ce55092e403abbad7752152126c8454f2786060c147935781af0239b424d8e7eaf0312a42519094a64f00d4993577f8912125c736577588de123cbba577da21611eaa2ec32d28b95dee01c808eaef3019404752478d2e491abbbc78b0f1e3eeabbad095091242a2839d073214640347b0902903120cdc1828370aee71d2c31793dea48b49140ef517b808e45eabb8c07b23714fa69f487b4aedf438cbb6c81511724392875c3f521d65742bb5c60529015da63029510aecf180c2be576587c65b22bb1c5e30baa15f2a63c611298d5d862ed861ea18b43142b4908eaebf18242be575d8a7e2b2ab0ec0212c395d6ebad8191094641cabadce6d1cc612240c48e75254e38ea8bdd17b08a95d661ef9725085d524e3019492aeaf180c2be85db0c455d5680784892019327e1e582d30db6327aba9c60703795616301910a9adb0f940f08d6ca65f561437287a7265d48d6ac5923503815d466849235184105561708154ae9f0b4c458574d87a20fd430c88b7117222fc87c88f70fde54243d684190eba1d041b3879ca97b0b9c1bd94bcae970f4416986db29de22c2ba4c2d3082d5d1e1b48416ae8b1a7423d574387aa06bab26c401038952e61be94b8ac4b0e746b2555d8c1655726c0c7571b0134f601c8d3cac030fe4b125581870a593262dc3e718b5231e02188c687830f54ac043af8782037c36883af051902c603980b0906b01cc41a5413808e504a600d6011801535e1fd94d6a9eb0f44a7a51938be6464a9eac3cf27a90bc60d382f0a93319bca4c5741877217b2b9fd36506415cf61ed87acae7705ac9865739ae7228a42d78a26a63b0f4498e542d872a50b2b9cc5b50b7628ea9ead5b10361049609293d4ae6f19ec2365735a2b647e2b99c3f318415cc60419278a1ef)) (q (ReplayFast.packedGroup 6 0xefc1dc835b0f4a177c3d185e50b4a1e0c35084951a56358a6abcc51089a01c41158215045e355c6bd8485173a1254a0d8d831a7632e46e9859111ce321c2bd879c9aaf314403884850bbe17942d3936298d71c6467c4c5198d601c42428c51254e1104226822b044e08bc3d387a5039e1e7433e86550d4612846ab8d5e98d70f0c1138c511b0e1a8c0388485009a19fc2d5822b254e113411783b1094e37ac36188db051a31aa6f5cd67197b1c646f04c6ba3be07c2628c071186e113261fcc3f092212746cf4c3f9b7e122c6d14c37892a33aa5cec4950942367a583c7191c2111361178cf080e308bc038844d160e370a226c071045e3814386822b1b1208546a182271ad6113466092210f4601cc34b8cc525b6491c9608ce105260cb474c8589258a37ca583c22f042a089c11580711ad61104702870d1b12350c2268cc10f4e17a41e285df0bae073c5838df30d220a6c0fc8b9d067248a46fd4b9d9be635ac33c87151bdd2c1e2418e1c889b1e9c3d1806f27be0cdc960868303ee34a46f940719c0a1c341158227042a1e9c1dc87a3077e337c63588cb230a31441ad80710d164cd458387a50bbe1e8c2f28cb1187e01d45ce8ccf089a32e42d280730f064b043508cc6889b1e9c2f483c50bbe175c0e784410d4e48a46c386790cfa32d46618ccb089a32f425b92a2973b177c2f2875d06724c042d381f919720a6c9cb8cc6960f01bc9ef92b703f64b046c78d97052637a2038c215077e0ee41158c5106b6089c7028cdf24420f0c3d287a319522c1c6bd8d3b00e216542398d530b121e0c35082c1186e03dc6254b0798a20854654822b1a660efc1dc835b044e381466f8c6b119a229c47285df0bca37ac3538d530b4e164419d8b0701462e726f5ce5d08821e9c3d281cf1b0e195469b867d1a9e37ac6a9833b1d571cac9d04deb8f4a1e8c6f587829cbb11043d387a50f46073c34186871b0e19546a98d370cfa1e0c6a78deb8b1215a40c485c698a30854113822b19be31ac465918518a21a0c3458deb1af531461138e0519be1c343d287a318a2397499a81fb26760a4c1968e991d563ace35385a10f053aae910870d25824cec19681fb05261e943d18eab0f061a8467c4eab8f4e1e8c2c484731d553a661968e050e1a4b04910822b1d32365c6c78e1d25aa360a74cce050e1a4b04910924f18ce383470e8dd328ca491a72ecc51042a089c7028cdf2442397469d8e991d661e9c3d191649d674b546a94e5d842a08ac699822719be31ac46688a7119646141dc83bf1cba0d746f586391d6631e49a08d37096616ac2b18e570b12063c2e34eb380ee3ab60c991a49bd70854220804d0f4e1e942eb85e5039e361c32a8d370cfa07a46a78cb71bd631e272ec4410f4e17a41e285df0bae073c35392a72452361c25b86790cfa34dc69f8d47089a353a628cc5109063972755cde91b95397610a8e5c98a308546288e5d99d601cc66d4c51842a089c6288e1d1cb93a6638c8d4a9cbb0ee41e182c101ed38761158441045e1e9c3d281cf0d46543c32a4c519c3a0854113822b1c0a337c3868cdb266a319c19c8c509c3b0efc1dc821504560d741138e0519be1c343d383c30f46387415f8a911cba4cd414d8e5518c539763d387a318960a7472a8d4a9c3b0854702870d1c3a07e466d4e1d842a089c66f87a70f460a4c70e8d530536383472ac6a30e1d387610a8cdb042a089c1158e0519be0a6c14983bf07720d7403b88e51c3a028c22087a70f4a1e8c0e780f5223e162423a87690caa1c3c395867d1c11387610a82270456337c14d83bf07720d74071846f0f462e7ca9d890b0fd61c8c2944e058456089c10a822f039e23247028d6b1a5e356c70e8d790d164e046ba87a72882357c96388bd1ade1a843618e1f9ae61c5c6b34e1d8d161ad4963865d1ade357c6c386c31ace4c0470bc7171ac61a8c6b94e05845e085411588c918d633c26f5c19302023b7a6f4c6a10e1d361e3d387a5039e10fc33f8654889b19842b484e3089934a6149870e98d701343d387a5039e31ac2208d290cfe1954351871f0e321c8c70093ef1bc134a622087a70f4a073c69486550d061a8c9c88d578e3236ba694c6790cfa34a4345871f1a8d34a638f93811c0531ae6948c6b1b0e355c6f494411b3d37a640587a70f461c1435093011b6d361e6c1880b1afd35ee344868b1a75355e69d880b1a6d31ae3d387a5039e10fc33f86550d4231ac38f8d470d861c8c69f4c6b98d61c7c3918d572602371c3618dbe9aaf3fc43618de698d7365cac786590e4631aa694cd291a571c646e54d298e321c7c700880b1b5e1b0c668c7231bc131ae6c586c31b0d30de38693351a96148c69d4bff9b86369c2468bea965f197432d8db291c3506c2a0942490b7099c90d48398cf65612416c53d0db2464a405c65d09164a22401c3e3036918ce2b486670e9518be2c686930ed106fe1f983cb05c210540df8870855b0fc4168841b07420ab22cfc6f723d111561f991f6889f0f6c36d919286eb1e8c90b414d8be65b7a090c81511ee053488e40c78076198c229400784ce5b2a002c78b000e00141118f94800b0014242878f0f165d6c3c587872eee0014003977f2f02031c2518e4c818f428c8148e6d2116085c9f5900d1dda00e41a0882b27f5001e3c580051f921e2c3c39777000a) (q (ReplayFast.packedGroup 6 0x323a602c1910932361c34187a3180a332424c803719164c0464d86a10a323252602c1910932361c341805b19a600dc602827b0a064c0482c8c9b18761a842918c9499a712643d18cc9920a436c32c86f9052603e45e48e0099831264033846f1b0e1a0c33f805b0d5e01c43d2846d28361d6c26582f503c20c7c2818501180a323c0c8809121b61fdc149886319534d0c16e4c8f9a8e064432c8904980b00d401b8c0493bf22ec03886af048211345ea80711b0e12549808bfb0d42277a612c05b1c0d22ee6c380710d5e090445d8be317ff1a8c4efcdeb17e522ee22680710d5e09046c38bc9117634ec6e380650cb21c446e586a113be374a45dcd870cfe10fc3d385e9078a177c2eb81cf24521a8c45d8ba79c1a1c447f848bb9b0e1a8c45d8e011a96196403289df895a23c245dc67f088e1c4438b8ba71bba4b94a0c883d18520d8c01a86bb895a3502226c071089a35fc6c386bb1b061a7435182411176362235dc44d1afe361c35d86b91b111aee2268d7f1b0e01c45ed8d3300ca1abc24c82410d061e8c5e48d8b0e22363c96388c90e1a4ac2226c44d1b061aec6c4807117962f6a35dc07117b611346c1848d1a660f0c1dc87a3039e08a43398d5b13be1aec34c82c11b1e0a6c5bdc6f516f5277e6ad8d330f4e0f0c3d283b90f46195449082c11b1e0a6c37a89de92431e8cac9468d87860ee4378829b05821b044ea444d8f4e1e940e78441089a3624339965c889b34cc0e7803300e22f6c032844d1b2e110435782410d1a1a8c45dcd8f0e222f246c5468d8cba1a540388bdb086e01940e487a70f4a1e8c0e786550cf219f46c58d9328621cac46588c925d21c3436281fb1a52363a226c4410f4e17a43d283c50bbe175c3d192a70b421a9c91484850f06195c35f832d03fa3622019c071089a08a40198bdb1a66362465880650d161a346cb88bb124235fc9c888cf06c6061c5b5492180e22f6c1148d8911761a2c3d385e9078a177c2eb81cf087e19fc9148d831242332446449218bbe073c21f85d70f4e17a41e2867f2452360c0388bdb0452362445d868b11a6364c490827d258e362a490c5df039e10fc2eb87a70bd20f1433f92291b064bc464088e7806e017245dc4a5093235fc6c186a71b0d1a36038803317b634cc0328cb1089a08a46c492b7107a1c341b188c90d1a12b468d8d9325e2320401b94168d1b113411480331b1201c45ed827d1b1622ec24c868d1b0522ee3ae8d570d1b263c3888d8e8b2b00d432c892088fb13ac2284033889a08a40388033117616546a18cc100ca1a549728185107a0d8c6548da7007602442428bff11de0bd423e8c252ade07c46fb8639287e1a3223ec01500ae323c23e88e6995308a46a192e5107a0d8c0c28c25190a0bd44774c258452350c032827b184a00d40464595889a16543888bc919e92e9e69f8d371a7657746a345958066113445d868717922e9c6a38ca91a9619646bb86b5119248842ca8cd29aef1264669c98f1a752e9e5e4868700ca493c38688c9174e331c66192c70932263c65c4bc98f4e35da5d3c06519a6493a4c7c7a70f46263a45dc22900e22fac5ea8bc9174e37ac5f986a317c6125445d4deb8f4e1c445f78d7784fa57f25d3d2b70e1a232403887a70f4a1e8c0e78d8717be202c5f184410caa19e45f787110b5b1c145f94033889a08a403880330b5a2fac5ea8bc917f61a2c98186a70e1a361c464920517bd16b622087a70bd20f142ef85d7039e16b46a18ca91aa6018c0c286a72452361c33e8d371a9e2e9c5b545ad8b5a1a9c6fd8ccf2606334e0c2883d06c612b40494b6b894a508a2d6c06508821e9c3d281cf1b0e195432b867d0b5a334c345806501f61ad465a8ccb16d6232a669c5ad1982369c6fb818500764caa5d3c7f516d7461465d45ad895a128c6d34033889a08a41df83b906b601c40198d8718a238b45d385ad17d62f549dc8bde8b5b2e9c5b585ac974f1e943d18cc1199e32e465a8d7b0f06162423992c310152dae19b818516d622d49818dc296d71e943d1883b107a203c1b192b90122162401d87831b6d16b66a18ca91a7634dc0c2865d288d00ce038844d04521a0c0198d4317aa32a469d84991aee061424c8092806701c4226822900661a846fd8bfb199e374c24c9303030a0dcea2f883c80671a0c0388e2d089a08a41df83b906b61ab401983371972331c2d688c90e1a1be466240338bbe17942d2868326761c34464883b10c618e411480710f4e2e9c2d6837305260b54373803316d62fac5f9871117dd00ce341807100662fac9638bee806718e4341818521b600cc1b84ba78d0601c46e18ba72702375c3c28dce974f12b45f143738d064cec38688c91076218c11482cb00e20dcc2d64b6b80e2061424c837117fe0bd4642403385ea00cc0f845ad9792330424c938119a61e14665437386e6121447543738f4616b45b58bf31be6061424c837321d62e7a5b5c7a30dee163c5d345ad8b1e2daa226c07104821ae40e783bf07720d6c03882410ce611343d387a51b0e16b432a4d579a6632c46c188bb1b2d16b62208c510d82177c2f284410b5a0efc1dc835b0f4627fc5148a2f0ec6365c6a98337199d314634d8bdf092e367a34dc48909462f8a226c7a70f4a177c3d1869b0f06561c32a4071842a089c1158071090a11346288d5728f2) (ReplayFast.packedGroup 6 0x9ee01982110f4e1e94344849904f610fc33f923d0a3e1e9c96385ad0cfa1c646f095db1c0119f63d38d6f2bb6359a2d6c7230e2e35ca28fc03304f6361c35488c924424bb467f427b979609ea226c31f0a0d09ee13d8db30cfa00cc1088d5f0f4a1e8c38f8dab0e3236bcac9959c862f1e943d186a906b21e0a13dcce70932019c01d9331119e0d8c047403399b60c5c038844d11921c34019822517ae09ec5f1807325822fcc3468cc484f70c5c038827b089a2324386868b0f4e1e940e784410a3e16b435187e51b0e19541498bdf0cfa07ec8da856917ed16b618b807117e600cc1128bd70e3209ea28fc31700e200cc112827b072612141e183b10942129c5ef8be70cfe506449b8c84889b0c5c038844d17be19fc019822517ae09ec34587a70a3e4b1c5f787230dca14045f3451f862e01c42268bdf006608945eb827b090a1c8c38f8be72bae2fba226c0710066089418b8bd704f61a2c32e880b0d6a2f8c2428719089a2fca18bc27b006616b441b9185062e1a8413d8317165e09ec2d6870d1192508428f431784f6147c24c85ad0e1a232441e83630066089418b869b266235d234dc03304f616b441e83630e1a232428f8499062e019408a871f11a630c434d85071c050c5e33f87a5062e1d6c2bd879310d1147e2d6870d119220f41b18837230a09ec01982250a3e1bb435d48698a2a3272376c6ed1b0d147e28f86bb8d422cbc25694428d431e9418b867d0eb6158c3c98dbb0ce7197425292e28a3f14ac28f86730d41147e28f86738ce61e4c35d451f8d1622a428f8869095e358a454d4852bad21a628f84af0dfb1c7c6e3451f8cfe0f0c1d885d70bca506c46d8581051a147a376c6ed0e46385a376cd671b7e1a8c65e45ad84f612b42d646bb960e263c6eb46a18cb2196c7018de52bba373a2d6c27b006616b435d87931b7600ec35046bb84f616b435d86ed00ca00cc112827b0b5a337c4678363022a2324960933516520a4c6d78c55183602cc37e92b7196a01f43f293af1b3d1f963d387a31ca91bf66d787a70f4637a46db46ed84f616b435d88cf06c600ecbbc46bb965e510a350c65d0f4a0c5c33e875b0ac6114c8b794428b5b00cc11285ad19bd19ce33f87a5062e1d6c2bd851518f916b6032827b258216b43398cd08d3719fc3d3831703c2380c61885090dd919ce34d827a8b5b09ec345933500ca4b042d688c9119e0d8c08a86730d372ca4346c29324e119ce910867f18c630b4a0c80b31b964ebc99b807d198d16b603292c11b0e19fc21f827b006608b43d385e9078a177c2eb81cf0b5a1a849148dcb11a61e2470445ad8e3e01949608d870ce61a8c2d646739b0e1ab4aee8e008b5b361c59482930f465a7a28fc315190911363d383c307721e8c351944b057e1c3a13dc033045a33c2019c27b006633c213dc6b9039e19cc0f3822904f6113403887a70f4a361c32a851f1b3e00ec62885ad0f16375a2d6cd3b1ba616569728553907a0d8c6a0451f8bbe0ee43d183bf0bca147c246855306ba16543608a2f13fe1d8c2d18a288b2b354c6bc83c307721b0449082c11c1a0a6c4ea45538a3e12342eb85e50f161e1c360857d144e15a470c451f8a3e36dc3c58dba8a3f34dc972883d11164bb213dc03300e2073c5f582290ce61ae46c38bdf03ce1e9c3d2865517ae2f543d387a30d361a342d641e78f4e1e94220965c8067113401980710d5e090413d81e717aa2f7c32e851f17c6154c000806b1786120c5fd83390b2a510c2428deb28962fca2cac07117f6197434587a5119623248c288e50b2a16243b4872b09424d045fb8453178e19f44ef4595810a01c45ff91948aa701c428f8be30d161e943d1944111921c34927933b17f60cb4759451f80e2202c32e848b00e623c45fd84370d1607240a787a31196232446791850e1a48840fd933b08e60a4c196832f0b124b145f985230a3e1bf45e192e900fa49cc9d78553177e029c02087e508a611442fb8c1710d21f8c65b88a883cf09ec0f38bcb19cd079e13d80710d5e09042268033039e079c69b80650b2a4b9438688c9095a1a2c9638bc91b5516566cf87a50f4636dc45d85a10d4e4a9c32b8783090a4e3a0f3c44d0066197425281e7120a16548c288cb0d6a510c6bd84831aa5165622681e7094a197435d8363119e510c2ca46bb807611340f386bb0b292416252865d0d0e1ad446588c9230a1c3497285959976353a0f3c4a50cba00ec3d387a50cfa241434386b51196232446791850e1a0d8c971845125ca158c26f875b03ce078418f86ed18f2351c0c585950122304403090591895241633e84a50cba1e9c2f487a5078a177c2eb81cf1366110432a92290d061ad446588cf230a0d8c971890513bf158c18f875a9367129432e803b1a76510c46783630d7524166a98c9b00ca062c5b548bb8f4e17a41e285df0bae36dc6cf8441245109ee22680710d5e090445d89df136609ec48286590cb62f247014905806a064448249b3980a15ec660427b889a01c4357824113be09ec0c88c3a84f7361c32c865b1862380c13d8509136530ee22680710d5e090445d89df180a30ec24c944328be233a61dcd87187600d4608827b190a4bc46a788d3119248849768d530d42352c2918519189634fc28195e898770644647890504fa196c9788d4e980b301463c80371792)))) (q (q (ReplayFast.packedGroup 6 0x26f664e801d0c5e10fc2228a2b0b0a26f44cf955d2e7131462f990e4988700744ac4bdd881652e24dec62f08825cec4de8c9d13fd26f634d862f17ba26f46284bdd803a18bc64e8a2a937b18bc4de8bdd06d232744f54bdd8be60f445ee962e941b224c87249bd8be61a6c1e88411003a0e5450694370e8226f4b17887121f254243ae8c2d8fb21e6a4dec5f307a2161450687af0da250dc3a0839507de18bc221843f193a267caba81e1137a310436f88b7144618642959700941b1104b9d869b0c5e23d448087ef185a28346218c51993a28ba621c3ef1881283687c910508825cec34d8a0d187754243ae85a9029e4382616d62f08320fd45064c1b8e0e5792604c5e10c452f2616b9178978f43a43734a338b0a267a4e0c6d90db627024ddc6110b49268e2c2899a8c670e34926462f93461254319843f0c5e3f024d1c43f0c6611047de4633891218ca40fc26702ad1a6e30a8a3289d70fe440f41118ad63c2a00ec5850c9a18fc275801d0c0a181c37289a30db214c47ed401d89d616143138111003a26ec60d869b0c9a191c3828bc71791301628c8ff497931934323870508823f4428e8a371da92f1e28d8519146e3b6234dc64d0c8e110421f8fcb0c42130c38286111fba1e2c7f0858d0d3528de01292de937704443268647133e181c60d8a2f146e26ec38286f51fb928de60d8a2f0c9a191c22087050dea3f424ddc111183628bc28d851922011a4e87489ba89d713ac0888585003a267c3038c1b145e1934323869317921c14abf469389d604442c2801d133e181c60d8a2f0c9a191c5e344eb8b0a044400e864d0c8e150427589a30c0e306c3498a37178f1c1437a8cf889d71614088801d0a82193431f86e50db213aa349c64d0c8e306c3828441004a00ac5e48fd71fee148c0798edc89d73fcc67a8bc8803b193431f801d087e00ac0d28ce5133e57242a080d913461b9460484eb19e50446220843f0d2630140888bc6980b1104675848b0c5e33c25e3cbc71792110431789ce9793110c222861b0c3a17b25e3c693088212247eb4693978e110421f8bc88b0b1614220843f0c5e1a4c7de84951f811a4e2c284890b0a18ce220862f09423f32317c4410c5e1a4c7eb8791000a1e5c7e98fd51f5a1cac2518e41045e3de418286328d271224317c441087e3f247de8791000a1e5c7e28fc71f561cac34984971c7e088c7c58073067218bc99d4bc9891e3ef2317c83b115618ba5e1cc3b2b1528fe17383e529fd28eeb9a8c5e9303072c0e6880692930b448eb44ed8c0213b48e5458593022f244a48c2d0b0a2562519c441088a56822c2cc510c02186451d8a33130210fc45c881511ee3014ac58bed223a472c08780bd0e821b442c289489477260451d88b9102a23dc5f684eb239528ee62886010c3128ce62886010c32260421f88b9180a310c519498198a22f1c300843f1302310c45c861912b126064c08c9518a22f1c6488a3e930332546288bc7178618042228981223a23fc3f688932b16043c8cc8619147d260621f8fc918a22f1c64a8741196a28fc647860121ca22e440a958b088210fc2228981031e16dc51d8fab0f1a168a4c0cc950e8232d45e18c9d130132d63049620993b110421f86c10146132264acc51178e18044ac86191172205447b958b0ada4472647cc510c02323c30c88b9102a23dcac5911d0ada110c21f8c510c0217446478619117223dc8e586d1102a2fb405e8513188632466318a32991f31445e3895898c70f744164bc798c62f1c21f861b0c3a339c672893a9917043cac54c63887e3efa628cc51178531561fa841898a314ac21f84410d82130a273c4e71f85312e30090e49887205447b8dc12b1530ee8ad91ca980b205447b958b0ade44725e1cbc3145614dc6024bc3978618145118c2d144e193431f843f0dca1b645e48fc2978730ec5e1890698775444a808a2e985b10fc2228603185a15fc618c741021e4bea616c43f088a5d9a60dc7a30c2624ea602c5f317865cb25ffc6d117d702f45ebd3c323952f262b4856b25f52f1e21f8fc8978723dc40a843f223a562c3a0810f0ada160c51340078cca001a319c669008e49143194bbf80c212ac047418580c60612597c70d24424de499d463180ce00e43184185807206140484b0787b61b6c2f987ae949313945ec447d8cc611f2514ca291e5a16447ea4a298b1e163479b49df93be3c0c2b48f0c93bf15b42b58fc493ab146c76d485b8cca216a4e7c9cf1fb212547e549cf894e123c7e649b3808e114a4a1c6a90f3924de1ee913d239524862599362920b0df48ef48f18c421f6246acd630b1a35e245dc7111b9522a603293ec90d34e14915427b8f4e1a6413d483d8f4e0f0c1dc87a30e0a03e435282be8fcb368c3918da688fb010423e472799221c7c63e46ed865a16244e746bb80ce00dc0c580908d431e9c3d182b52b211a6e37a8a488cfb1c9caf888d48cf31b644a145ad99f2148c621451f892a2f8a038c1c926b500ce019821700e216b46e182111ac6147c69545ad8066084410b81cf0d5616b433c8cf10d361e9c3d1867c8d3735bc3d387a30e221c146b9468d8e3e377233ec71f0e321c1470045ad8f4e1e94220971684f71e8c382407180e209ec019821717d608445eb87a70f461c649a48bf284f709ec019821719e1147e3d387a32691) (q (ReplayFast.packedGroup 6 0x1ae4990450d8066349c1818c9a832b33b43b5811480db23c4036850d059600cc5db8195011608f228fc0652ef506562868195131e31aa269c07b073a53820cac50d032a134c28f8b9d0d86125437e44d38a1a01b45db8d031af6177c2f287930f1a2f9c2d18bbd11921c3491084d31aa6374c99a8cc525b64cdc6338293065a516c66744d389a600cc5de88cb119246ec38686fb1a2e34eca139335256e307c62c8cb9009201d40cb80a48df74884019858d25aa491c02f839d1a0e5384a138c1089a70b2c606406d832a14ac68180330f1a087c8d48bdf17a22fec5f181c70cbe1a1c21c851f0f264a245fb88cb11921cac2c6922111ca4ba43b4876508e60fec03686fb09a6525a5efd1a9095a340c3c6803319ae33fc675865f25da4b0cac74bcd8d0e4d02286ccdf1a0606545d9850d085230a45e684ad04621e9c24a84a117c62f7c4c78bf30e222fbc33b95da979b1a2c35a88cb119246ec3868c3b04622f3261dc039165222cc14991ce9853086466d4bb38066335a286c79317cd06566818bb70a1a2ecc0ca48f1976e33c20cac8f11ad6359c25388f11ad600cc685865f1a5e1a2c3c9878d0d6a35d46bc88cb119246ec38688c7256e31f46568101032a303403b838702e13036019823c97cf00cc32f865b1a492ef6a2186b50d0e354a5d9c50d17661a8466f4bb38a1a2edc5d98e1f1ad52ece68188f18bbe175c3d1842911e120f630093d48d1b175c2f2936a8a1b2edc286883d0d1a376c3908dee8d1b20f4391868c90fb00cc43e8bb31a3921f61338265185120f616587e50f4e19dc37347e580660f0c1d8828725ea3392286cbb719e21f941658d030e4632f46d180331ef61e9c2868be7094a20f412b86eb2c0a137c6f28ccd230a232c68d878d1bcd20f625280331ef6011c3d3887d1166137c41886e5110619d465d8de48a1b14343d383b924e220f4320958322d21b94a25825709be30fc43e450d80660f0c2f483b10bae143241ecbbd107a007402483bf0bca02cc9d180a4977b01d441e450d8a1a47d23f2cbb70fca2edc6818bbd0e3e1c846ed4bbd9bba37bc24e8793003a37bc01987a70f4a1a047018bbd0d061a2c32a81d11a8d2ef60198d1d008e21a25dbc7971a052ece1348c0c96ff1be437a8b7e96f71be45bd4b0f808e46148dd89b30e92077a585cbbd2361290e18289e6944f012c4d7c077133f064c052498b86de2452499c01d051a0a24059919c875f0074204824b05ce44b498a81a9075e014c01896ed2c891dfe1dd83ad064105fe7958e3d02fe3c022c2cb0b0b09193600c92ac8c5f00743bf8dde8b0b2ecc5db85b3161d15be7e1856f1fdd044609894fe803b044400e4441aa7643ec8fd443f86f64f72017c38922b1007662185850c5e0074220899f005e10fc4d744419266334400e802f1316193421fc5f30d82110421f84c30a565d32499c741126528365138870926700742f99437141a23fa00ec01d1265262e4c585bd148525661e58958944f441487c8c3a92b30dbc20c49278c261f1a491c5f11905191e2f98c8289e714dc221c6f52e3d00ae1e78c54804b038c491401d888600744ac8647004a00ac29b80f309e6249c51383fd0299357e2fa8c829aaf3b5c7ee85231f9518fe201863e99930ddc8ed459f87fe167a51bc40505ae458a4bccf931fea0a9c76d493b87c2453a491d6e72a611ba61ec959e8c9b18bc4bc463f86ee4fda2d6c2d91991143e1c795448a1710046104443803a2564221852b089e248a221c6e90b5a110c49d850e88871ba4326863f088610fc2e886e70a1527061f193a88dd3193431f86e9146e27047ed4d5184d6099482b4d4b880a45f251bc01d0a6e25622d6c4410c8e28dc2d68cea99cb0f0c6724bc7978e1b92513c0ef124d25e651385bd12f1350e8b69732945f0f7c5174d3fada654da695c4e509c63a92694c3f32e9d33e637295ac99eb3efc7508fda99cb00cc14441ad821e02f40d649a3873e1eba382c3d904d206c2323c64d0c8e268c3824cd39f96163c797450f8c9a18fc21f96190dce143a668c60b2c4133261f1842a93470074017895892a30da41e5891bad3a369248ad733220e569a349c1531e7119e61c39560805f14dc33c8617005e151c48a87d3089e1a4c4d149158a6e19e408889151266101c16385b712a100be29b8679022200bc01289151266101c3e982c702e625440a98f2e8cf30f442c2844f2326246c49190e90cf1331e2f983d108a933061e8882c996b101c65a4cb78a7a5d7265ac7d32a2d24ee0d2860d1275327629884d128ed32560b885a899231d5c6c24c8f8e923c32278c53109e1308e2248fbe980f054477b4a33848e0b3c6a84a2f86ee4e9a4dec3df137913be6c686d911fa22442774a2b85ce102c6114a1d891a391250cc3d129e5284e1eb9139197d27fe6038cf693d744ec0d749bd85ce0ddc192499b87a2518a328c40306b511161c99252822326f400e8651143a17cc088843f088a16144cd955d143232fc47f889321ca2872328cc9d0ca11a6e2f988b721c919461cd811105ea0074317863f0882194451589eb1926289c3ad87491f6e5ce434d973b145e27fc2008c4111ea32fa4f5c62f146504463178c9d146618bc4de8c9d142627ac6498131276e04445134a239f9215ac78841118c5e288c326863f087e1b9436c81111f85) (ReplayFast.packedGroup 6 0x2eec3ce867b247a19546908203179d083e07d82070bca17a401985df0bae4d7418b806d04f61c9c37e86af07620efc107875d0b462e44b9f879c841f007407d82070bca17a401985df0bae4d7418b827b0d1210e403687270dfa07440f987a70f4a0ec43d183bf1a4e1aa432a88bd0cae19dc19192891a3a27945c98b91119216943be814f041e2e04ad683fb16722ec436a82e511810c5e01985890b1a163c69383171949081e00e806d04f603ec39386fd03a200cc3d387a50762177c3d183bf0bca197c1dc867b26ca195419086830d521ad42d188cb237614345c98b9103be081c0218b810ec6326a286c01d04f6197c03680fb0dfa1e943d381d10e4e0ee433d86550d061ad446688a71192488446591bb00660efc1d8936506421d6c2b185e50bbe1aa42d187410f46143435092d50b1a00045dd85c31166080c2f9973d16f20bee17d88f48d43360c1818c868a1b14346cb43b9803a09ec03680fb0e4e074435787a70f4a0ee433b89430ca90ee6036827b0cbe03ec37e86af0772362c6e38e030d124a2418288cb119246ec910879d03be4cdc0008cc308e6162418b43b980da09ec32f80fb0e4e1bf435083b90eca1a2494480591192233c9108363266e338c1828d3d19962fdc041899e8d4300cc1df83b100da0c8c13d865f01f61bf436d81db167246ec67288cb0d424a2445d47278dfa03ec13d806d1a061dac5d98ce719c6197c0ad872710fa2f2c6e78847008e197c3d29185237626cc666815703be158c17a875b0cea1b746e3487d8cbe1e945f18bf71a5a4a2417a88cb230a46ec4d98ccd02ae158c3ad86750dbe2fba393c72719d5211e465958f0f0a374a393d3cf02b6197c3d286891a5a4a2417a88cb1192461491089b3266e158c4238c990eb6086c33a8726908f3284415c1010326012c4eb476ba35203ea37ec0fb04f61bf413d80fb095a125425391a917c636fc3618dc711761a8438f8d628dfb46a45ce40fb84f61abc036803301f608fa346c3692c5d1656a3c85a481f709ec0368d030f4616545d9865f01f6289c3c286fd1aa634cc63c8687240e063c9a0882f23764f2469b88a711961044027867b0d6a1f6423584950c2e158c69d868d0b891bf667180fb144e2ecc638868b0cbe481c0c78303268220bc8dd886311960dc4a218339094e12543c28dd31bce36dc361898f174d03ee66d8bb319c6328432f85df0bca0cdc03793031a4603ec41b84952376481c3c285a719ce4d949b18c868d1b162472b459584f601b401985e90bbe175c2f28be70b2a343c683868d0eca289c652833700de348c07d8d13094e12547bd935d131e1b0c69087111a391a360198d0f1a0e1a3465281890df70cdc959468d806634941df83b106461abc2f485df0bae1794513858118ea15b45c784950f3a4a9c9ae459580da09ec3578595144e1d94346879d254e1bec6a7856d18f11a362eb85e5077e289c2c0876500660ec419186af171e5c6434646fb84f61a2c036859517ce00cc1df83b106461e8c34694431726232c46491bb0e1a077c0ed803f07b61b6c00081fb03fa545437b94d7108d1a3601983bf07620c8c1e185d70bca2e742538495009e36fc6e792190d86064c6e385810d1a321c281856d183e0a3c940459580da09ec2ca807b0d5e4d3c3ce459580da09ec61b8ceb19c6336c4758ca08773373c1828d8284f733c413d823519e2340c13d806d0b2a08741dc879117ed0ee65ea803317a22f6c3d387a507620ee41df8741060a0c8c37d878b17f51bee00e875d06720d744f086fa8b2b33c413d8d0300da0874019859510561dac37e8d24905700cc6838d0f07860ee41df84a90946125c7bd8d131a2e4fac4c786710f16079c62382c91a420d7469382a70672272a37ec0331a0e019468785e90bbe175c2f294491a2619c437e935d26021e2c69346fd8066341c68783b9077e1e2c0f3835d1a4e0ce44fd459599e209ec681806d043a00e437e876b0f16165443e8d971056354a43ec03910fa1e2c2ca8033077e0ec41918ce30322235418288ee8b2b364c6a785951c2923566a7830502b6279c69b867103cd21f6671803910fa373c69d882ba7f620ac6a0487d8072019c69e87f50fe646ec91093fb25aa1e2c70a476b99e21e4468146fd8dfa33c435f87a50d3a1e9c58546fd892e33aa13dccf104f61e9403687a7003a5bd437d427b99e201b4681803307620efc13d8791064509ee681806d19e209ec03b87910bae179437e8671009e11ac4cf85808dfb01dc3c8887d0bca175c2be8ce719f615a45c78489236e33aa13dcd030f2201b443e83b9076210ac2ef85d70f4617943c585a70fb2188437e857d0ed609ec5c38b8d0b622e2a13dd36111aa09ea3b5c5e50bbe169c1df83b906be356c656876b1af109ee01983c3076209ec16987e505122cfa46ac5e50f22175c2be803307860ec446a827b0fca0a241698b390b622cf23f2c7a7178909ee01987a707860ec413d87e50cda141470747e5878617a41dc85d70a260b441628a8e8dfb50443f286c30dfa29f2478c36d2d0d21f63c8876500961e2c4d78791044600cc478887d19ad23c62f285df0b4e0efc1dc835f196234cc6cb83430b222ae243ec30519f51dae19d859117051d9601987651a1e34941838c748ecb48b4182830b19011bf6019887d1a1630541358d6e8df7))) (q (ReplayFast.packedGroup 6 0x2fdc3098d5912b9320600d802d0c06181c0a54c6f8a6a5562511c3d118de569c1f983d1083624a41b4892b06ce0754511895d253e31fe16889249447190400d802d0fa2184ca888b8d161651f49358a030296288a637c871220a43e46378c7786ce0fcc0e881d512520da449581c1029e0d6c1b0840b0eba1ed44ae4c6f90e623dc40a8871220a0f440e7839d1eee24a47dd8cbf22521f444a2891712ba04cc6d69616989b180ca88465183a2008c01681d50806313432841bf837e25ba1d2c3a52c6131b6766819e98b323dc40a83d72c7a44a48044bdb83a2006c01181cf262659aa328c1d103aa194258fc3cb1315286620695fe9357029411e49a7870e2656360879c8f7b0fcc3de47bf881a1c223deccbf224a25623b2c6030c3d17964b6967312c1046e08c811b1325175e2a0861e876f05ac2c342a1904a2434a69429584ca31aa0dfcc87037e25b44ca802d004605c40a88f2a837f06fc4ca8fba837f06fc4ca802d0036321c0a183b703a6075415083c7052a045c78043bf87aa59ba14ac29513560b841df916713490efe0aa89a707da0b8432486410036155c1df910b0b06230c2e884690bae12c418b96fc8baf168c2d2875d029e539a1dfc5570c92008c01687850f225bf41df83170afe17443de43bf804600b464a42a18c82194c2f287a30bbe32043b2806d022e0efc3c289ab2b6a05540c689a717b612cc2d141bf932a00b400d8c8702860edc0e78961054225c41f781bf229232046878765061618046cd8a190f220b2cb3541bf854226540df8295130e25c41f7896107aa0744ad38c1110e243e4a65429583a2008c01687bf02e23cac7c483431f7106fe150897107de25841ea82e1132a00b400d8c870286074401185d7130e10340b8896b163e25fc603898302be36940df8821100e0a547a24c078c2a5a4a58fc1d1023e5b6c7898ef913060d0c3ba8f188baf0a844b88961132a07441f783d52cda3044b31901c854325844ca802d0036321c0a180230bae1014203817112d6261c58f83d505c207440e78f1b203a40247ab830b06860a8488e4b1f880e261c202896b0c9e19243e186f71f69175e016801b190e050c1db86410ca645242f285d70bbe1d941df806d23324cbc4bd86d91b152656016802302e22652519ca3306d60da44b84a3392da0db44f14995805a006c6438143132a28cc603896c94670dac4894995990e07440e78995066e0cec0c0896d060e0c0c80090030f0a40124cacc8703a2073c5198f3b06062652519cc87039e2c7c1b58369060e0c0c4b089711e7e3d043c387852cd610c416d896b146631aa58fcc87132b063c4b643b78036008c01681a5190e050c1db8171132a316458f896c98b300b401183b702e207440e78c591a6234346578c7f06860c2c6ca8d910f0a366262cc1d1039e31641818ca3066e341262ccc77066e31b24cac02d076e006c0d28c87028625bc4ca89e1022e31ba1dbc3b718b1321e00d802d03aa073c19183210eae051263ec5410c4d31660e88023005a075462c4c7983a207543be835c98eb0fcc9a28d2898e30c0c903818f23a931ae4da8967022e2632633c2cb2bfd31661ad8c4dad6a0d72623c5191da9310e05194a6987f30ec7bf82651f4130ee13582691ee930de32786410dcd30ce1d4835a86930b841a44c298a62530a60fc69d2665305636d86d91509036600f801501b130466dc81c0981b32448de942c9803180c22b918b0bc615fa5fdc2e706f60c925fbd4830eb52fce2fc880897cf040420f4be3859a48925efc7d117192f562a7950297a30bec65f45ad873216b25e7c8752d452f2e1e894ef08352f161ca819c977b184c3ea84070f9527ae1e789eb00552eee40a88f72ca92ede08788152b152ece2c08e130af92ec688290e0974f0fd45cec3cb0c0259ba5c8c60729012e3e40a88f72b1644cc3d64b8d8c0e54d2141c03900ca446499d427984f20a0c1e348e5a7f61cac41488e50ed12e2e30980f8970f0cec19b901697073d3c19c8f42813f027c04c8030970301fca2b4b798076127c0328dec967f09a40624b3d8166014400e4b398c860df417386450c720832585c777189927ee04091b293cb4cd491c8340936748242bb875a8027562c0098bec877f0efc1d8803306421d6a4d7c61126a1267e8b0947c816f1b2405b84dc8927124c049401d803a44324c7c01d25ed250e00e970291df00748df48d5803a4f1245ec01d243d1d3600e874c91770074afb487d803a377a423c01d2c751bbe00e86ee86eb00741ba4253803a094a3b9c01d285d1dc600e8c008ed700743b94727803a567237ec01d1865083600e820c8dab00743b84137803a04da354c01d23351a8600e92508cab007432a4031803a00c22f4c49f2b75170e34580650cbe00e42e1933b0bd202441b593bf288517a632f92ce8b871a2c32f92328a1b09fc82c4473a362190c26e43b980ca514c28f43598c2a1dd43e3431780f64ca213dc37d23b5083e1078e41091238fa107c4a3092e3ef207dc04f08cd01b607d91a900d9081e01c8063012101b600e87270dfa03ec0e8827b0d5e01b401987a70bd21e942ef85d70bca081c9ae8689062e083c1dc86a90caa22f432b8765251223249109337069e11cc6528bd100be0d6475643b9803a17942f480330bbe175c9ae831703a21e9c3d287a30b46) (q (ReplayFast.packedGroup 6 0x17941ca894c9317073c20885e5072a0f3c0e8957d2e4a1d044da496d86c20d740a783a903820c84410810f2c51253632486530f063ee420885e50046073c4a68a450b1a46547d647c78822179432481d1004600b432981d50f8e1e0c1be8c8707520d6e0b9835a929b0fd41e7860112d91f1e20885e5072600b401184110bca1f1c0bb8917079e073c64383e5129a2814522860107de25b64da94bf13d525364a68a092476261a4a6c3f5079e106443890f919aa26dc489c6db126d1f1e0e8837d0f8e0d82463c871220a43e44d5481b86da462214ac3930bc9056e2f287d882370aa432081d1003607540e7811b02fa0e74b3596f50d8225bc14a82f5285a11ac40d9725064e064c1ad892b129a1e2cbbb8005200e41940ad904a903707440e787910f0e4064803904720ce412c19c866b008e4fd214ac2a902360e74b35896f0d82073c3128295021e206c3c589da903725b43cd46258f223ea214ac2a902360e74b35896f0d82073c14a878b2eee00148038a4320c90a56154811b073a25bcb7a81d11dfe064c1b0894d1255046e0e8801b004600b40e780290c4a2f6c06b839302860a54396878d0f2e046c11e80a5090a206c7868f091dfa3c3c749866917f2502a40dc9131252045c48b4295805a006c0a181cf1f0a3ea478882951d51046e08d8fa48e5b1e443c9966a82371894154802d0036050c77f811b0ac631ac66e81cf1eea337c4c586690616231c4c9882f11c61d2c61b872d07d63e8461f914904be2fb41f6881a93b73dd47d28fa71dfe19a4395856d061650ec46349cd987e275c75246258c4a0e4c5ed462583a2006c011802d039e18945ed89cd1f523e1c7d28f750f1a1e5c3348fa7047a3e7c05284851a36232c4648b0f0e1a3e6495b8da91e5220d47cd49d798763a6c1338e9c93930b848b3465183a2075420596608c4b0aa4312966b0f221e1c7d48fbb0716288c4b546258c82194c3ad85630036073c01487930f121e54328862501b62722312c485003600b40e78457139a1894833904b200e417c33589d718912736154896e93934c2c2bd8f851d523fb47d48fc904ca34d24e2c5f3286d26d6ade841893630f3cad895a29357584cb049536934b043cac2498dab4e21c44399105102a568c8fe8a0293170f2c1e689b48c4b3c5482f9067179a412a08dc11b0c4a25fa08dc11b134a27ba4b7c92f05a6247a4b6c2a9039e5ddc00289e7141e3c9c893900692d728cc4f089f906de25ba387c3db10590e2e1c589b105a627321c5c2cf05a226e2154c1d5039e1c3c1d482a9071e0c8c8a5838a929b25344b58b831e9525ae1a18b87202925368228b871e9d14fe1ed86db0a7e464a3e1c6ff01de54a2154c70f080a100c20383ed05521f0c4fa89c7141227741eb824705c2201c41094b723fa261a3e1c2a90e1e1f0ca5b8403080a272c011802d02e2591c4b547c3aa760aa43878403121a20943e1896d13c11f0e38784031256243441289070e1e0fb417096a512990aa648f864f0c821b9c324870f0f860aa42028407131627d44e486db2aed262e38784050806101c1f6898b07b628244ee82e1160e091c913498b8c9e190437386490e1e1f0c202840313161b6cabb89ca9317546c58342a9837e1c3c2028403080e27145258a0713b60aa44f9496da96e47f44b6494da3fa52dc4b3470f87321c3c1d8842a87170e2cb35470f87321c3c21583c907be0f8c4a689b52cd610cc4c681d103aa073c3eb87d30f1627144e3835d136e0fec3008c91120e22e44b0c7b90e2618624a6c6db0e1f037c8a483e307be0e6400d80292cd6035c32795a5039e3a947d984331efe30fc3c889b5060a3fba383c1d303aa0f84b8d970f078d19460e8801b0046073c3ca839d135518a61b482e129d118964b6811f12c1083e1c18170837f179438381bf070619420dfc01b0bca06fc1f1802d0e0e050c0118171041e10949498912841f18a42f241bf8bca1f5c383801b004600b4a51820f028605c41cc9293037d083e2f287d70c4e528c38787070c92006c0e98023005a194c0ea8029034a181c8bf8625171a52048f385030bbe1e0c0bb8c7d078e4654b3d80a5080a262c1078f3526f625d2387c5e50fae1c1c0e98023005a07541f094a3129a069430394810c4a05dc2ef8613078e008c32491950c9e522438786530f0643a40e88bf729661084242898b1f223cd47e888eb1f69262e5148b7e929b17943eb83e103a6073c313894d05b65c6c2828286929b193c32081d3039e588c372828e8bcb24bc38385e51252244c3de89448bcb24a42f2860707a21c1ca88891312ba0dbcad3898b10e2253430896d48bcb1c1c320801b005a194c0a18ca10eb6323c2f249a5822e2692647c929122e251408b8c8e99431c1c30195111252244c48b8ba712b9326e1b791468f8f008c016817289df112427746258c0e52040d28707003600b4329947d0c4a05244798561083e0ec41f491ed0bd9179638385e512fd1efe32786490f961efc3e34c998c0a530264ac58d1fad324640a88f72c7a44a47bb4c8186d20e925fbc64f0c8243a41f486e52e35288e0e881d525551c1e32786490c82288c5fb839d03463204a88895d125e1f5c945948f05b2247c37389250e0e1b6c37b90d897ef288c3208653125e1f5c1cd928b24da523c16c82350a56247c49287a10db6) (ReplayFast.packedGroup 6 0x2c207acfeb11121c640ed8fe101ea509c41488310e3e1c3491088831fe24cd492386c31f8e2f644e884e909c230a42a79444911312547f540f59fd61254058cea70cbe1a5c03988891c9600e45bf870d28062ca476d8293016603d403e8f37165e02c40484b7f80721fcc04748898cbe4e2c399c70d27ca4cd476d41db83b6099e3918fea83b7146c76d87331d4e01249f2882910fe504c7e384bf25ea3fc411b866510b6099c7dc804303b63c3c18293651ff11cce28c8ff50e463fac34c87211fe23ff436387910e663fe4414940a8ddb1bb49e78f0e8ddb1a5c039882b106e222499d86ed248d2d7e11b8f3703e63ee41b083371565281628f923914092c3e3888ff496171c747f84a4ba66e3cda522c65d0462089c10d8fb91f063e4cb7893cf28823cdc787882b1195290e0c681871e1e2cf479b4a3d8d7e58d251cc5fd09a2173a002c79b000a1e8251bc5412b7105de25194488033006400a817694670fcc51190e0945717f436c8c9d0f5d2896bb6963294470f44410910511ee21c445b96ab08361c8430c4a0f879e21c44399105102a43840c181ae94133544757434787960d1a45dc37d1175278616689e084f300cc13c45ad880a16b2269c4b709a50456032811482ab0dac0aa46518eee1942503c6032a19281603292c0876f0e241db4a0387c2589a4fcc403199127d61be8a2a84a70ed412944fd8fa22c2a05bc4fd016d27ce1d88ce493df1b846e849e7896e4d2a43ac3d310e90976135825c854f0a9c933420d881208321a3c369068d278e1ea91289177102445d49e187e24ffa4eed6f32ddd263e1f3898e877b0ef4a6e477386fa1dca4dbc03f28c12696336949892f70e54b5d43c3871259a2129c3c304a5226e099921090ab101c3e982c68a4f156c2bf43a187e21734293885511360e846d843a592f60e94327864105960f84b8d81d3039e0a1c4d289b69397074c0ea87a3080e0f1a4dbc2cb0e0f074c0e783e1050e02f4b8d86d117ae245a1d2c3a518fe24ba1d2c3a5125e25ec0e88a370e0e1e8cb3d43a592f60b2c1d289b706ce2f6a4dbc9b70596319c1d483ed2e36271e3688936936f193c32081d3039e0b2c48b83e92e360a1c4d2c0d50dc9263698e8872874b0e944bd47bf881a0f1a1d2c1cf0596263448b83cf052a0d9c1d2838512550a563df8917039e0b2c1ad89291326255414a892a93270f3c640498d85962fda463c8c72b4d25ee16582a912f5261eb09829d2a6d260e0e783e70f96245a4bfc64f0c92101c92d497b823626e24bac03f16be486a012c0252a623b6414d8ece92e3265c4f1801b005a5a644b847cd8a76308a385c2d10e1654ea186c36905c20c32383c40505ae1c1a3e3c6130f990efe29b8cc686cb0f3c2ff81ae852b245c2fa8929077e24a414a8917079e07440e7836512ea0fcc4bd83b7130e324443987c692f70fcc2ab83cf003600b41b38389083226d40a1898710e21d0488585d118f525d6603840b029e31e41b385e587e630421b2c1d103aa17943bb840b06ca0e241ae45e5922e24a41e783f32cda17944c3838912ea1064b1e882118ed25d61f985f5079e073c438887310f2441440a88f7112643840e190e3225218640a780e3021e14ac63645e59252245c1f98295028a0f3c20881cf0f8e21cc40a90e3021e17941c487d918b11f1eb3687b90bea0f3c20c841b2c7a22e438d86188bcb17d44398879102a23dc44983c117da260c05e86190b6a14aca3389752c7e25ea14ac917052a24a4016801b029659cc2f285f512fe0efe1f983be8bcb59cc0e8839d0bca58f41b4882114060edc51c85b521c24b6451245e5879e569c1e781cf071732444394295828a245c4f996731479051648b8145052a1efc20885e5190e0ea41f2898d082217943e8838b07e61f1a4c6c4110bca073c16389c712b9262e3a089a4852b104414a4967a25e0b4cb7247cb8c020f3c20d89932b7d1efe0a284110bca0e5448b84110bca18443df83f3082225b41d483e507161f1e0e789b713151efe3e887750f7d17663e882c686b70f944b6432987e65d2a0a2c35b0c26245c208801b005a07540e785e50fa254843e387cb0bb2272c1b3878928fa051419483e507e618041e7898d12cd272e48b835b0fa2184c2ec83f30c02272a4b3d74b12cd272e20885e5190e0f9400d802d039e25bca3e81452dc60c9a2ecc35b0fa2184c48b87c70822179401680232a4205ec3d185d907ca25bc20885e5072a07440d0819d063a1e8411a8f971e523e1c19b892a8bb345242ec8c088f8f10442f283a90f8e0e544b647c7875210442f287d10c26006c01681d5039e321c3e38789065251f40a247c78fa2184c3df47b786f249221adc35b082217943e383670f6e321c1f283a9122e073c4e3c9b7071707440e982cb071659ec16049b78c025c1cae889938e8221cc5db832686b710442f287c706ce1edc64383a903a2008c01681d5130e0db41ad8a088f6f1f1c1b384110bca245c3db83f313171804ba5898b12d91ede48b87c707ea0d9c20885e5004600b43db817b033a0d9c4b683a903a2074c087958b102643e4620965f2a76272a4b6c1d5039e25361918c3106411ede1fa8601079e07440ea958d129a0ea43ae87b6929b07440ea81cf12d91f1e48b894d0f8d262e1f289c6929b0f3c1f9894d1316053c608494d8822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f547f5851907720b8a28cc6991fd5138672581d91fd61a642708f0f006e0764ae08fea89c307647f580f51f061c647fa867f0cb2578c7f842e3895e4a8a07ac2651db6076417185191fe2392c0358f931fd603d47ea849900ce516438c8ea71fea02cc5c040f580d63e4c7f580f50d560af497042e39fd613a4361869884cb09941718e4b096612f427042e384ca12141718f8303b23fac787804300c25074a2c86ed0fea3a9c7f891bb0cee14244598257012a03d2376c1d90a331c7c7f5426585c63e0c0ec8feb0a32392c030871f1fe24bd4753945904ca1c6424c80151fea47447ea4519809e099428c8ea68a4746a47ea42658cbe02a413289750e3e137c95a8ff08a334bd4274c71f1fe10b8e787867f05c600f401b8ea71c960c5c7ea851b1fc212f446d42e385c6392c10a82e31c9619fc0ec8feb1f264cd441b8801062e3f5428d8fe1097a1b0c8de88db1fe2137c75380a9167d0c5e0ec8feb062e0ee635180f485c707647f58f0f031a0b8c1dc86ed1fa90ee633f871f0a46146c7f88ff52bc63f82171c9e51f2646f48d48fd50e3e146c7f885011fc1076678783b91db607647d382e31faa20447258037280a3e4c0358f83238e021479b8d49045a3ee2171c1d91f4e0ee476d8f0f0a323f84a0884bb1d4e00f41348c8d237a392c2748f8284d309a47c994111d4e02a426f85011fe22cfc4028831042e07747c14269a8223a9c25d869700d63e0caeb91bd1fe2137c13482e28a330ee44ea41d983b208d472541d987723b6c787808b006e06341198229043a3ee40d18f83060602347f084a90a363f542588a58811b3e4c76d806128223a9c04687f50fe646ec38681d903be077412b862b1fe207ec6e6897889c33f5428d8fe087733c3c1dc807d00ea020403f8f371c963f544738f928773471c1dc8fd4892708a47d343b987723e0c1178e4b042e3e4c787818d006e019402e946b092e3cdc2c480910fe61c34662945d25b50ee678783b91f2608747d384931fc250449f58ea71faa1384274c265008606340338d4d011a3fe43fa91bb19de1e547dc44939e1e0ee47c9849309c2022c254818d14b208840d144939e1e08747d384bf0962392c7ea818d092614643fa8ff523760af411090df1f7229441678cee89c3088c72543b980d63e9c11a8e4b09c23f54258912127d63f841198fb909520ee2270c06b1f4e08d4725804301623f84a088ea7031a125c032809104b21fcc7f893af002e1fa225cc06b1f4e08d4725803900fa020479b805d1fa912ae07e93ba816301ac7d380731fd608d472584a900e63fac0358fa7046a392c1198fb9032200e403280910fea1fcc8dd870d27f63fe42558f0f26ca12c47ea93af198a02cc05844ab80e63fac0358fa704663ee411a8e4b007201940c880910fee218c3fa91bb060633bc0ef82570c56436c1498ca8877301ac7d382351c9600e4032819101221fcc9108589248e471c7ea40b1852614647538ff504b24d9c7f8407381c601ac0398e4b09561c5c1dc40738d16197c0358fa700ea02c47ea849100e6028c1188fb911d6470c79b8f0f020220d2039c04f00d63e9c05282311f721a2c47591c300e502c6027806b1f4e01d4345865f096602941188fb9094e470cb7880739e1e064c79b406b80e63f540588e4b00d63f1c4088feb0d3202c472580731faa01ac7e3881109c101ae03584e91fc101ae0358edb0162392c0398fd50e363fd4a2584b904cd13a60358edb0162392c0398fd527d613864f38feb01eb1c647fa406b8162392c02380731faa01ec0358fe10e464c447f5406b8162392c07a8ea700d60a64071844700e63f5403d82cb03e612dc4f394e11fea0b0c9608a95106e46ec42d81571fe2095c2828a9701ba112454c8d1526c503d6035866b0162392c0398fd504ca51a4054882912ea1c3427292c11fc2279c7fa40b181623f1c25184e11fd602c47e3866b007201940398fd5136e3a9c07a8edb27d63f845028b79246e3fd426f84e304ae4c647f844e181623f1c0398fd50e3e13a438c8ff105262c647fa40b180ca01cc7ea80b11fd6138496093351fea3b6ca2586ed895e1a663918fe089c300e441b870d23762dfca13885b090a076e75392f51fe102c601c806500e63f5425880b103b63b6c14c941d0fea1fcc8dd870d10b607ec7f8862b25ea4f8c75341db80e63f54a258a051fe902c604582cb03ae07cc2548fe1016208e207ac2990cd603d442d81571fe2095c0ed84e909c23faa274c065094a2ca43868b7e89c34c647fa84a31409076e26f850516f23f8207ac83106c6128ca0e40b180e63f5425a869d0ce246e400a87970a9211eca8f846a80e703d403984971c9501ce07a807309123f1a039c0f500e6123c7f040738162323426f869700e60b2c0eb86c328223fc475389d703ba00fc171882928a23b6a07ac0b10596075c07a8e4b03b63f8426084e11f8e1b0ca088ff10516275c54144e1816203d472581db1fc213045af86ed046e3ee207ac0b10d2e01cc01c84e11fc203d475389b71152199450282931fe24d9c7fa44e1807202c434b80730a323fd428f86990fea1fcc8dd870d10b607ec7f8829325c103d601c80b128223f1c33580f5105221fc42d921b199a3fc412b95cc81eb1a5c039870d03f6338414980f71db502c60398feb0cbe222407a8e4b136e) (ReplayFast.packedGroup 6 0x582a01cc0071f8e088c725803b04423ee410b8f83011e1fd48dd93fb0071023e0398f0f000e3f1c1118e4b007608847dc821d1f4e085c7c181d1283a061476d8f3727d62cf47f08a491d4d01ce0038fc70446392c01d82211f72085c7c1818b169a20c41b183411db601cc7ea93eb1fc2127c1314073891a1aea031cfb90f2e3ff201ccff90f223ff2003c0391c96001c7f5806304463e4a031c0071fd600e4725805d846a08bc7d3806b1f05001e0318f830072392c00384bd1fc201747ea851b1db601cc7c9821b03b502369448fd480c7001c01c8e4b01ea018c7fc857b13a64bc418f90e90146051a031c007090a01747ea868900c63cdc99b888b119e234a031c0391c96018c10a8f9280c700e4725800701ea04040c980631ff2196c03b848500ba20d47ea40638af620ca02ec0391c96204425980071fd500e60318feb00ba3cdc01c8fd5010a471a01cc0f500c63fac01c8f83045a3ee402e8f37042e3e4c0808191039e125c0468edb00fa2cf47538035012651ac3f985890e1a4b6c196817a811b00e47c180631fd6085c7c98497045a3ee40c8849306e6500a02ec0631fd600e47c1822d1f7201747ea80bf042e3e4a02ec0f500c63fac01c8f83045a022c0a781a11f72064433880590962471ca02940926ca11ac0108f931ff2158c20982f5190a43a40a1403980c63fac02e8fd5096250147c994011e6e061c01c84b9236d00e607a80631fd601747ea94051f2601ac7d384b126ca3fe401c808f1fc2023411983051f71023e07a80631fd601747ea94051f2601ac7d3806509624d947fc8039095202443fa91bb27f608cc7dc405d80c63fac24b8067016200e402e8f93011e3cdc0c380910fea1fcc8dd9221266e1a3c7fa81fd1db6146c7f08269043a3e9a0fec21d057a3e9c9b3885b1fe1023e02e8f9303a203d40318feb0162137c01c8059020208840418fb9006234f404780a70fea3fe4400936509763f844ea81d1043a2cf47d394071d4d017607a80631fd6125c02c805d1fc250443f48ea71fe21994135863080bb00e402e40b1807203d40318feb0ce20164a0484691faa12ec7f081fd1f26017602e8f370a363b6c03e80b083fb03d40318feb00b250247ea89d31ff2023c1108fb8811f19a401c8d3d060a50aa031c0f5000e12141128f9300c63f5434481fd13a63fe40478f831782234c0c8818711923ee479b922101060d3464b91cc83fb09647f082251f2607f40ed4259800e121407a85030a023a9c7f8808f1f0609640be818705763cda047c225011e3e4a112c00705c6115c13e87f30e1a2ca4149827901ea016417e8f83062a08946428fa721d24cd40a596d9264a3b6a17ec27d0fe61c3459482930fea46ec13c806b007222cc7d382571ffa10a416e42e384fa0d8c4678007090a03d44e98ff90cb6510a13ec007090a09f428f8f828577040402c84570a0613fc47980e084fb001c24281151d4e03d413c83150a0e3fc4112871f1f4d09e600384851f72170c7c18279090a515213cc68b000e121407a87f306c61c34467930327023cdc7fc810113a64bc48748c24840f3cdc59e8eda811f07f47d380631faa019c3448007090a03d467e8cff0cfe084c7dc87191fea081c75380350e3e023c7f883630e4e233c9c08ff913a64bc439b873509f609e43e282bb01f1081e7ea86890116001c24286af01ea064426580930a060d8c4e988cf27023fe20fec0631faa1a24003848503fa3ee41098f8304fa3cdc0c39337245e081a13eccb301e907f60c88bc104223e0a031c007095e3f8403181d883b71c8c7d34063800e12bc7f087231f4e573c5854007800e0d9c35780f526ca1e72003c0f526ca3fe432d8fb9000e3e0c0e7941b0ac6089411582131f4e392c7c984ad28861c6446488cd119e3fd438688a706c64cd408a8edb1d4e512c59e8a431452171a003cfb903fa3e4c10f8e4b007208647d3827d01ea32cc79b8063030e516400381da83fb3ee413e80f526ca3fe432d868b00d63e9c1188e4b00720194a2181fd1196232446791bb0e1a0d8c45981df03f6024417e830907ee091c0c393b084fb09f47c9806b1f4e08c42568e4a84fb087c72584990a45076638b8ff481eb03d47d3827d1f7213840ec8feb01ea3e9c13e8fb9062e0b8c72584ad1e1e197c1a788d11f250d3e07a8fa704fa08647dc43178d1608647c9427d862e3f540ec8feb05c6392c25680f51f4e3c3c13e8f830b86470c6388f930d0a0cb47fa82b5231d09f60ec8feb05c6392c18b8fd5095a03d47d38f0f04223e4c345851506c6233c9638ff104fa57747f0871724ee3fd218bcf0f05c6392c0ec8feb095a03d47d3846f0d120c5c7dc81a30d76470c3f98f830e1a48841a78589145208447c9931b25b50c5e0ec8feb1e1e0b8c72580f51f4e0c5c270c2251f050c5e0c68bc085c70b8c7c1831701ea3e9c0ec8feb1e1e086c1188f9327823ee21dcd1a91f250c5e0ec8feb092a129c7ea8fe10d86279c5878ff085c703d4132c2271f4d03d617181d91fd603d425e869881eb0c5c7ea81d91fd60b8c07a8f83039e099476d8f0f283646f430483b90b0208ac7dc818f042a3e4c38c8ff509c232143cf80f70ac612541499151108e33143ec883b0c2e172a270d1df28350ee607a8f8328360764171857304561e7218bc31705c7099476d81d909c2)) (q (ReplayFast.packedGroup 6 0x19e2f884ea80cb34ac74f406399ea34ac273406187b647e436f94a480bb1b6c46b4057828a24ba028c39306b500a620687c68047008c014892f08421094030402980460d9c16583f307a2105c439887911ee224c0148917028a1804872895480530f446c6893f21d2247c36d8b072d5625542fc8945194e06fa011c2cb039e017449783d1004600a449483f300a2106c36d86d910e6247c49f8c9121d2245a014c1d5039e0c84191896d0e82245c0d2813f128a17e402b970707da49844ae402383a60ec401483a90046006c165805d00c6019445e891f0db624bc1f9805080cb247c36d86410c9e1b9c49781cf122e05141f587cb1fe61f641f786511255018e02e892f07a20b2c0e782d507d20f94492891712520e2c8eb405d80ba109c21180618c9e192432082d905b62494373891f0db633cc4e591491836257202ec64f0c9219040e8865300ba0f7c217897f0806101c202892b12ba470449286f7207a3bd483f82a707b60b6c48f405d8c9e19040e7892907ae0b6416d89250dce247c12386db037e2554583907d202623d417b83fd10c9015e1e8841b10e623dc0ea81cf0bf232fcadf89290e820e4c4c1832280a306fc4aa804d8be62f2a022c3d111e1010630586a9221500e6120804d047500de1ab8353078d007601c8fdf006e00742589364806f08b47d782171f1e08bc7218f07008200dc0c591c70102021476b8f2f1aba0d02020c039003a3f7a01cc22f1c86085c7c7806504523e741168faf032205dc7df91c70102021476b8f2f03420a6419b8a512c9e295200ecfbf045e085c1168e431f1e3ebc251803b1a821fcc38692e50f0e001e00e8feb000e3f1c25080391f4e001c7e380411c9600ec00e8feb008a1a2c34283171f263fd47dc95cf032208447f88f8325a23b6c0308b6b00ae1fd2022c0071f8e00747f5865d246600747f580411c9600e47d380451db6014404981911f7208647c9944f165101460038fc7003a4bfc7f54045803a3fac0038fc70082392c01d88691ff2197402286730ac64b3c0208e4b003a3fac0038fc700c234e4787941f16d63a9c0be8191030e01447dc82911e6d011600e8feb000e3f1c32e9170807300747f587191fea13a400e8007008200e426480451f263f1c725803b1fd61b1c58c82bd1db650743fa918519764e247fc84df267901160038fc7003a3fac32e94430082392c0038fc7003a3fac0358f83039e019446488cf0e1a0d8c99a8b6b022a3b6c5218ea6808300747f580071f8e018c7c994410072019c7f084b71faa00747f580631f261a2c02e8fa7000e3f1c46480450e660104753406780ba019c7d3406380ba3e9c01c801d1fd6018c3448fd5096e1a62031c05d1f4e001c7e3801d1fd6197403187190e463fd47f089e7011a01160038fc7003a3fac32e88cb230a114c2b188c9244200e425b8fd510d2011499b8ff91e1e3cdc0c9882b020220cc7c14063800e3f1c02382151f0500e6031808f1faa001c7e380391c9600ec00e8feb119e0d8c04880731fc1024600e8feb000e3f1c01c8e4b0076232c8c28d452711023e0038fc70072392c01d801d2b363faa039cbbf1db6512c0ec4063800e3f1c00e8feb0cba4a2435a8fd5003a3fac34583b8807300747f580631faa1a2401c8f93000e3f1c10a821f1f063ee49e7880b1e1e232c464882b2442292a031c3b90073018c7f8801d1fd6001c7e380391f06089c7d380671fc2151426f85051d4e01049c4918511965102033c01d04cd018e01c8f83003a3fac38f826480bb001c7e3801d148a3faa02bd1bb1166461436e9388807300747f5806b1f4e001c5228fc6803b0074725803900ba3e4a00ec06300723e4c0038fc70076019c2a980391f26001c7e3803b003a023c442401d80e63e0c01c8f9300ca001c7e3803b003a3f540488f37010a46e465d8fe11ff20254315866303f6015c7f84095800e3f1c228804509c613947878ff1089a3a9a048c01d1faa01cc7c180391f2601940038fc700760cdc9ef862d03ee1a4422882931fea4d9c7f884e31fc208a49f58fa71a923b6a047c7fb1a81007601c8f9325b60cbc6628293116a01cc7c1801d1fe24d9c37c8ff4803b01940038fc70076072433180c708a200743fa8d4080af0a4c01c8f9304524d9ca958fa6803b3cdc0e780071f8e10dc22580451e1e02c402b87df014e03a400e8eda80e700e47c98065000e3f1c01d866b00ce1fe478780730fea1fcc8c291bb0e1a488466689d102ae077c9fd85f704ae0bdc180808f1fc202449f58fd5198a4b6c92382470666153c268886a81233fe43378257000e3f1c66684df13a2488438680391f2619ac0e484371db6024404a8ff108fa097c36b8ea72c3646e47ea8697198a491c46082a50a9e02fe4368730816315443f18c1681233e4c7fa897927e5023e0038fc7199a137c01c8f9300d63e9c032803b032a17a47538ff100a24c642868ff527e23b6a039c0391f26001c7e3806700763502033c00709463f1a01cc0071f8e088c72584a300e63c3c0038fc7042e3e0c33582231c9600ec1108fb9043a3e9c0e880391faa019c4db8ea701221fd48c291bb199a216c0ab808f09be3fc412b8fe126323012048c0071f8e00eca0e8185040d023e0038fc7042e3e0c335821d1f4e088c72580391faa019c4db8ea70076216c0ab8ff104ae) (q (ReplayFast.packedGroup 6 0xd8c02b43a5829e301a1d0c67b08c90e2e3ab95f486f71de43b7805686e70f3c0af8c1086c7157439f435b8df20ff4a9e427d82ce0342004c27d00110d5e4c6895886a75abc0ed40d181960344018434f86de5bfa1a6c5f306510d261ce90de86830f5c41641fd86d207f2199c5330c3109f62f9843d0876211434d42678c320d243dc42618796451a049c2d12575002600489568023024c985400984fa099c1a08011001209842d88a2d171a267213ec34d04c309f41998267148e10d43788261002210f421c843b17e6225c292434d84ce0ccc00880090b6216cc51689772a9e13f44f496db13f90d063eb833284c30ccc3eb826080230d040088267143e313450b434184ce251c4af86132905099e133801100120d0450842678fae189c29584390876099a1a4c51d2c250d0621c843b0a6a099a13ec27d06670044498427d8c2209f4197c7d72af109f621b8009065e137c13e87d71f92547c8f184671fda013c2568e4c84fb0ccc197800904fa2672199c531065d0cc61a192a4865f1f5c3088009086e3f24311951f0c4e13fc23291f1146219ec788856d1ff50c5e47b88152b16262c88e43158c224afa04ac0950062118c2bf430b8b221ed213cc06d0bd90046004893904f210e421d89410c0a54444af853500210c2623d91b30c720054234430188d2524a17ec08523610b8e2338465002a4f6215dc04f00f6029213cc531086e10ec13c427d886e10ec13e42a99b1a5ab447a429585a20f4429886f923e509e61e885fd04f10a4640a925684f31b64437427785ce0dec68c420788ae081c3a092132ec61b445f591fe80230044b0f4267aa02004637a8898801300242a08941001214ac00840098012189a10bc6f5253900263eb80090fa2099c48c827707a210f421d82bb17e6085c2fe894704f2054c4a082a9129d09e61f9827918224414412836d06de21c44868291052a106a15dc3f3104221cc0e081892dfd09de1338999143e100415382170bfa28541548a1b1842209413b42a98a820142153c9072a010a56a9b8437052a27b4360871b0e32150422b908c852b316c6c08a00852327dc62d8a0a84cf10f421d860107ba2114404881310e223d4410958b2b3e34243d691fd021e1d04133827902a60604ad38a172b0a286a13cd61703820fcc50f4267821e060cb0b89f7137a282a132c5fd0db22f2a131c6050bad002600482630a8249b40048263001a184c26f843d087625cc50f840129a6241c5f98217142e1804133426384c614c44a04263887a10ec0088a1512fa0a54148894717e6225a008c437087a10ec2fe8845111e537a004c0090c4e10dc21c8fd7095e3f22006c6052345002624286170fa2098c2c485c9114a228c406895f07a211041f98011001a002431a86f52c3e4da48a1929d120e1ff40b08331100d098e3e883d1090a185c008800904f2098c2e489851352291c45186f52aa220348a1929d13e20da40b0426387a20a9c2fe85f904c609944be896321d24da44b44263931226b451a826314810a9e1f9843d08762024483882103821644a84895e84f30fcc1e8843d0876180413c88451012204c43889071042562cad381c1021e0d9c0a78591033a54244c4427987e609e452342a58de248c214acc93052a18042fe89a0852b10f421d88670fd60a4621c843b0a4a1bc421a86f512bd0a0e36c91ca84fb1b642764279887a10ec2e7884329ea1fbc48695d10e2a1ee213bc90d2a0109a605181a084cf099c4d08c931429099e2a0929508ae49b42ed955d1331099648c89471282098e09992950bb64662130c52b0c4d097e0ff838708125b1c15982c884b70d0c141425984ee036a119c40903fe0b0446383bb06ce4a7a116d10521f2261a112c4f524fe476210ccd09298a0d2210bc43b087a2022106c3dd2325081e30492fb223a043c47f94bb26dd07f61e88dc9286d019675f8a0880c7018c03241fb85aa30620fbc6b903c243c44d28bf1049e1d3c02b41e78a025bca0edc3cd2e9107661d1826104b64bbc0d841d58062050c0a480c92d91074e1f481ba809b21e4449887121f20fd42f98961009907461689140839f1f444934041861650ec0ef401b8036010204fc01b013d072600d8b38837f006c1d74195803624ca0c5c01b0c5d061600d81e682ef006c4c7415b80361d320a2c01b117504de00d887c8237006c423411580361bba07ac01b0ee503c600d876a81d3006c10640c780361b52058c01b185d025600d81368127006c354409180361bf202bc01b0ca900c600d8030805b01bc96e40238ada010c255401b8036015c016802301222fdc4b74091804602440788ed101de2492048c0231431015e00d802d004607540e7805702b60f9c1c9872d0645015e320864f0046006c5fb86e7005a046c4dc86db12de418a028c607253100b60118bf70551006e011801b0e0e0aa200dc0510046006c048802303aa1cb4ad9811a8037014404980570046006c01681cf0286025439687d90236194412b896b074a3e5c3c689da812b008c048c0911f5101464cb80930046193c32081cf012a265c0118257074a01444b8409593721b9c36d8c3f17ad024e497802303a2073c1ce823b03aa046c14a8f751f2e18947d28cf7060a24a2048c2d30749023e3688bd6811b14dc8c940738a6e1be407783a12dc101ae8fe910721b9) (ReplayFast.packedGroup 6 0x1adc35e80568dab3d5c0c38e628d8f15742d346bb88e617b20adc55702b60dec356c4612ebd1aa6350935e88f3092c16a86a8841311e410486ac8d6b0e1c11c46a987d251b2348c0c90ca507ae12582d5226e1a6c0f58690887f05ac21f469b87220b540f080972ad91a361e5868c8ca705a43294699837a18b6064862c8d23032401840cf87d2174c2af81d3083e033c0a4468b80f65a02344c54b0f99003e87c87b5220a43844e296ab2dfe1cac3309615001d19fe5d68cbf171119ce0b494d08cdf155c3048c0a8cc700c49f0878d0c9119660d0865580f616a2329c165006119462978ada8c9f0594091819c8c83559c32046498062027caab443b95260ff4077843a8c8304c40929533019200c40b48bc48c7f032405d85d503a518de1b589c882ef03240bb443b95262b2421d8ac082230fa40884635804200540a446338b7a2d52318c6f5292d18be2a08457098909b68c183cb07e2091c13696a48c5b033c018462b8eda04da212c55b0849158639c81090ac118961be93dc8b3f17c42cf45e98df230a2078ca3d01e1175e1e8963d2b4d173e1ef954683630f540d845cb8c7a4d622e4c6050c36150413c45c78da24f2a1aac3e906a9170e8a98cbe85af0b5c31945738be618648c091f88a3f205487b42498492147a2a9c1310339146609780cf1005004e330874b11c61462004c0090025154600487e68a4700243ed400f8012003a28fc0091139146600486368a2b0024460450d87be10c2031c06319e913ee2fc87492d4513b61fc815109d3046491a44e782ea591a272c1871e71138e26186a71bfd1386a1491f123c112f63008d08897323dc43a9222895702f4b48449f840e2ea2249c4070fa6548a23ec2e718ad118e31f973113f1114e1fa835288a31b6c424444d8e92327a21dc6ff0a5e527221cc6f901de47ec88b8c28886f0e549a3441387ca0784173894c87d71f5ca44434784965a0c60c86f101c630a2130c3cd26d108361fa83cd2a760b34876407385a201ca022c045041a2b8c309826107d62b143ea957884c301143e8841314ea10dc56283f301262a6c1a38045081a51343ae8260868f0f744109105102a23dc438958b17da44748e5841b08320c1c05e86d105964f5c55542618826092c022840d07e60f7412b894b0386070407180e701da0cfc439841b05960afc0fd81f315720d1c55583e504c110de20980450faa10dca448a9a886f29d43008413086e297c8fd8821102a23dcac58bed1a1244748e5810f017a2aac3a086d11ad910de02287d5291e104a106c413086e29d41068ac507a220b48748ad6886f104c2f9825712960834562842187e6288c87081c300d217cc87280e7067e22e2106c20d0fa60112072c06901ca0cfe40a88f7067d08362f98413041a053454d824b08422b141f983d10a6e20b48fb919315ae0b2cb5b4421808a103421b8412841b17cc2098257129629d42108a9b0a6e439410688b711721b44882881511ee2fb405e8bc9158a5b8487080ed01520cfa0a6c3fd0a6e03bc0a64413951210ec56283cd07e6104c022843915c6181c169974f0db65d2c43988770bf223dc46c8add0f56113454d87d10c2600a437887250a56187a226c24713c221d405e8df51555112e2f9974a887b4604630443b88262a2402286db087610e4571443b8c0e45fc3ea93232c163fca21cca89011b1b6c1ed808c882729d45448413158a108e3008328882729d45448a3b15ae01142098aab2ce62b7430484232a822b8a209ca7514762b5c0228413225e1b6c47f8bd70fda02f4ac5810f08462b8c21a954f0de2297c8aa86e90a6a2b746008ace884744bc47f88931895108614980ef01ee3b72209c3df008a0b2ca56404595ca01142208a9a867f00241ee86012b1606c46c680fd007a4f9a157c401220a43e419f8864808b2b9421082af0596011454483db05a62b141f184052ab62ae4af788f508622c1c3eb8ae287ef0b9c1bc929e808b2b9421082af05960fdc55583d7008a092c20291ad11ea363456b80d5084645fc2f98ae287ef525456283d105960abc0d280f5157223c41fb8a5e855f0abc562843908262aac1578045958a01141b496851571104e1578ac5082610e61698a888827104c53a42af94ea101416583dd055e2a2421395ef15720e0c8ac44278c02204c47a8705239510865728421084e2b14b3b8aaa886f0b5c8c64427884e2b8c3eb82d91f51109e3238ae4884b04ac8cc4423880a092c16b8db5235a1b44af0442195ca108c2128ae32aa2297c2138ac52ba20f44478887115721024173842127a5109eaa88a5f292a4dcc544813f07b61b6c56e85f90f5e23d447b9105077247f455c442588462b942128ac5009b0134ae84425a92a2a241ed8b07105a23d447b8ad7220a0ee43068ab9224647f452f442395ca29d4209954b151110861be838f072a2ae4562806b14bd104e1f2824b05aa09860f0913717fe56b2022c3f305a62a241308aab03c201141f295ad138e29d2022c2d315120b2cb428ab904c22aac1fb804514bd0fde1f481e12b5a092c0f5913702620e44193832107660ba4175867521fe1c9c3b843eb87e60f441f58aab2aa2297c27e881b15710fae1e8861309fa1f4455c83692b4e21cc47b8cbf28fa2b721e3c3a927a50ee641089070f6a585c3ae814f0c7d0ebe3eb94a286c7)))) (q (q (ReplayFast.packedGroup 6 0x14cc3ba812d024a0e5407b813502d2196209ac39502ee04d404e81a2825b14cc3ba86150f46099c1f282770aae1d5c603876d11860504096876684ef1dd430a87a304ce14ccac486cf01ee09dc0a785f3146509de39682750b52169c320847708ea05dc38380d308b64f2a133c7730c2e14cc3df82770cc23034133427784ee1f62330c5330f7e185c2a3839503c21b0405186610995099e66082668f7f1dcc3df85f30c2e1f64603814f14651efe2f9861701ee151c29b8ed70c3250f445b85bd220a47ec54c47738c2e151c29b8fe28ee30e542b2837b0eaa1afc3d0475988ca19ec4ee46ad8eb21ab23b6c5570b46021495f47678d4200c48d281a9006e2f72299c0ad0a6617cc3b38aa314da289456190e511722054ba1810f2c0e2b0455183d510591ce639c90e48a8757d461896068a6702b430b85f30ece2afc5518a6d0a66186445c88152c662b0cba1810f11ee0f544f187ad17761d0430485830a8646f47bd476b8a461ffa3b3c537015a17cc30c88b7220a438445f87ef11722054b70876707961a3422a82cb0bae038c53580ef0efa5b1c5334767829e29a41e790e32b4e043c1b38181033a294a3afc48b1fad1d2e2d385a302d247420adc77902b51ce645c88bf0fde175a354c6a915c11cc602792b48d7b430438890c68d5329e4b398aae89331264354848b14391aa67e684a51c8112667de8fc1093238fa320c1a7241d15963ba87d885471a541a1876711da20fc99d41778d520334018413b937e29cc52e8117155102b61f480ad027605dc305813d026606f40648653180d08163d1824b0f7d07561f480310c5a04bc0de4177827602b40bb816b076e08142b241778276190409d80ad0eea18543d183e9034a05dc9f0856502ca18b487483550d42194c31f80f7081a4794380873105721b948a24177a1d232dc2f982670c3222e447b87370db25aaa09dc0ad03aa04ec05686150eea05dc367413b815a1ce430b90e90a8e1b3c3a5813b0546469423b8077098a132c35e846c8e9704048ec8149009645da39cc6990ba60fa40da90e92e1a02b43ba814f0c2a168c042862d02da28cc3b847318c721cc2399c34115a91cc631e863b05e6482a37ec07d2349075660387750c2a155c2d180850c16575409e83e90d3204ac0ea469987d2107a330d18f047d15963ba86150e5a169c2af873085470df415141778b4e05dc06745399cee39ec3888e78886f08fca1284c88547102c3c083e9034a559c7c093f7049a05bc0b680308493110454c40ada1d202b41248ad3054604f439385c114c50a8e2dd8ae08493092405690e90be60fa415184370c1604f43939263083e07541f49263027a1c9c1fa83d10a721df40b785a90e6646a42c383670832450c43886f1220a4534b098a210b8250f229cc5391566170452a453991e210ec3b58618886f17cc3678437087b5cec8d483b6886f099c21b83d126fa10ec30c8539159a32fc552443b87ea22dc9bb88be8547092405690e90be62afc5518ac107ae14e430c88b911ee1cdc3d687412672170452b4249815a57541248ae10b762b4a124c0ad2baa09241be82e702221b3a124d0e9015a575437e86170a86092436783950be6099c1518437956e16ec55942a387a204c49be94370e8234441d982a30b7614e430c8cc7088222dc16595ef15310a8e56685690ada14bc78e426795aa16ec56542498c2e43a405695d50dfa2b0455f8ac3089214e42a187d9212902b61f48739037243a42f980ad15b62b84124843d155d09263208738815b1ce48748257086e17cc21d869907ea185c0568389185a1d04a1b88f511fe441487c889304cd02b62f9843b0d3217cc2b283d107ea1d343a5937d06761d7c3b089c52d5610648a1866110e21b1488282af2c26072c15180ad04911d2e55a8ab7154210f621e8cbe8d331d743be8565aa1224344498619121e1fbc48388f707ea0f444e2841921fa145c421856515520da455b443b8be62b0421e8736886f1ce421d843727c21a64396814f0e9910de0988437072a17cc3ae837b2a12093c483890f11ee1fbc092813107d22714b5595d10e821b441659309051a0324329809f033d10ee39c90e90be606943a580f508751d2e874874b0eba4f8434c872d029e1dc239cc3e90e72182c09e95d50eda2b245318aaf07a20dbc931841f07e607546088477029e05449868abc8edb1ce4aea813d0c1643a41f49263083e075423b876d0b52053c0b785f30e9a1dc65608ab10a5e13aa3b6d5d50eba1df42f9874b07ea5424486890f11261fbc30c876b13362564550474b95822ac41fd8c1d18c11ce62f997150e7e1ce43a5476b8a5e296a39cc75d07ea185c39c474d87ea0f4430b9617182220841b388f7138a1d04616474b87ea0f4487e87b52542241c486890f11ee224c3f789c50c32106428b81891012159452e473f94c616f457047398fb20f4439c887311ee27143a086c10f311ce620c836722e5074e48688930c32243c3f7890711ee574439096aa82ef16a4396847702ee074a39bcac3197e2a8a399c5a90e5a0204398c62d03a51c9e3938d148d330fa409881250d311cb62e993da8e4f536c99c4725877635a2383c6e30dc2015a354c6a900611c1612582d5050d1bf61f48c4513b91bbe3c2878d06491bb63cc83190f3d0c4601983108dbf39fc0c38f708daf) (q (ReplayFast.packedGroup 6 0x320c5a2452f82a20fe4039427398be030c139400f8a5e003c323814d10aa2df2297c52f0ae6167c00e8a7a8b3f003c2cf801d10aa113c54645698b8215a234bd5af14cd1a2653c80c315191a1637a86f915fd154e6418afe81771a8405d437387f20dca23ac5f5141d0a36390828c86370fa423a412d87aa04b2188c31b06210e361c685528cc30f94392411187220442324c457146d12ce00e804489270f7c24942bb89660aea0fdc24b03f517c620487b6839310240e444438cf626ca1cfc3dd1775074e1e789b4837f180c4cf411787ca06fa039c1172469003e29b8589073e01cc0e985f3001e17c42f984428be30fcc2f98619117e1fbc4ac88b7220a47f445c88f716fa2db45b082e70ae650dcb7f8b350e820d9c67b400f95fe0fd4b8f96e10c3222dc45c88bf220a23dc3f781c100d2003a0e9c073073e2dc44918b7480e701cc1cf81d30be211045d7439f873e0fcc32485f30c3222dc45c88bf220a23dc3f781c1029e198461589591bc62d9c4fa8b5c8cc317cc30c88b911ee378c57e464980e60e7e2f9864916e22bec30c88b7220a47f45b1882d06820e7c5ad81c10cb3053c4fa46498be6074e1fe81d28c7f030c540406787ca019a2f5c3f1059a22c22a4c3cd17c50a7e1ee829e8a3f1e4cb2544dbab121d5402b425589b60952242c78d0b5102b63c685a6803b02b492e801c88db110453343c388822a3a1dac0ef153d019e47b8066853b47ec54f4135aa762af2060c04f08d9019ea66851e803b02b493480f7015a0b6c1f094a900ce007405682db07c2030414e918f043e0854111842b076a0a1c14485090a0a130a060c01d00ce02b414e918f05b60f841cc81350856132c26483b50a06030214ec0ad05b60f842f9829d080e0f0c215429d81f200942c34067878602b416d83e10856101c2f986170a6e152407c85871fba3b5c14e8f9c803b02b416d83e1295203dc1e180ad05b6185c00e80672756085411180790c72190c2a385370909161e6418a9e890b1b941474067878602b416d86170a8e14dc0334299a37a317414440679dae3e747d78f8f05322a4419b8066803b0f0c05682db07c2185c2a38537003a463c215840701f2355a00ec587090a14dc30b8547078602b416d82390482390c76b8f9d1f5e3e3c00e8fcb05321a5c68f80668b0f14dc30b85470b0e463c2f58e43092e3f2a2f5cacb08722a522c3c5370c2e151c1e180ad05b608e412091bd1c863b5c00e8fbf144212347e54067952e019c548425b8d2a096a14dd4270d0a0a6c9fc42f184965a2412588ad040204dc17881768ad347f45cf45658cda590a299c5d1259111de2e985d10b4910b630a842c88eb498c316445b8e323f7222cc04f009615fa20ec2c70b4d0f0e1cc80ac876f1e9438389f286f7068c4e984c88627013cb9b42c7a802168a03fc07f00ea09020bcc1791c46063c71e42b78c724e72148cfaf0322390a147d055051a42ec38c90c2851b1c5438f90bc84ef1b24372426783c2492c89b424f8f161322126c5d30e5a52ac2d141eda41258e2067c557019d05be105816f0b0d02ee018862d01750506126863e826b463c3c5869f234e16a2096c2e1022e5a82066c4ad0942399a056c13503da03340568a6d025a150c0a042498ebe3fb20f6c13503da55ac06685f319062b22090c3dd024107b606680ad0be629b45498ac307ba07b456481212a7507b60668a93026a0b1c29b83ed03a703bcb6f413583da155c09a85330c2e56240e986ad0fb204dc91841ed819a02b453685f3026a092c29983e50c2e562412487d924621c0c09b90e50e0e07b445c8291051d092609a861704921f642999589019a48c43ba8137261e0e54b8a4249819a2b0456185330c2e2afc3ac8688824304844834135819a14cc30b81d30aca092452b866f026a2b0c2dd8abe8493033429985bd15860e2c2e08abe826b04949f080f70269074e06680ad025b29b46318ac081a7130c02784ca819b04b4069956b0a66562412585f3049209dc0a0838b019a1b84371870706f61b5c23a879f0b520e540a7874d0e7d03361c5958907ca3fcc146824f04ce033437881d3024a0e5432441d38e7e0fcc0e987b884ef04b4069956b049214ccac482cb028209dc37086e30e0e1b5c1bd84750f3e1e641b383950eae1074506873e84ef1214ac48d0304960a4c2c48ff3049e099c96882b7056a4c547ca817708ee3f5c923888d107e3312133cff713de1b5c3888fec849f0f9489a42498ee6034e06985ea83ef0b9c3be840906fa10fc9fb832518260382069c7a3025a14cc20693150c2a02b4ac492310eea04dc06982e706fa4e1a069c755000e185c0698395261e1e743a581f70a9219c433685d31b41034e3aa81ed000e092c1f281f70dc60a3c87880d3057205dc3b69283268e1e5c22c86ce83ef07b42f982570c2e151c29b86191fbe3dec45c88bf102a1fbc0fb86770cda3efc7ec85691a6907de12583e5051e43c405e82cb056a5c7420e8f8f067229aa0a0c6170a6e59f2096c2670a66185c09681410fb2340468187d9072a07dc20783c3076e05ac11181a083ef07841ca958907ca07dc3bc87710e0e093c9cd828f019a034c32994cf11a907de1ca879b0f3e1d5435c870711de07dc1899432828304b413385330c2e1f6407b8edd287a16f42e08a210716092439f412d84ce) (ReplayFast.packedGroup 6 0xee490a961687b3124c1ec85f3011a320c57c43d987b2023431985690b6e2d622b4c7570b6e2c842b4810f1afa17045a743d987b2191c2de8b570eae57d4b8845698be60f7434f43d985ea0acc32383d90efa17c21ecc8b50eae57d442d8889021e0f6440991050ad122d658388f5220a47f42de8ba48e7b1cf457a43cd87e6206c1e686338b6e18ca445c1ef001e222c58948b387e60fe458148b18fc25b12454c2e70d9200cc19148a58db213c22b9c1ef15f207bc2b98b1491471f4c286460f9ee2163c85443bb91020512129c3bb0c1e094a1ecc3d90bea06ba44ec25126bd1dfe3bf8848913318f431c8782806f0f7c3d180368897112c57a4893960a532458a488d83de3194588488b8e1e2bda43ac4df182a23dc8e5887491132c8c29f8b2a8d3f1a7c0d742b1aa76241c485890d10a2209415848859b5a438224fc617161a16142e0849e85670534159438b8c2a1dd4603838b0aae216c3b685a3234a46dc48247c78db60f6c3e342ad9046441442888710559214e897833e85672a3c15985f30b0d154e23e83b88567124c2a9403793ea595c5ee82b30bc200da3b5c71b0e4234fa2a9c5530ed6214a441c1310e8211123b5c4b30b5e1dac54c487f9446369243ec53709d519be09c83950cde437c606486b8a422112429c85317a60efa429c08d16611dae0f0942c84b31dac613400980d200240d740a981520cfa029c053016a09620d6c7410359154e2a98a8e8e7b17bc64145538e7a214c2f984930aa5214e24985bd0b8216dc0f7887d07be12cc0228a9f10d6214c1dc847d14cd21ae2de85c123fa208443587570c120e7cafa8b2490fb16dc2de804509665754435473d8e7a294243dc5b709651cf643d873d03de16dc2e0804510b60e2c08785f316de5dbc592473d8e7a11d42de8b2690f707bc8748ca70b7a21aa43cc2cb13fd1cf657d85bd16e5162e66a8a9085571fac2c541f583ea0aaa179c73d05e521de4168af28c1f07a4b7b45c797da472c05e85c6877b183c1de4875960e29922c5c58b0a4909fe6fc827f23fd21be2db85af162d21b60468aec90d70234599486987261e72433c3cd059a571a431c3950eae25eca5e87a10f360bacb15485b8eae57aa429cb6907162d9212ec3d307fa0972427c3f31a8521261fe94ae908f068c97887a0812b182404a48358df220d2421d2e10c7245a241ac6db048e4a1441a884e906f058cb32483587ae23dc5e7483387e6475c4388873220a070c07281c0906317e4a7c42f78c025d2a137c71d1f61097612386db04de0bdc12e87fa905707040e1882781ce1d66034833e84df549417c928d04dd033641380cd0eb1209e24d84a7095239a2408cef7030e388a405ce77092a39ba402c05908d105ce04281728dff4c5c954875a867b0cf40c781911c4d0cf678b818d1cc1006600c9290828700540a142b18802091c37f80ef100e0cf41584803920e20844c34801875630ca176c2ed024e53523fec38925e51fee16794348ff3155c5d947f781de1be4b008853250915261e6854889730f441b484b92e511fd636c94f88fe70fd443d47e985c20da4b5c47cf88161f3a2f4c0ef0bd11f9e3e487770712046c3cd41cd87ba1d24b19915b29d5072e0e581cd10c90cbe308832e8fc70f741ed8ae88fbf17f4a7c47db8bfa32723eac247059a443a3e6d53923f11f2e1e88a2a8a931524a8a47c78dee34fa3e2c3d12dad152666c8548867b0cf4b2642ef881207fc1c380c705dd1efe30185808a8f151c6d247b787ba2e3a3bfc8271471099e0f0913704ce30c43bf4779875a09448f347558eaa11ea3b8c36906e51d9e1698a4e8ebf1c6c7f34759a11a128c73b475593f619a635191a905850fae52882d114ad03f653080fd07d61bac33487d71ae22bca334c0fd07d61bac3eb8e0a87d7296c1f5843914a103f65308a570eaa19a2004c0fd00111d5652d83d11b1a24043f7894914a21d5427e8a548eab23d48828da50e9b0114392c7d12ad51c263ba81ce8cd3298c52b8a5b05530f4415443c5829e0c52188c3e506210a7e14f9500868f0fcc1e8881a808319a402042b386ee1f4c3bb83470f920acc36683c48daf5c8cb0d81728d3f204c40a881d21f222e4480953726aa186223ec37d08f910561b783cb082918961ef94a28a8f209448695f8884f1d5c3d043c5ab8a1c2435289f886ff36945a141ef8b6e07ba1a3c7d306fd0c961dd83ad06490c460f08704855f0b541a341ef801e01120d6c1e104ce06b4193400f8a8e003c52d41d987ea07241e8937d055e07648e541c990e2109c458416f81ea0f1434f400f8a8e1b5c1e88537001e2ad41b6962f10f2224c2f98618801f003c00e86d70e4a151c0b683f30be60f440b7836f17e905beba58b3a82db1df420481a507ce0df40e482e72b1218940b7888100ae05b40a295df03de00c4191825106211cfe1f9881a8e4b151c53884750daf1b5c2a38ac087835db41e046e38be613ca370c8f7160d1b5e2f985470dae21546418b148daf003c2a386470b5a215459685f321ca22dc45c9105102a47f41e08ba1172a0e0c1ef847c84e71b74169827287470f341e58a7c84e70f34b4583a304e5151e29e801d0c2e151c37586d91fb51b3e0ff823e8d931024921469f86fa045a23ac3cf0d3e11d4ad3881303122ec234fd0e3079e11d40c795a68b3f))) (q (ReplayFast.packedGroup 6 0x22fc3f7868d052e5b840718341156a07ec54b444b8896007400783b987e617ccba583b88897011400785af0c7a013458f83f3089518f687485af0e65171e1d6935e801f0ad400785c721d2154a007c2b5001e013444d835a8b8f07bc1a08b0886b70d04560400f856a003c00e8552801f0ad4007804521d216bc1ad4463856a10fa007c2b5001e118a2ddc2d3150d003e007801d00991616034844f8a6e113c53e43d9809a01a452942b587b2171c2c287d310aa0ad42dd45c78b0a5a3c02645c1ad0607fc0c545858b0a0f6642a83d88b0b5a342c245bb82ea485479c4585829a0134436455581de299a2a8c03714a5152e3e18ab48a43182cb6642b5880e0e0c3e4877728e6528c15a90f481e31c0408d80f10f3513fe47a84fa80ab0154ab440099172205487188b7220a438447b83f3079e17d427f911d0ada002227fc3d51172371445f445585a220ca0dec1bd10e50d6629080ed01ce21142a885930e5e155217cc7750e960d6214bc5f307e60f2cb7084550c320a5c45c88bf100e23dc3f7943705f2569a1cfc6d906d253c21b0c54b01290cce2fc94e285e70e1c2dd42f187960d82177c63d05dd0af61f985848217042c17941ef82fa07ba136c2bd05e1089627f8224849b0b3413641f78ba20932021c16d03ed01060218040809b01342e08c930666319443a88b88667023454283330cde17d42e08609011a2a0c103c20708ae14ac30c88b9102a23dc2e343338b8219bc2fa86090b6a0114199839f117119be02685c1192619660468a648b8f171c3db406580ca3dea319c09f222200c22f8d15d03e1170604683b9950e023402683b90b8117bea828cbe8bd70eb4a4345c18bde145a16fc2df06bd16f61cd81a0887704cc2ab8055261500be165802e86c30fbcba3434d8b6a2afa116c3850d9d01362a98c51069a013454683f300d229f41d188b7117e44143f790e10d1a106c20c814f14fe0d9c3bb836103fe2f4a026c34d045a01a41d185f30c3217cc026422d87e601a41d188b7117e10ec3f78a7f18aa106c1b382cb045a456453d45bb881a50522cfc5030afd161620083fd16e90bb60b182ec846754dc37882328617241c410830a8a2f320c546419f8a2e21120b3c38902ce067a2a5c1a90a9515ce3bb85688ad7441487c830b8616585a1adc08d168d0b3e1b4891a834f0b3c1ad414b8296069c93f456987125b3c20488370061154e0468a808a9718242f684d901290156099860b252e15fc3a980548a7b1a2456d424f8906093a210cf6f0b1e429a1bfc3cb06fd0f1e1c2956086ff0da43f94325a76e54ccb0d972302620e5424f838b16a501761ed805c863b0f1c23e406985ea01a4159412182422e6a129c5eb19b2219a09cc8f511fe44143f68138837b205400441398382002688281c303960022034cc51006e01a41ca8139116e441444288b911ee00dc0348757027206f42a983f7137a2c1c5a541bd806e01a43378045116e44146d288b9072a04e4370837f11460b645a2840507be43e488291ad1356080c129875106490486a6485af176901a6210834d024200dc210849f00d2011418e834d037a2a3224fc13107ce0694173840907762fea0ded4c914fd01a6210834d0842104430b8037024204c41c587d90be60bd401b8125072a04c4a0781bd0a6e185cb708619116e4414870814f00d2067c04e80a3012e03042a58031212a3c84053856b13864c7a231c43f0089108621080450a1e10fe2d78ac28843108401b8121072a143c0de870f158106f6092813107ce4bf430681bd019603441e6c653079910862878a80879b025c0cf4121811a0484532404d8ed60132090c08d079a2a1c54681212a010dfe1bf8b48879b023401b831d950e16bc2dd8395008a0c7454143b98b5e2154022438b872a56243ba92310e061c0409b84db2c1a1e72194c77d087d0c76ac4877524624c3c09b420b80fa580a0a2d533276e5c8cb0d817a818f0c749664037806e0bd41598617292a031c07a816f0bc234043ec8bdd056a1f3a063c2f5056600dca4a84b3018e22cc52b85f310fe2952063c87b006f00dc06381ef0be6295c1f983d12e9621da063c493018e329c01b888b05ea0acc202838f03de21bca64814505ce4f4c45b85af11190516449870f15dd031e01b81ef0926003c1dc85730a7a2c5201bc0c7065200dc52b8ca707e6112c2f7974b149d031e01b8329194e4ed41c5814502524bf41f381a505ea0acc06385b70b7a2e8a0a2c617079a1612063c40905ce0df4440814511520c8c1288031041609ec0f480c687170bd41598329006e329c0b6838b011a29fa1c5c5f307f247f45119712806f0ca41c5842125fa127c17a82b3080a0e3c1f381a505ce00dc4408145137a22a423182510eba250ca85814f2542298a24fc5f3242a14dc22784eb15dd10861c5832910aa57542f98537089e186457c88b911ee2c1c39e438b87160f662db804487170ca417a82b310aa05b42f9838b011a167a1c5c15110f90ca61c585f307b21084575832915d110860468af112ca10821c5c3d90716127c04685b71641127e23a849f0b6e2d2224fc44f0a5616dc24f45538eee17c21c5c3d90be6191c1c5808d163a2c8c1e883f31036288c870865916350e2e23a85bd011a2d2c1c58b4687730f7c1dc8af715d253242a98aee87732c1c47a88f7220a) (q (ReplayFast.packedGroup 6 0x1d044388adf048a441442c81332c020d142c1858101c607cc2308559026e0b220f7c00907de01342fe86d91bc653c447a82cb05a6441487c8859151633541258ae7081a057cb009651068906c609e81b100120e2402690e9151607bc3a0874915be04cc6be858311862b4423085db0ab200143ec81370f9d07be00486db244623d487c81ef2c3e2b9a0f7d6b10c1a15cc179960f01665aca0d8c13d0012013456c85fd1bc60fcc47a910521f206c457395372a121bc43ae825f2abe19e20d8c009009a0bcc1d584d10372558c56f413d80122b1a029c0090fd22aea026c04d00a6554454780532aa201340d883e32a8e100c09e805303624a2c16583e32a8e100c8bf80bd19262f7caa8804d172e2e141da854f02be58043bf8821172a460c87488dd168106c60d880532aa2013455183d101de1f5453e80532aa2013487496d7154d06c60298bdf009a5544557413d8f862a82029c009153a014c09e8cb500122aeca648ae682cf54e43d6413d80120134029814d0b122b1c55d815f027a2a2c166800915160b7436d93b7028a1bac7a6413d8012057c1f390e915b206e456f854f0efd014e026838900a60f8ca5184031382053409882e7274a1bbc108966080a701340a683e70262316c5fd874100a600245638ae715be0f4409e405387ce04c41c482e7274a06947c09533276e014a0a6c009155904d665f8ade824300241f883d715b22aec16885fd073d02368748544809b0234026841107ae04845ef919f17a60fcc20d8871220a15ac1da81c28243002454e808d009a04848cf841105ba2f4c09991e1017a0f5c5ef813480d304cc03491e0826b0fcc77f841b10e221cc2b5824d151901a61c4806882430024168919f2ad22a2c05e825d0db61522046c121011a2a7c2f78a98811b0534090804d07ae04d4570808d21d208345434135997e23d487c804d07e6104409a8bd3142654ec12e8a8c826b32fc47d885711ea43e43a4860707e60f5c1f4809106aa107c00f8021021e0c342d8816703620d9c319813483630b44509416783a22b4a0a6c00902422b7c54e8bd115cd0486004804d17be2b7c54e80090bf2153c5ef83f307ae32fc47a9105108a0e74077884909a258040a78ad9157643a4205877705be2a2a04fd11301a101a6176827d033901360a6804d15260f8c649954315322a7c65f87d711ea38cc87c858a809b05341eb83fd009a0f8c8bf9543017a4a2c3eb839b059638cc04f806908a2048204fc3e31c664dcc091954322fe324c87480c9011a52cc2a7809f0342053c0b3877f0a95059e3bf8ada811b2b84b6b8ad4809b05341eb804d2dae0234560414d80120f5c5638a9d192632d456f8ae70e9204f62fc948b2a7504863e18a7e811b43a45e982dd01ee1ecc07c8a930dea3b92034ca8d153e1fdc55e404d97be2b2201bc77d24810076b6b8a988013185c004804d00d200dc0a682d70fb204f404682b5003a0f9437188630b5e048209ec14d009a01a4125803705ae0f9400486170fb2340468186c8811b01340348037029a0b5c30b80090fb23404681912d0be60ad404683f310fe2af2046c04d006e01a40a682d702cd0136026808d0aa221ec227408d811a01340d89673027a12cc02296730bea0f0452e8a4f0a8614fc52c413d8bea16242db96dd027a2972046c04d011a29342db84b30cb106c602681ef0682296a026c04d1abe06c402685f5056a16d404680090d522b4c09ec609040d0136026814d027a24ec2f9808d09e629b20eac11321f2441420096132c2e54dc3da81cb06b104f6046800914f1023609e85b7096617cc04680090a2d059e0048ac8827b002409e864714c504f60b3814d034a013415a893b027a1b8c55180f529922ac20b3c14d009a24ec09e82b5034a002455790e901ea17cc55e815f0ca213aa09ec2b504da0d341fa83b9052e17cc09e87e9061623dc06f413d809a0fa429080c9027a04cc14b860b029a0bb42b481d50eba059cb938099196d0ee615a87e9009a05342d79685156d09b61a6804d056a09b421f434d85ea0ad400485af15c20a5c0d842b589660132159c793176509b6a6483e90a4203240998ab105da18b40b3809f069905360a685f304d90a5e44d804c84db00242c341b180122b6c1a08aae81bf378c55a40098362002401b8069003a092c1f287a3081a4c5430b81e10d3607ac16a91372b5a0a5ca169255058a1b4405b82bf0f82037c13683bd22550a5e0048037036201a412583e5081a1a6c16a9137058a49543b9826d057d003e1f281e118e61c1cad64009801e0acc14b800907b211d453440098966003c15985f3052e16dc534800921c90ace159800f0b090ace8748297001e0f444168aa6852f003c15a8aa283630acc007c00f03622c7c2598619077106c615a800f0b6e12cc2a9400f801e12cc0268296801f06c400783c70a6e0efc2f9844b2dc2331c071845583f61d9a1e3c00f08aa0f2c16785f30e720fcc2f9800f14d61ddc51190e1029e0f1a22ac5f30e72024c533444b87960b3c52a43bf949a2444528835b884611520d8c2b5036212cc0268a5683630ad41ad800f056a118c30483d70be6185c536853721ca464c45c86d1102a1edc0d885e309550a5e0468a4e801f112c14b804d001e18643b383be8c330f2c1b78b1f0bca0e940224297801e43a429b85f30c32) (ReplayFast.packedGroup 6 0x7d20a0c87110e644144154133904e0702091c3f50c02072488290f92c2e584c3da95370b2621aa06fd61f2b6e58ca040c081272d027e1f98601079e56a42f281bd10e10266026804500ba184430392990a562f7c0488099013e0254006843d01bd027e02e8607009a011494c852b17be024404c86110a8a027c06580dfaab2037a065c7fd096e5cea02ec009009a011402e8ad9012a2b7c2fc809115162ab416986db2d5624043f782f115761ff4051843c80bb00240488a8b009a011400485fd05a6555414a853100ba2b9c1528a9c812b04cc99c8557037255a4b0381350756032c09181972a9a02543c48654813f02440268045034a4ce40dc95691a2a117c1d891ed088500be00483f3155a2b7c04187490bf223d4adf802f013d04d6b58819b26e2032c329412f8c1a034401885c70375048e30581330aae55a422c87270c9e06740b480d08243140ca1440e980122b1c54582cd15390246026804500a60e6c327893b012102ee1f486a10c5a0a1a048c5190ce600c407b814080a7013402290e906aa0244026804507d206e4029875d0eea00245568ae715be170c3da4053809a011402980bb07d206e4074810786aa0fa420f81b50d221cb2074c10f00122ab45638abb06d2041a05dc35507d21df40b585690e5a03240dd4053809a0114029877d06aa43a405d80918c0e4a64048801f0042184431186630a89014e07b804d008a0d541f481410ca616a413a872d083e014c03d80e8820f00245568abb06662b7a074c355009a01140a086532d7d02ee0048aad153a0484563409f80122ab40fe8aba8107002409a8aac80a704bc09180ba809b0134029808305ae127c2c481450719020e004808300a6013424f955115162aec04f8ae70f9a4edc56c409f80a6013419280838012014c0989211009a127caa88ac715b22aec1e885fd01062b9c4418166810700240299551009a2b1c1f9849f1576057c098921115b201540e280e3072a4d1c0d2840d06ea468202acdf11041014e02680532a920154029808321d22cdc5ef8aa3155e29f404c86db0a6a540437a8aa5120e34fc47b85f924462aa43a08dd48107027c02a808300a62f7c5578aa72aaa29f2041c05300aa439c05e8aa70db2020a04fc05515450266557955914f9020e55387db1bc50156029804d2a92014c5ef8055013e55e431385db010643a404c86070266167cab4409f80aa014c5ef8607010643a404f8133037255a41e481070f2606740d1814f00ee034421281db03de18a407441ef80a62f7c02a8083013e06e41e495690c0e04cc08381db0f0a2ac43b1800683b72b241678abc820f230c2c185db0a06188204fc053010643a402a8bdf0133041c04c809e836317e4ba5409980a643a4b5886070b120e7404c87e901d329fc6378ab2813f014c5ef8055010643a40838ab12a721cda04cc00d0a82028c36085dd2d2a132c8c8823e81070e7402980550b12026404181db0362027c074810f03dd03a607491e083df07bc1b4837f066616ea0f7cab70b622aca04fc09f11ea43e466a8b990b622e6a0edc1332ad203a6b0d80e88363014c04c805517be041e06f8ac881d347840ce972302f5020e02a8589020e0d2405186c1024606840bd8083010a10da06fcabd15c22a341b483ef089902660298091012e014c04881a1010601f40a7919f0132439c05e804d049601545ef82d5057e082c1f686f101d2037c94e8ad30a5a2b6a06fc1b10f72241c48488f710ba22bc06f41b187962b4c56d84ef15c103a6029919f17be2b243dc890711ee027eb3a867e8133014c048809903420134041806985aa596a02ac05500a601a463e96b121d20e24026840917be1624ac081ff2226027c01891e11e9209441d583c9189e0d740a78cab0eba03a416581b1045a1e1c0ed81ef07ea43b4a8441ef800a31d45a841db800a4a7c5d541b18452211a074c2c10be208e2034c05300aa0e2402694b303de0e240ff80a318861b04423405580a603a40348055020f04cc1a440e980a601342c480e92d6243a41c48607034a5604889809f006247847a484d907560832074c05303b613840d88389009a10245ef86070b1207fc88980910dd61de40f882cb020e07cc8ee80f305720eac12a835d05de03a43c2878b0d0107ce16486f103e60f2c87741f3957e16c456141078712089c11481a303424bc43ce8107253d07c6303877903fe102460c82c10e76477492a915d075647840f895ed189d076e0298389009a07bc0ed8f490756081a0f7c09121ce0d5406480210c6506c6029804d036201a48cf81b90756081c02ac54500aa176c94741b18712014c303804d0b1206940d881f323c23d2409781230756565401881ef09b2083620481ff189e0d74655878b2a5a08fc2e4969483df014c0f98f49075606c41c4804d08122f7c0ff820706ba13843c281ee840f0e2420481ff1886028c627835d190a093a0f9c389009a07cc04fd581013d07ce02981b117be181c02687792c3649540ed84e1081207fc164915f22ba1d6c0f7c5450dd62b845698c150a6a43120edc0530362586c92a8607009a1de42c48389081207fc05186c105924e5c21b41b1a22a0242029c14d009a014c1f1914e80a706c409e800915760fbc1b482e107ae01340f78ad90c1a014c0af8ae7081a43a454582d30db6327c0ed8a130972))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0fa840d024647ac0074123827a0fcc0a680ab2ce605143f381ee81cb00bc02a81e50736101ca5b842f2a7e0b2c00283e1029a0ff407781eb0c0220d206cd63322b613ea05fc74305ca02fa017c05503ca076c30080e503ea04dc09e802f01b207ac09181d9008a0ca40fd40d9872a076c09e83dd0c0251bc3ec8d0101ea07ec9be9615035900be09e81f507ba18040a6802f2ce609340f5826d01b256a44f58871007a0752136d68502890936300812303b2011413e81fa826f07d41cd8005080a4544926842b03d60eb4b53826c81cb03940ed405583ca078c126805503e60f7409b81db06be04f45d388f1029a07ec1be82812ba20b2c1fb81f501d2019c401435f86be05341c780e503fb07d4002924c81cb07f430087c701c90d7e3008073097a5d440a78151102601140fd90f908060e0c3be835f075652a4a4d8004826f180412681e3026e215424980452ea2053209bc24d03c604f41ee86012e962e740f5814d07ca0d940fa836b03de04dc0228c210e7e208423e81fa826f562491885570d5a04da1b5cb9d029a03f40229589001d0d960fe835a80ab01540f24357902a21ccba74055849a078c02a836b06ca17fc26f813d053e076c603824506ea053c63a826517ae0d5c1b381eb059602f4133814c86eb04f4122893686d70f740f7959f103a24041b28de302790d9642a829f03b5015602a824d87fa0fe41f9840103ea07ec09e965303b501560f180450bfe3084ba88821029a20541268c5f03ea07aca4a8055027909360f1804518420934411412d902e04b20f4c3e7034a0b9c7c08781085a4d4c35286cd09b607a4191416b826205ac5e243638cd211fa1aec00906b3051c0bc4355a0b61c4c82e434daa4e5402180c30129260164ac243499d161c4474642df85be1af4389871721a10d16a7093c684171a541054341831e3eb2192c8870c450c7602792d2861b0de451f430b8bfa378c47e88910db214c4a7284d111fe1fb41b2856729e9039637b953b253a44040728906860f3d540c38e5e80eb01d472942eb87ca0bac3a7832280eb1d0408783271c9e15b403a42ff85fe12a4253848f1ce1046608c8bc285ff202c2568497214908361068ed885e739240c38f3485e33cd40c48fb485df274c08193832e090bb62e993d0830720440c681831c550ba60498b7685bf4364869871d21910b6e3008d3e85af17549b642cf8e5a4a620dfc757037d06b640987ad05aa06b20e7c47b29421a8c0e742cd87ea4fa2160c3e3075d0ae62ab855f02910ad61c9879e854b42cc38f90ac852f1b6c1ed83ef05a60db4a7842958fae1892146c3f50c610a1e1b7835285030df41738871063a21ca085c10b0bd909f62a1843c84db020c8978c9303c9097e41881ee800b0b640fa82d905b6001453d419f9d2a063c75a40058fae0b6c16c82cb000a03dc0cf954304d9067e07b86db04be181413e8435080e513430986f1108657146798ef30d96153436d8a9914ce17e48e59155033e23d213ec0f704db09b41da8edc84db0f6c36d8831153100163eb82d90596001212fc6db0dd603747618697152d00161ed86db0732520c30986270a5600143a087ab04be2a7a002c0051aca2a5212fc8f511fa43e446c87290d5e59043da425d8c92177494a42518c72570a127c24f0322063c710424f9c62063477c424d8fd617a20dcc1fb07f205341f183d7049a078c04881b903d607bc12786db09f5093e17088f510ca091c8a781f4849b07ec0a883f9049a076ca69890d104a21242d681f4849b1f4c0a681fb06d605440be885502ea0e647ab42458db207ca0f4c1e906c508e6146828f0e361c8c866422d89821512108c4bf009e11aa106c51b1fa1082e19c872b11ca1da400088ed107e493a103c58f1f9903f60a984e88013002407e41fd8012254a0fdc009157507d60048a9c83e7002456c41f1801217120f7c00915bd07ae0048a8a83cb002453b41e3801229820edc00915cd062e0048ad08167100418b890710421ed40e0875d078901fe1c282d5006e1704a8c88ac80fb1844a414075860e063c580406387ba0f5c534403980ea483201bd68305aa01f401c81c507560b540fd81ff070e1b0403f8241014600da01cc2d500fa1514b4180b3257a00e42b28469038a0eac0ff84092cc21e2c00480630c4e2b62059c07d2d060b540e283ab01660adc17991aa816701f4b4182d50a8a07eca2580e303fe0a2c0f291bd01660e140c589cf00c6440c5dc40b385aa01f414591bd2d06151401c824b03f610240599597014902cea25849900c62b2a01cd68300fa0b540f1828b03fe4cb43368387007100de0ff927b081200dc8e9407d801202cc1c3811301fa0b540fd925500fa01fc33c878b2eee062479c40b383f60b540ff80b305025b0435a419589ca393206cc3f5107902ce16a968303f607fc12580b301b259e492c9667032a078c996866d04790716125969b228906f61ce81a2836b184400641698f4a1e9c02b41678fa2059c206944c82cf18acaa9414580122b1c55d83691559047603d8480822302440268391022204c402282e92a660d5406483cd0c59044e048811105d207aa075c6071ac1031648980ab8c020f44ad493d503a624dc43888730e8a1d1c36986d9109a072c40a958b0226047417f8865015603143ff85230fba145407582d10de6) (ReplayFast.packedGroup 6 0xc920f2c6f515c1078e3eb817d065a139a0edc1e30dea0024936852b03b60fec87483e3149e0f6c36d82b1120629441658405293d078eaa18a6283b70f8c3eb94a314a906fe11c828f037e0d520ebd26b253106fe14787170e3a4182043c6ab010e18448ca419b8dea1be454f417fa366395c0d0961c828b068c0bc8008827b05fc0c4824e82130414084819b028902a609e816b015104c60c88130819b0334266802a831714ec015416b8e46116a0a6c14d1f423f6c3918fe4829b053438e871f1f3905367cf87211fb104f67cf875f1fb104c60c48e34824700cc8de941b09ea472207ac0f51f75041e01582491f9103d60c781911e2232ac726403b80761974252959881d3464499982be810711c4015406189960bfc015405d810a4e5a02ac4990055010e224802a801f0154007805d18b607bc08381e306fa010c0f481128087076c02a800f00ba316c0f78083027a0b9c1f381a50bf2010c3a0943711ea43e4a9d81f508120eea021c1db010603d40f5810700aa01741be82e7001e0f9c19181d7008607d407482470246018405e8be103e5048e041813d04a607aa021c05500ba003c1f381e318b607bc02181138b66011207ac055001e017487481f3034a03d40fa80830f8a04f2083c05d00aa003c0b5812281070154041849303b5020e02a805d06ee1104041405d80ba044c022405d80aa017400788550eea04f40a681e302620e2c0fa818b03e609146f188fd1096041ca9992cb03d5062e02a814d03c64edc007414d83f6017442a83470279044e007804d03c6044c2d981ee8227003c653805480bb076c02a800f00ba0e3c65381ef0bf2020c3e3953b03d6241c87488f7048a1ea43a081e12e4a43ca041c1fd00a901760ed813d2d5e04f40fd805d0106266c0f1408387a201540078131242207ccb6b811303e9017609e81fb03d601740f1800f00aa048c0f586db07a2575412f405d827a0db41fd835280ab020c02a813d029a003c02e81e306de0f2c87495a703e605066f88872826f02f43e5408383d6015409e808303b60fd40a6800f00ba0a1c0f1408383d6015409e814d001e01740f1836f07962c7cad3804510e623dc04183a518e90156007805507c60534a5494a3000a1f4c0ed83d7026e54ecb6b9765120e07cc05e918321d207ac36d9514826f003c02a83e32952001417d80828247003c08bc04d008902a67ce87171f4500ae01580a9022e2a92054c141024602a425e8a6e822f045c52c8137015229bc0918c53159904de0548a6f0246322c0c587d7037d048e0a0818b1026441409b812282731df451781390f3d048e4099105008a048c8fe8ab28247062c3eb83830efa1e7c0918a2f027308744fc41238efa21540c587d70272204c8828b932c2e053c18a81228273204c882818b0272050402281379b4a142c09b4141822e296209bc137156504e60c587d702722acc08b814100125ba44094141aed6062a09cc18b01520bd408b83830efa1e7ca40951f28e2181411a835c82670e0c3be841d0f3d048e30883830efa169c13a872d0bce079208bc1230316045ca5b82d92ed22dec07c80f714423b62091c18b2966045e3eb818a8153062c0159543058202a430687d729022b4c559804507c6151c2188b7a8153062ca5987d7005700ac55f408f87e60bdc09c402b80562b4c04781410315023e54a80a90316045c0478c750e4a048a08bca6f07e60bdc04740a980562b4a047c02b15a6062c04787a308220fcc541805314b20f4405495a712b2106ca318367154a0b2c08b8ab28153062c208805314b20fcc438910518421d32047ca6f079e04cc4398a8304960fcc20d82cb01522a9489b81e1017a023c87840a983161a3439280a8826704cc5374229ac7a02aa099c8f7223a1d048e586d1079e24d454183f30266441443896ff0bae106c1b38879154904ce1f981331b7907b61bc841283ab0fd44ac887121f20dbc58f87b503aa1792015c3f503da29bca7d83cf07ea106c01582cb224e0d9cb0f890707ea59b40338aa483db07b48748261150507b60f68a6f07ea062c2088acb07a23634132890122d6449c3f78053006e1064004836d156507b61fa82f703da2acc5658a8304ca00dc8b541ed87ea0bdc5658a8304ca1b645eb8937017a0d9c1b48aa50596099a009c36d07ea0f445ce801283cb1e6c0f6879e83ab053c3ae83150089072e114975883730704b2c81c2835b174cbb04145830600220a0d769052610e41744123808a0134022812302be2aca09cc3f3028102a62088ab30246014c12b804514de02a48b59685026f13f456940a987e60f44884841b10e221cc88281cb102a07045f6815d0151014eaa880528247011452c83f300da0f44b998915163e44141b3887108360b2c893916b022e2a92072c4691072119a03fc7930dca0b7a02ac1b9001d00be1e7943723961d04368844519ee043ca4886608027074c4d89143059a24dc39586c50ec2004a007c02f03b6003c0f9829f03c900be00781f30872003c0f9805503ca07d4017839b0fa6280c51d81ea805f05f409e8df1112e00bc0fd8423055e07aa017c13d1be221cc1e783f30bfe0a0c346830b0271003e017805503ca03943e9813d0126108c1f981f503d6003c0a680ab00fe0512007c42303d60e5400781e105d50396017805503ca039409e842303d6)) (q (ReplayFast.packedGroup 6 0x33dcb84404d80e600240388adb009a2b040078053150a07b42118a7080a72b0420083d7127a003c12b805314e20d6c11480ab2cda2a5c439836908362ad41658232809b01c456d800f0fae52dca47800f009a29c43008a850f8e0012038c3d7001e184c27e81ad17be2ad40228a7105c20fe40af86010ee22b042038bbd2a8e520c3ae83e115aa2a1460a87490a9e047c3d888f511f623fc42c88a101fe219442288570fda0d2c2cb80af048e0c3ca3f803f00e101ce007807315b613f455a852f052901ce1eb800f00e62b043de81d515a901ce0078073008a0cbc53880b32ce62b52039c401001e054c0aa8073156a0b04538429594e209b65ef800e83db554404c41d39ed6164485c41b98dea42d204fc3cf013e0d9c0e98aaf2c7a2084439841b059606e414e41d3884607b4546409f87a210640e9809f10e61d24557847d07ca108c546409f801e2b841e8841910e221cc8828317008a09b412b97330156027a136c967151903be0778a9683c75544048407d80fa044c1ef81e3052a274cb92826d247e173c0074295864e0c4c0a241e380fa003c0f189d30fae5d620f1c07d0eae0c9a03ec00f284a46f43019541027e143cb7d80f90336002403e817505e101f6007807d284904fe14a800e8227003caa8800903c60b040079373027e2adc197811283c7003caa88009065e078a21fd61f0dea455a21dc4f500b215e493243d39d2e062475a41d7a6c611fc31c81d6878b0f141e982df210910e6193866119ed10de82582af20a510b68bd881e87170e2c01582e51f7910ae82082af208510a692a80b90a250eee1dd8d4a86071a541814427884e399c1729080884f00ac1578e6e884b1664a5042798c3a09e2210c51d188d0dae4028579003f18e41b5801f236110769de8fac88270f2c427440b810a49e40bc43fd8d8201821a0c3411e090fc617d94ec87db1b6c57842b59c9a3f2415a8fd687c70f8c73582ff1d010f8e0158287212d0f661ec8e73055e39aa1ecc02b05ca42121e9c3c5212d0e7e72482e51fa10dae31d846109b90be616f8e40859b0b3484a82ef1cd90b3610e802b1cfd0ac61cf8e4485570d7c30e836b05550a3e15882cd1f820a3c7e642cd85f20b347de43c585fe0abc85542db97d6099a158cfcb1f7e0ac47ec41db878a003c0ed83c70db6095c3f186f505b629321e2c00f149e1f5c1dec3c514c60ef4a4480f9287a03dc37a8ef4877b00248748a6314ae1bd41e88a6307ea1ee4483890f0fde57448a182cb077a294c1b3806714990f3627a8578878f298c1e2c00f2ed200221e0c0831fad0efea1e80f701f21a1476c43bd8012298c1fa961f2cda43a452643bb87524c121bdc0a32c4a0e743cf81a109060dea1dcc55b0b010ece3b38a56876310842c8858d1ec50ebe70d82871d790e9674382ff1cd90e7e17f8e3e87230e4477482ff1ddd0e4615782df1dd50e3674382df1ce90e2e72082af1c7d0e2675c82ff1d790dfe30891c886cb18e423f4303805a0d0c975427187a63ac41388ec3036610a41818eb485570d947e042a79c7a061c795404d8c0e0134a40804484930dfc55183d7001e0a9c56182ab0c2201143098ac90ba2176c37a9501120e242c47b87eb049229b48748a810db61ebc3d585cd0e8215f422b808305f61492124c00f0c262b24a808907054e2b0c2e885db04910e162a091fe86ff0a9c56185db187a0dfc53642ab958217f400784d10c262b2430880450dea14c4a80890712160aac404437f801e0a9c56186131592100430880450ba2176c6078c3914ae043c0a99234854f003c3098ac90dea1844022856306fe295c0268a6d0bf6153c49682a711ee202426a9103253a44bc3ac42a7801e184c1538ac886ff003c30880450b662b0a1bcc3e11c650dde396948086eb1e34311435586aa3f341578fc086d70bfc1418fbe86cb08747ec435f9f920bfc7f6435d809e03921aac2df05fe3ef21a9d481068f174c396947913750ca62c88f30864b0c94308830b015a12dc17643258c22189c31184b727f90c2e308830a8647013c23383218c0659fa185c5a50ba61214a4043078c220bb42ca82ce840f081c798402b894600aa17fc4a100550bee29a802a85f3127401542ef895200aa175c5b900550ba62d8802a85cb125c01542df892a00aa166c49100550b1e247802a856b123401542b1891600aa157c48900550a3e243802a850f12b40154283894e00aa13ec6b3005509be358802a81d346bc074426d82020bba12fc0950875094e1f99234849f17f445241cf835a073a126c59d0ac108463388210849318043db41d98c020762122d3632e8a033211cc6711009050e0108142835b003c39287090fa206b43ba951f2902497c0f4872d010a46e437f8798843b126c015420fa1d200220d6c1ad001d04c6098830683fb4afc2ab82c683ef3ebc1378fb2835b18543ba87d109fa07f437686c1041e187c0d682f903ed083e3ba87d103fa1bb4360976b0a8907f63e8976b0eea1f442ec83b307520e4c15a8321045e05120fdc5bf005507d63b786c683e7181414588e10a2107be2fc889f0ae107ae08087d70d8207bc0c9839903d658b4213881883df07bc0f984c900c215044e941f38fae040424180850f3e0e6c10741ef8fae1e841cd8383071e00640f5c32f058205d200cc1470032180c3fc41e98c22) (q (ReplayFast.packedGroup 6 0x1844503878b03f902ae3eb800e811b5444007405f8f0a28a201cd1b9260d00ce33686750f39004600790e70072080c0ff80330022017c05587830c9622641f480d5011a085467c40ab801e0fa430381a50f46184c0858204811b003c0f180d50012080431681ff02ea080c1f486070116084c11087892b5a03f4898812b0771017e007803903fe078c019817507d2044c06a8009016e56b41098215011500ce00880390406080416a847907d2092c0d6876f00be00cc04680ab228a58dc38382768157003c23c8039040200440d6805f006602340ff81e307d2181c05b95ad0426584400781e301aa022c004403384060b544f983b70fca003c01986110c0e0dd4121408d801e18440f183e90c0e06942f68641057218b4ba9405f801e1844101820105aa11e41f4824b0c0e069410a87052b5a02ec2af91ab016e5d0416240118022044c0078611007208040ff81e307d2181c316855f2c22169a008c00f011a00e40ff81e302ea080416a83e9049600448748009027a02ac02f86c1019d0046046803904020fa411182150f3a1c14ad6867501920354372864b00225af2067d121025902ae14c89d31329023601c820107d2087c10982210e0a56b418d913100bf464402a4039801e0fa4303841f001e017c3088039027e02ac0f1808d255e469493a876d019e003c5c8805e811b067c01c813f011a03fc084c6d50322062471d40ff801e017c30885a7007204fc067c78b02750236007805f03c6033a044d4d9001d017e874800f03c6011401c813f00be0022034c1530089017e03482ea8073003c1f486070072107a01dc03b2af638ea01dc18d030e3bea01cc00f0c0e00e40f180ab05aa04fc1f490e90376189c94c80090f2e08f414280fe8073003c0f180ab05aa04fc1f48607011a1b042a0823d001200cc0dd80c9050a00e447088e90aea12bc01d86fd298e017c022403b801e078c30381a501120b0c0ba91ef021100e6007813f03c602ac16a86c1047a0fa430381bb050a00cc00481a5007600e416191ef01fe042630885ec81ff01140ba805e807300e492a405f82a63ca4798871f1e6500ee00781e30d8208f41f4860703760a1400485db0212033c311862d008a05d43c6805f000e03fc0a981ab1e520ca401d871f1eb906ae71c8e2f0e3e38da0cfc00f03c6083a09fc2d5027d062e8758a5682ab3cac2c78fac827f003c1f4824b0c0e06ec9d982bf081a003c0aa83e90c0e06ec9d982c302de0554055813f008a3b84514416f80f64e5a0aac00f015604fc0f186070c22055402582b90b4a1a2c94c4155801e0fa4a6c413f801e078c1f4860717ce541a09dc2d5048104b62d4811f85d6011208cc5911e8d02be0c5801280ab132402a408b811602ba089d0e7001d03fe343832881fb03f4240805481fb465426440ef8c5e003a06cc7970279030636882da809300549ba40118022012418d80da81671a4c02240af9c56062415340aba1d200da045c08b03220a9a03ec677018101ce16a95fa80e30a1c015909a80c70bbc163821d1cc9014e0298dd9050e2f92029c2ef05062fa2026c0130bfe003c00c804d189a014c55e83dd0fe9014e007804d0fae189c295951f008a31340d58013070651c4a5182cb07920f8460a927d151a14f402984d10012544c3a0806280a70374375853d033e0f4c0f582ea809b0064026805315422adc0e6801280a7013400787d700a6018c1bc9573182a3fca029c04d0356051c09d800f0fae528c1f08c150dd63c92026c13f001e00643eb8013156e0f7436c804d02320022026c00f2a9e54fc55e84052dae2a4200ecab701b22a8200cc00f0fae0074a598013009a014c00c8071001100660be801880a7003ca4185db0c060e3c03e937e8033003c301832d0bfe06ac1fc8151053e2abcba8812d043201143a0875d2216006418a401d80a60134570800f0fae004c03983df071e10bc20283dd003901ce0298aa907aa0134570800f0fae004c2ff81ab2dae1b642978a991b1a0024a4488fd11fe4a2c0318a8701ba55cc42587ed0596030c138405380a6003c3eb806700e31b041bd4067a96a003a031c39b001e4a2c3eb87a10f3608d40d181a103d608e4953948f182a1bac1ec405389da0022026c1ad008a0fe424980130bfe013400497511842208440a8c5f2d1a29f2026c4930356018c02683f9080e003c30980132516551ca4183e115522a1c60a82e101861fec002404d835a01140af83f9001e004c2a780fd00124a2c3bf80048027013455380131582014c2498ada80a7013455380131582044c53883df001e0e3c3eb948d085e0b2c202926d152e14aca9d86f7120e19f447b86af2bb1004e0298a71127a004c04796fe80270134553807100a629c449e8067156a004c004839503b22a141e7937d0c025854409802e80cf01c40298a71079e0fcc0268aa706fa0a0420d82cb00e6019c0b78803152d01ce0298a71079e0fcc038804d154e0a0420d82cb06fa2a14b759159039101c60078adb09fa2b6c55a805314e20134553893d001e06b4022842302be2a141ad837304a62a5c1b3810f268e059a029c05304da2b6a029c04d154e0f440079551001223c455a82e706fa014c88293d32c2610240774053809a2a9c007955100120f444788ab518b62b542fc837d05ce0fcc208887111ea106c3d6874107ee) (ReplayFast.packedGroup 6 0x374092c00f15861d2436d81ee81bb01bc0888a81150e2a3420080b51425031e1ce8097000602c4051809d0392064c1a5810b045204fc13c8557049a00e6108911b0f3900660e480f70526025c05c809d073a06b400180b1014605f41a382ed065e0674361827926ca01b42ab814b042211ac17a879d22ba51e401c821b0032010e15287190e2a42aa01cc04304de00e483b8f67240640b2021d02b215a41d4b858f64807309bc3889079205e480c7b44019a0a24134388904e8007037400181570146006401c83550392025c05181e9035a042c0368127073a14ac21e809d28f246a423f879d0c8a18e4063875b08520494018817706ea010c2cd819d02c208ec165812f151a108c53c412f85fe10fa063c1c9021613dc320803103520dd42ae859b04a20674b5e88410d42031a06ec019007207a40d6815702160e74051843d012e0274088864f025e0344071842904421b4412883c908fe05a406e907482d301bc29580b515622b241a68335296102d6088800f06d229fa037c233022201bc53e4003812e055c051803903d2042c036812709be0e7404e8003022208cc327812f01a200c421480a70b965af4b61825108fe41a48058eb7211202d44ba830500df003c5514003812e055c05180390392042c0368127027e0e7404e817d03f20674037816928f246a40b0800282d3420c2d490490e3e1c641e28c03210d05860e4879d04ea0c7c0a5406f839204fc10d822700061e14a3c908920d2420c7ac901f20160c1437d400380da07242c485a904ea474423f814b0d060bd40018f5b204642640b4906c800709f4001906f20e2406c7a9806f0dea0a8a001c16100063cf40b48ffe82c3409c8508f5f0df2480a001c00306720cec7a3400386e2218442f91bb101a077c0008003240205847a341f982ae028c01c81c900da027432983750b360d520abc157003107a605180ab06bd049e0e48557061e049c1b0416980de48020abc0a30a8900e611b841d044600e414993bd02d23e340ab800682d31e2c7eb41578b121d7419c869503f220ec45587690e5607a43c88fd280731afc35c8169046a0814111822f0032028c04b809d039216240ab812b0f161e4401c80070c8200c40d482790aba015c12b828b04aa279c7c68f7904163f4a145cbd30aba028c383854484af3dd47c3820b1f49055e00c80a30067086408585448033028c2c4803305720634170801906ee08bc11b82230f161e44057909320d63dec810820b2121006605182b900660b8405780a3039204ec019818d040200641558235045e3dec3358fdb1f3a10b43c895aa80cb01941aa40dd85fe41a2061c0ab0f3d02d605a90830cce42ba05ac65d0cb64222032c78b0b51010e5648a6d1562547454040198146137c07d80510b1205f40218019046a089c7bd806504ae055c41788a703e1019653984df01ba2a1c061838880330144051804314e6137c07d8033003203745438065018608bc1c44019814610f455b805114e600cc00c828b016a599a00cc22b045e0784554835d06d20064561435d85fe41ea05ac0b500a229cc019835d05122aa41f089931585031e20780c6862f06ec18b8053002e1aea1bcc21718ea2b221bac10b035244fa134c531002506f61e7877a83330b2c0d682d300fb43e405e83f32a022a3404f8267157a1a345574033840200cc114837500fa03340c982bf039216940cc810b056e09a423f407d831a1e2c16782bf0392168c04282bf039206343c596710b4500ce0c680330f2208040de8229021601f41bbc22901460aaa019c033073a08a4085832703c21baa019c1bd0392063415f80330f164ef42d14033840208a408581bd00fa0aac0de839d033a08a4085820100fa130c2d0879d006655c21bac05923890d7606e80b521e10d6e0e4857683db0cb42ab8193062d003e0f6800e83af075c0074353a732003a13cc279001d0aae155800e86970d740074325864a003a1a3c347001d0cbe1a9800e86170c2c007432da98e003a191c377001d0c864dd800e86370e1400743178642003a18ac323001d0c3e9ca800e860f0dfc0074301aa82003a043c087001d07ae0f5800e836b06d400741d583aa003a0f9c1f3001d0bb6183800e85cf461c00742e1a71a003a16dc7bf001d098e131800e83d307a400740e581ca003a028c051001d0b5e180800e859f0b3c00742c58eca003a0e7c1cf001d0b06626800e84bb097400742bf85da003a15cc2d7001d03ae075800e82cf059c00742afaaa6003a153c5c9001d0a76abc800e85330c5c0074295862a003a006c00d001d00a6014800e850b32640074281940e003a13bc4fd001d09c65c6800e84a726bc00742479716003a121cc7d001d0906470800e847b5d5c0074233aaa2003a114d299001d08867a4800e843352040074215aa3e003a109d47d001d083ea59800e840b4a2c0074203a3c2003a100d29b001d078e935800e83b349b400741cd886a003a0e4c611001d06ee301800e8357184c007419f8a82003a0c8c7d1001d0636313800e827f188c007413b8c42003a096c61f001d04ae30e800e8227186c007410b8c0a003a07fc0ff1f960abc7df40ff858e08747de40fd9f960a0c7e640cf858e0b7c7ec40c9879e450a05dc0bb0e361c8c1778e8281770ebc05d9033217a4c9c73b40bb8e320a1c73d40b7801e)))) (q (q (ReplayFast.packedGroup 6 0xfc026878b015e0a3a026c2ed020a011201fc03f031a013425b806580860112026c03f008a4d8c021cfd70b1e3ce201fc003043211bc23b4031821604ea002c205007e0e5c05581d9000a073418084930582279c11a810b0f420364b68831301460f12002c205000a0b640cd4005840a0b640ec80ab008600fc1028117072e01340328e3301ee0eb411a80a3012e027400280b70436029c3d093630a8a0ffc0b1875d0e8200c43dd935f120e140c47b8391223a1552032c065009b03e40558043007e011408b8a79009a090c07b83b526c6049a032c04301f202ac01f8045022e055c026824326c6039201fc39b015602fc01f804300c902fe1cd80be807f059401f80ab07361e6c0d181a103d64d941c5403f840a00fc08083810346068405581eb0569040601f8043022e02ac1cd8787047a068c0d0810102aa5b640bd403f83b219c425d80ab000a0b6401f82470df20e7a0b2c165096a07620b2c69d00865cac2de4043808602ac01981d882ab02ac0e54043836a010c1cd81548087010c01c839702ca02ac3d0831303d10596001846f039206ec2ab821526a20cb40c9928680870e6c02181a1034607640f5854482af29e453585552a5105560ec8545045a02fe0d181eb0341014e02980be82973cac0aa8591277a24842718006828b100c97c401f819a007c030411d8c8a0bf40fa4119a49e046207ecec9031e3b9a07dc63f14d901963cf87a12942019402a40cf819e03f2057c04f015e042c114804503ae0bec7e580cf0b1a0d4c00340af809e03ec23486390402047402282bf062a02bc5138cd2820b0bec1d840db8d32036c10140e5810606e205bc433043602da06cc6d9002502de40094a280af01342aa403f842600fc09f402b9c8e0b940158fce808310ec11c402d80b204144799720805700ac016844707c500ae0168041043a00ac73c4041808201b48db80152e8a072434e9401005a111c679852b025615143c881cf00ae052c3cb80ab060e17b405b812501b23c2c2b78a5c816f43a40458a4f14ae5564531404180f25d12016c0e50082059405b814502d246a481b810b19e60bbc85d84f502ae3fc40168e57008a16447b9402d8d2a33cc2c481c90bda166c7b98343005a20ec40788ab13b23aac7919365219d05a60a280e5008205946799745236e0054932830709ea08020a2c041212e1a74a008f5d2e8a16248d4902501ca042c0b28cf300ae16647f883030e5642743c8909e80af07240fa84d70d7e015a072c04102ca02dc67980e50a8a0bbc84740e5861207240a280e5002e00548d884730c7211942bb82d682cb37bc6d586710309052e0d0878f0f2e0c8a05bc0411cd63a04338869d016e231423440b78ce22fbc6799745236e0054235830709ea02da020ccf3050e39ac5f782831cf2010474493651c4a059408584f502ae46a47f88e59029616240e485ed0b360cc471c41658cf60e842348017002a0c24239835a80830a0c73c8bef19e601047f881618016055c35394a1028a46c400a80e482af042c27a842480830a0c73c8bef19e61cac020810b09ea46a472c814b0b1207242f6859b01ba38e20a5c0451cae164471c404197de33cc8de8e5105c6158c0208e25061207240a2c36b23e104be09790bf050e39f2097c28305de3a12093c0831de104962ab972081ff03fc73a82c71cfd03fe17782e5215103763958302818f0b7c674407180e20e9205fce4505ca3f32058c64d2431018e2a28063056e11fc031873101fd018e15b80b1028a51d42a280cd00c61e2c23d9401059d02c63cb854500c2033405896f281730ac4143802b1f81014e14382f880933f9c1438e48803f007c02491b6803f02e4184806d0aae07240dd80530bda007c2348805002a0c5a05cd1e308ca03ec2338639118a0182031c063084d02c610083090489029ea51840321e901969b281a2807f042c2324039800611bc0e4810b001a00e42ab8459065a094c03680b0807301e4055803f000611bc03c803900c900fe03c803f02ca01dc0c98051040603442a240798066063201fc00308de00e41aa8223032e16243c58791000e00fc11a822f04ae10aa01fc1c9000611bc01c83550f16168c15f854503261e444ef8197029e5aa40d686bf045e1ae41938057007e1bc494e86a8807f27bc2dd8ac280730e7407d810b039208a427a806d0c82013c01c8097006100e6001843d088e013c10880fb29ee11aca0d911b021608a409084f500da01e401c82df000611bc05883210a9a0674087875d0216072432b81ad22ba00fc0a5811100de029c5438a81016b29fc05a8332814f0494037403f814e000c23783210a9a16240be82330872492c9af80f705263df47f28ea31e623fa47d88fe7038e09ac0ee803f0d1e1b145328829105e0e9c1ee87dd0a2a229c19a80bf03e102c60e486530b3a0dd201cc04f007101e607d80438216072400cc0ab027d000e0e48003021604fc05580188007000c051809d08d2119c1b281ec8033000c0518097016201e4108839d0032010a03cc201042a155c2a284f5054d010e00180a3087a025c04e81c901f611aca0d810b0c7208a409084f500da19040188177113a0b7403c4019873a06b404b80030162111c051843d013a072405c80c705da0cbc0ce80190d8609e4087936504be01bc2a6821108d61e748ae94790086) (q (ReplayFast.packedGroup 6 0x44c020c1c901e900ce0778269005b0d440e48045000e16340e480451f96044c64a4021839217443268cab269a009c06d400b805a07240108009033e03dc00a81c900165d143cf402d831a00860d58a6303920114089802d14ae0f4402080330042307c02497448043072402281ab14c6044c52b802d07a20104019804f000e0ca4010808102d64502010c1c9008a06ac531811314ae00b41e880410066021c0278009009209149ab9363004101060e488b10081013e08981ab0eba1e2c072814d180602a2024c02d0012067c0d58a630392011452b83d1008200cc8a080870012067c0d582cb05862644360814c808306ac53183f50392053c0ba933f10e2115420d40339452334c3ae878b21d61c8c103402d83560efa015c57d0b06156c053962c804b12ec8f1401f8082355a00dc39d0012006c1348045003e1b7c011c78d000e1644797401f802a09a400d8045003e026c118816f232a0adc0df401f87621e34307401b802a006c0da826880370054192801b013a063200dc0150392025c79c81271cfe061c004401795320b445614015802e00541ce801b009e029403b830b008a28a43c680f68037016400a8354802f005402c8052802b016400a801726c602e200bc01b002a0e4c1ce801700b20aec00f81cf1cae4d5c8d9806d0046044c08081430306012200fc545002d006e00a8399070e0e741b389fb26c611ec9ab87550c72190c03982cb008a1b9c01582eb078e0fb41e884530fe62bba00bc39d00b2005c06680151912006c00f83c703b6011472b93572942008601086d10a120bec52b80bb29d9008617d8539025e16441438f6c803f005408f401b80b2007c00bd363002b01641ce8015002e006c11882bb00f65384173818d00c6053200dc01500b2007c00a80c6802f0ae400ac38707260e740d680590a8a00cc3c6879300da006c010802d002a13dc13a8085017208c41a2868a802b01640d6839d070e00cc3c6806d072615143c9801b002a008401681472352072408e805b13221c1c10480b904621a2c00b80f3004a277c1b18a9880b701640d6839d070e00cc3c6806d072615143c9801b004200b4085851309a602e2016c5450216072415d85010a0613d40f9864105aa03e402d808500590126342804880b703e415d8171005b0124016868480430e741c9854500661e343c9806d00360e1c0108085236218e402d8065255e11aa032c0590171016e010808523a201641cc839d00660e4c2a2878d0f2601b400d801500b6051c085852b035a08c415d822b09a6144c267806501c627344ef8b57051a2d1a032c36317a65a5a010c059073a00cc1c985450f1a1e4c036801b002a016c0a381c9004202b202dc1e704a20362010c545073a0e6401082bb09a64f2a010c18300560f1c1d9939f07d900561ce83930a8a00cc3c6879300da006c085839906ce43a402d8021002a01ec042863511e602240c1850507920f1c1d9802b29fa0fb202dc03300da15140e4839d020243a41c9878d0f26006c1c391b104a2016c056855f01a24f2a02dc54503920694085859b04f213e495788f88037042c0e48557052a1db41ba801b176500b60e485a7052a00b40c14059873a1e5c02c879700f101661c381750045012e1ab86e880831084106403b824a0c8201ac023096e0632011c041007600d401180030012042c09f810703924d8a020c03b031a00d40118f39008208c4115821f02fa041c4f3807b29c23fb47ca8fa91f0a3fdc14d8ea8808305f401d818d006a008c01f804b0d16041a01fc0411e7100ee0118f39007600fc11b80419f760604788403f80464ef401a8023000608d411b803e8077008c053803b046e08d4025818d0d1600d401fc433020900ee01182371e7206247dd4035804600fc01182bb041e042c09f81c900c9008e01180ff059a00d401d90c105de3a1a01dc287050639fa01ad74503920a04096810b23c5008e011803500760e3414382e5216100ee01d807100da058201dcbfd050e37f201ac02300e23ce401d8591008a07242d492bf0482079c090802b006a446c00a91a923a201041a48e8680830a1c8088ec120721994135825a806b00ec2c8803480773a4414390d6806b46a401a82872072037486a40359d1e02bc72d4023806a11bc15a802300760164932832d023d008e01a846f056a01b479c82e50b1e2ff402281c90b520cb43c7878724ca0c7474780411c52048c0118074806b3ce401a812b1cea0ad40c3805900b63c7c8078155008a04e40e94157800a076a09cce75030e04e20aacf390b5204e63c38023216d04ae01a8015237100d609592651e7200d41968064806b4dd433881e324ca140427a94110d5e14ac03693eb280a5d140e781c903fa155c183815b2eee1df45fe8c691aaa30d446f8337006a1bc455e8d490cf904ae2a282b502160864ba241278392098a082c3bd076610da080c1a50a06088410183e7079a089207bc3c100890396165818b14c50066085801881b311fc05c40c7821608a205fc38f027102de1b78412815f164406e40a78326000a051c15f1561027600181a10392025e15f80ac809b5afc001c0a3009a11bc0019362809b01342a28039008a00fc04b878b1451025e026854500720114514839d033a00fc026854500720114095811300da0d5410380c709ea17b41e6952e809b) (ReplayFast.packedGroup 6 0x962018c045006200cc08b82e914e500ce1748a5c80630114012961f121a2094b99402f8106587c37a890b0fd614a2016ca7303ca0322012c005004a01140178ac9125a085c881950102ba054c073890714ae23dc08b885314d90096085802d004a00140178015159200c437a852b087a5404483890b10a200cc8748a810efa0f6c36d81a70fe2240c54980e305965b1a019c81514ae29b46298299158500c60008030805f09dc012c005004900b60cf8228804b0094564802782160232012c025000f001c10b4025800a2ac437a8a5707f61ee4486882523f9008e13b809f14f100861f883c6803f00e409a401b819610f200cc11b055d005620083f31591002e07d8012800b0e6400080ab042602acb248001003200140558263053a015a002c01b0186005400f81570016001419595cb01f2066c07e401582ae005400fc0010156006c06187a10032055c005829d000a051cb0e831f0a1a49bc11f80a1000207ac055829d000a02cc01a803a80371b0400cc06700020062005c00101560014005877d01861e6c35f801b0012098c05f813303fa1cd43ad401b800202ac005877d018645d40fe801b0156002c3be80c3046a088c0a2401b80020014055829d001602fc1ac400b8016055c05580b2802b02ac01f400b815600144588277002a00144588157008a000407c80ab053a066c005401585b207fc1dd400b8156000400a8589000a1a4c326817501c20e0c07e833d0162002c1318056802b0004109400b88620b642f540018392011400a8113000200140e4800b02ea055c1c18040801700040ab8153001500560ec8000801702ac79c4001801606ac00082bd076a070c124819b055a2a7a000c00107e60922000c2490036002c00a801f039200040d580450ba2176c6058aaf013e254455e401f8392000408b81ab001601142f085df15c217ec354912d157a36941b9882106ce205447b802e8037002c0d58a8d06f2053c0268000802b07240008117035629e4005c4010542000420081c1000f053c026400380060682000c1c90ba2176c00f80010046001c00a800b010a05cc02e9279232a149c2c091990c72190c257807e8017007c0008023000e00840058027002a131c00d4021839217442ed8921004215f43c98034800f008c000801f010e002c0e485dd0ba2176c0129363124212dc6ff857d0afe4dfc3218cab000e0c6c12e85072c0a09fc11d40078392001a012c0230002007c00581c90816072401287a10f3a044ca5084c704d204c2012c13d0af6033408981088047000400f800b039217442ed869d277a5d1425891950afa02143ca808a804307249c94001803e0084000802300420004012801f00160724016817902fe58748ca91970d6e1e72016c3930041009e0898194804b072400f80eb025205cc00580230726022a011c1c926c64ef449084b709c621a2000c021003e002c0e4800101d604a418c817301164d8c25b807b022a001e13480691e5d0006010801f010e002c0e48045000219340ba808502e6120c72b95d301c209ec8ca81790752190c35b84b728720c3411395fd0299000600081830632022a000c2f5010e07249b193bd124212dc2718dff031a001c341879306524a4c0a5831f10321f84766865f290a232c46491bb0e1a077c00080470231008600f800b0392008401281470046060c9499363096e1e4c0c640238042007c0e4808500450096010800b0ba2009434c81b7004e05e40c180150f26090c0274027804a02241d683a90ba206dc34c8021003e021c0e49363277a05bc25b93b3031a0b2416e851e804b008400f81c90c6a008e8ca86450c721d6a010c01f001607240228021004a18d493c9195272e465c8d986390c861adc3ce8799178e044c00d85330b56001c17980230e2e0ca2012c01f001607242e885db011206dc1d58025030604349b193bd124212dc03d80d109c6006c3ce4025803e07240124021803e002c0e48147004200960ba8483134e395a010c1c903064a4c9b193bd02de12dc11880a8803f00840e48045004a00840e48045003e017c0c6401f805a008400581c9008a06ac019818d1452334c3c6878b2526081c069801f0292040c38b82f1048e313c770401f806606340e48045004228a43c58061005a1e34005929301a6334c134809b022a206401387e1020633dc06b82851806007a019c021039201140c68a290f16033a016c0210392011401685db1452334c0c687850f1609a4af980ce805b00840e48045004b044c0214021839205d4010852b005a044c020800a8043009401081c90c9a002c0c6804900a61d5c948803280a7072402285db05b632ac14882692be60baa024c1c90ba2176cae982b2804b00840e4864d001603840128033839205d44588387068200cc024818f0a363b4a024c51b1d8d00ce783818f1f5d00960e481750226002c1c38040804300cc024802500a6067c0104053806601240e480250d82130c0ba83871956193400585d111f244c40fb818f1e0e3c2438e8f0a804b00cc02481c902ea193402983fd0226067c01297370f320d443d04053806601240e4864d001617442628113033e23e4027869924ea574c020404f83921b5a024c1c90c9a02c41c5926500a500ce0e48033023e002a019c1c90bb600cc6559199004100ce0778269039205d400580330522))) (q (ReplayFast.packedGroup 5 0x4c00895a3103a24046f140118006004c2fb801107a2378c47a890121f21fbc00f8a6b07de0db431b8297082e29a453282d114ce04dc188401f84ee003200dc0030026378c48087ef07a234a4a31894914ca29ac01b8a66802309b400880030552004a008c0030026378c48087ef0022006c16982d1151a2a7c01b899b1579006e0018265002500462088014801b587c53c400794d200445474003804e0034012961f121a209420880150006001c0e180e701da085c48787ef04c2241c00d83cf13020cfa00dc0010216009409d8a4d14ca11b40a889590079001e003800d800600942088a79001a2abc00a8a79018a0da40118abc801b0094208801505ee00d45464003804a104400a800d003e00940018d9d151a0b4c00d8a6300d6316c55e401f8006006c5318025155e007c16982d1151a004454f401f800200940018415016e21c4022910523fa070455e814f0efa4afa006c003004a00346538261003e00440cd804106de0f0a00fc3a303aa29f2006cca7003600c4006401b812a045a006c001004a10441d98a4f001a1b6c0104003804a00bc019802d0006010c01c801b14ba294c2e1961e8037009420880510132007c037801b150e043c05a40398086009401d80390746587c37a82612286241c5438a6506ce205401f4043804a00c401d8039004a587c48388f7008629cc65f8a688087587c48787ef120e205437a83cf019207441b3803f15322aa4b42868d156d00fe2fd81af021e4b5c10b403b94ba293406f8a5280630444008943d2205000e01680330062000c08880d522060c44a1e4003806600b400180071499000e0188025079e0004085813b004a1bd410b9143029e0d9c001803a806300941308a4f123a440c10b82332c3e03b40738a65067e241a016c02500660fd40be802d008e010c1e88441007e0fdc0184047804a00b41d18033008e326c53e4047804a09840194043805a00cc012841100862f4c9cf4043805a0094019802f02da0f4401fd61f121e1fbc130946314fd00b601f90e900590106385914307962a3a01fc033007e066c0c4929c807f0004012836d06de042c09d803d90825a14550402d80020034012803303f600b201dc025082221041f5914080672b840128411002a00cc0d88a8c80672b840198a79004a1aa401ac3e512b6024c0478a9f2dfe092c16a81e106ce030414440338222298c06a80250f7a2abc1888093153d00c65288a7b1532012c533402f800200340178ae105d20112017c0450dea0bec04180252c3e242c3f5852509aa173401789070822005426f8031079e26041e7961f120e20540768261042e5c740d78159007a) (q (ReplayFast.packedGroup 4 0x43e447e89a329a5002600380010006004c653829f14d900060038005159206441388005000e000454981ad008a09dc0018013014651ea000c0010006004c00280070db229b400481ad008a0644206802902ce092c35f800b017a00340e280e907ca2a8c0078ac303760b1400c854508ba00ac02a400f8bfe2f5427f400d85aa0022005c1ad008a001400380030026134413483dd0db217fc278940d112a15342a7881d158606cc00c810f05b500260c8800504e2000c009800715021b74536800b0bfe13c444888fd2e5d001e00180070012004c00682330122003c1368c1507a21f7c546400d8006004c0088de30bfa23fc00681ad008a0b04ab28a72801b000c00980111bc623d487c800c8023000c0098141037a56a41b3800300261b646f18bd711ea44140088da503320112008c00300261b645eb80bd1bc623d414f81bd05a20b2cad4836704e60fcc011807d152229fc0c882af04ce03c400e40078006004c36c8de312021fbc0038bc3031e56a2003c01b00220f4400180131bc623d488289010fde005c00180131bc624043f788f5220a17f42088949003e008413b801512b25d2c0038a7c8043000c0098de312021fbc1e89463069e2a8200fd5d52e66011200bc41114e60fccb99877b12b2518c0228017155205b455b40118006) (ReplayFast.packedGroup 1 0xa001c0048aa300021bd400180130db217f41eb8d3e8013001c00080030026002456185f70db20a7c53683e7044202f4127888f1122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37273 : (runProg 6 (evenMask 217) (s37273,get4 s37273 0) p37273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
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
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z7498,(R u1 Z3 1)⟩,⟨(R u84 Z968 84),Z4479,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6030,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6676,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z127 65),Z3633,Z7733,(R u65 Z127 65)⟩,⟨Z1138,(R (R Z4802 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1815,Z6192,Z1815,Z1815⟩,⟨Z2574,Z6869,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1318,Z4984,Z1318,Z1318⟩,⟨Z1962,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1962,Z1962⟩,⟨Z2828,(R (R Z7191 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z568,Z4096,Z568,Z568⟩,⟨Z1445,Z5588,Z1445,Z1445⟩,⟨(R Z2185 u108 108),Z6498,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R (R Z7407 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3462,Z7589,(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z4553,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1637,Z6070,Z1637,Z1637⟩,⟨(R (R Z2483 u80 80) u108 108),Z6748,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3716,Z7764,(R u84 Z183 84)⟩,⟨Z1161,(R (R Z4826 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u44 Z1832 44),(R (R Z6236 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,(R (R Z3991 u8 8) u72 72),Z483,Z483⟩,⟨Z1354,Z5096,Z1354,Z1354⟩,⟨(R u39 Z1993 39),Z6388,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u56 Z2856 56),(R Z7271 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4155,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5679,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z6538,Z2235,Z2235⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7429 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,Z7633,(R u1 Z42 1)⟩,⟨(R u84 Z1040 84),Z4671,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,Z3765,(R Z7807 u64 64),Z256⟩,⟨Z1196,(R (R Z4850 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1863,Z6272,Z1863,Z1863⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7026 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z505,(R (R Z4015 u8 8) u72 72),Z505,Z505⟩,⟨Z1377,Z5442,Z1377,Z1377⟩,⟨Z2067,Z6426,Z2067,Z2067⟩,⟨Z2946,Z7318,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4336,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1496 93),Z5958,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2260 44),Z6578,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3245,(R (R Z7447 u16 16) u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,Z7678,(R u1 Z89 1)⟩,⟨Z1105,(R (R Z4746 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1755,Z6154,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6835,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3843,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1931,(R (R Z6306 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2770,Z7091,Z2770,Z2770⟩⟩,⟨⟨Z536,Z4050,Z536,Z536⟩,⟨Z1410,Z5520,Z1410,Z1410⟩,⟨Z2133,Z6458,Z2133,Z2133⟩,⟨Z3017,(R Z7361 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u84 Z920 84),Z4422,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1528 93),Z5994,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6616,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R (R Z7466 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3410,(R Z7521 u64 64),(R u1 Z11 1)⟩,⟨(R u84 Z972 84),Z4510,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1590 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6692,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z139,Z3644,Z7738,Z139⟩,⟨Z1143,(R (R Z4807 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u44 Z1820 44),Z6202,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2578 49),Z6875,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1325,Z5003,Z1325,Z1325⟩,⟨Z1969,Z6354,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7196 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z575 44),Z4119,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1449 124),Z5599,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,⟨(R u124 Z3082 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7596 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z1028 84),Z4568,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1650,Z6084,Z1650,Z1650⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6763 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R Z7775 u64 64),(R u1 Z195 1)⟩,⟨Z1170,(R (R Z4831 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u44 Z1836 44),Z6244,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2616 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,(R (R Z3998 u8 8) u72 72),Z491,Z491⟩,⟨Z1358,Z5148,Z1358,Z1358⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6398 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7295 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4167,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5711,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2239 u108 108),Z6550,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7643,(R u65 Z62 65)⟩,⟨Z1065,Z4692,Z1065,Z1065⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3793,(R Z7814 u64 64),Z281⟩,⟨Z1200,(R (R Z4858 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z1868 u108 108),Z6282,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),Z7049,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z509,(R (R Z4024 u8 8) u72 72),Z509,Z509⟩,⟨Z1383,Z5458,Z1383,Z1383⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6434,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2965 62),Z7323,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4370,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z5968,Z1500,Z1500⟩,⟨(R (R u44 Z2267 44) u60 60),Z6586,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3259,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,Z7688,(R u1 Z99 1)⟩,⟨Z1111,(R (R Z4755 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1761,(R Z6166 u64 64),Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3854,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1286 93),Z4906,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1942,(R (R Z6314 u16 16) u80 80),Z1942,Z1942⟩,⟨(R Z2783 u120 120),Z7128,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z547,Z4063,Z547,Z547⟩,⟨Z1414,Z5525,Z1414,Z1414⟩,⟨(R u44 Z2150 44),Z6470,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3023 u60 60),Z7366,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u84 Z924 84),Z4431,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1534 93),Z6006,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),(R Z6626 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z7476 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R Z7556 u64 64),(R u1 Z16 1)⟩,⟨(R u84 Z1016 84),Z4515,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨(R u109 Z2409 109),(R Z6700 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3675,Z7745,(R Z165 u20 20)⟩,⟨Z1147,(R (R Z4814 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1824,Z6216,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R Z6883 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z460,(R (R Z3973 u8 8) u72 72),Z460,Z460⟩,⟨Z1341,Z5022,Z1341,Z1341⟩,⟨Z1974,Z6362,Z1974,Z1974⟩,⟨(R u56 Z2841 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u44 Z585 44),Z4136,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1453 84),Z5611,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u44 Z2199 44),Z6522,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3089 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7604 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z1032 84),Z4595,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1656 u80 80),Z6092,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2497 49),Z6768,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3739,(R Z7786 u64 64),(R Z218 u13 13)⟩,⟨Z1174,(R (R Z4838 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1847,Z6252,Z1847,Z1847⟩,⟨(R u56 Z2634 56),Z6977,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z497,(R (R Z4007 u8 8) u72 72),Z497,Z497⟩,⟨Z1363,Z5420,Z1363,Z1363⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6406,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2916 u61 61),(R (R Z7301 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4314,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1488 93),Z5732,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2244 44),Z6558,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7438 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z7656,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R Z4737 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,Z6128,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6801,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z291,Z3800,(R Z7836 u64 64),Z291⟩,⟨(R u56 Z1210 56),(R (R Z4863 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6290 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2734,(R (R Z7070 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4028 u8 8) u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1396,Z5472,Z1396,Z1396⟩,⟨(R u45 Z2090 45),Z6442,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2982,(R Z7342 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4382,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5976,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2313 109),Z6594,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),(R (R Z7457 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7695,(R u1 Z103 1)⟩,⟨Z1118,(R (R Z4759 u8 8) u72 72),Z1118,Z1118⟩,⟨(R u39 Z1770 39),(R (R Z6176 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),Z6850,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3866,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1299 93),Z4955,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,(R (R Z6328 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2787,Z7141,Z2787,Z2787⟩⟩,⟨⟨(R Z559 u79 79),Z4078,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5533,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2161,Z6478,Z2161,Z2161⟩,⟨(R u124 Z3029 124),(R Z7376 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z934,Z4447,Z934,Z934⟩,⟨(R u29 Z1555 29),Z6014,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3341,(R (R Z7481 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R Z7577 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z1020 84),Z4528,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6062,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6708 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z176,Z3684,Z7757,Z176⟩,⟨Z1154,(R (R Z4819 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1828,Z6224,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z6931 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z472,(R (R Z3979 u8 8) u72 72),Z472,Z472⟩,⟨Z1349,Z5089,Z1349,Z1349⟩,⟨(R u39 Z1983 39),Z6378,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2847 56),Z7246,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5653,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2229,(R Z6530 u64 64),Z2229,Z2229⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7424 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R Z7622 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z1036 84),Z4650,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6102,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6774,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R Z7796 u64 64),(R u65 Z233 65)⟩,⟨Z1184,(R (R Z4843 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1854,Z6260,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6993,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z501,(R (R Z4011 u8 8) u72 72),Z501,Z501⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨Z2041,Z6414,Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4326,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),Z5760,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2251 44),(R Z6566 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7442 u16 16) u80 80),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7663,(R u65 Z70 65)⟩,⟨Z1096,(R (R Z4741 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1750,Z6136,Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6813,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3829,(R Z7845 u64 64),(R Z295 u72 72)⟩,⟨(R u84 Z1232 84),(R (R Z4871 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z1906 109),(R (R Z6298 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7078 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4032 u8 8) u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1406,Z5498,Z1406,Z1406⟩,⟨(R u109 Z2115 109),Z6450,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,Z7353,Z2992,Z2992⟩⟩,⟨⟨(R Z904 u20 20),Z4388,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1508 29),Z5986,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7462 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7701,(R u65 Z117 65)⟩,⟨Z1128,(R (R Z4767 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1811,Z6184,Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z6858,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3875,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1311,Z4965,Z1311,Z1311⟩,⟨Z1954,(R (R Z6336 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7177,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4084,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u84 Z1441 84),Z5545,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2180,Z6488,Z2180,Z2180⟩,⟨(R u124 Z3033 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4470,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6022,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6666,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3357,(R (R Z7486 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7499,(R u1 Z5 1)⟩,⟨(R u84 Z969 84),Z4486,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1580 93),Z6034,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3639,Z7735,(R u65 Z128 65)⟩,⟨Z1139,(R (R Z4803 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1817 u103 103),Z6194,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6870,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z4991,Z1321,Z1321⟩,⟨Z1963,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1963,Z1963⟩,⟨Z2831,(R (R Z7192 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u44 Z569 44),Z4098,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1446 124),Z5592,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2186 u108 108),Z6500,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3051,(R (R Z7409 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,Z7591,(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),Z4556,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1641,Z6078,Z1641,Z1641⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6749 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3725,(R Z7767 u64 64),(R u84 Z187 84)⟩,⟨Z1164,(R (R Z4827 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u44 Z1833 44),Z6238,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2613 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,(R (R Z3992 u8 8) u72 72),Z486,Z486⟩,⟨Z1355,Z5101,Z1355,Z1355⟩,⟨(R u39 Z1996 39),Z6390,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2859 56),Z7278,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4156,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z5687,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2236 u108 108),Z6540,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7430 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z7634,(R u1 Z43 1)⟩,⟨(R u84 Z1041 84),Z4672,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6112 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3767,Z7808,Z267⟩,⟨Z1197,(R (R Z4852 u8 8) u72 72),Z1197,Z1197⟩,⟨(R Z1865 u108 108),Z6276,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,(R Z7030 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z506,(R (R Z4016 u8 8) u72 72),Z506,Z506⟩,⟨Z1380,Z5443,Z1380,Z1380⟩,⟨(R (R Z2078 u72 72) u103 103),Z6428,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u62 Z2952 62),Z7320,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4341,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6580,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3246,(R (R Z7448 u16 16) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R Z7681 u64 64),(R u1 Z90 1)⟩,⟨Z1106,(R (R Z4750 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z6838 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R u29 Z1266 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1936,(R (R Z6308 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2779,(R Z7106 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z541,Z4051,Z541,Z541⟩,⟨Z1411,Z5521,Z1411,Z1411⟩,⟨Z2136,Z6460,Z2136,Z2136⟩,⟨Z3018,Z7362,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z921 84),Z4426,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1529 93),Z5996,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z6618,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7522,(R u1 Z12 1)⟩,⟨Z979,Z4511,Z979,Z979⟩,⟨(R u93 Z1592 93),Z6046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2362 109),Z6694,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z141,Z3649,(R Z7740 u64 64),Z141⟩,⟨Z1144,(R (R Z4808 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1821,Z6204,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z6877 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1327,Z5005,Z1327,Z1327⟩,⟨Z1971,Z6356,Z1971,Z1971⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7197 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,⟨(R u84 Z1450 84),Z5601,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2191 44),Z6516,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3083 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,Z7599,(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),Z4572,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1653 u80 80),Z6086,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,Z7782,(R u1 Z200 1)⟩,⟨Z1171,(R (R Z4832 u8 8) u72 72),Z1171,Z1171⟩,⟨Z1837,Z6246,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6958 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,(R (R Z4002 u8 8) u72 72),Z492,Z492⟩,⟨Z1359,Z5156,Z1359,Z1359⟩,⟨Z2030,(R Z6400 u64 64),Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z671,Z4186,Z671,Z671⟩,⟨(R u93 Z1485 93),Z5716,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2240 u108 108),Z6552,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R Z7651 u64 64),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4706,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1729,Z6120,Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3794,(R Z7816 u64 64),Z282⟩,⟨Z1201,(R (R Z4859 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z1869 u108 108),Z6284,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7067 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,(R (R Z4025 u8 8) u72 72),Z510,Z510⟩,⟨Z1386,Z5463,Z1386,Z1386⟩,⟨(R (R Z2082 u72 72) u120 120),Z6436,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2970 u60 60),Z7332,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4374,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6588,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3260,(R (R Z7453 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7689,(R u1 Z100 1)⟩,⟨Z1114,(R (R Z4756 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1762,(R Z6168 u64 64),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6843,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3855,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1287 93),Z4910,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1943,(R (R Z6316 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),Z7131,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z548,Z4066,Z548,Z548⟩,⟨Z1416,Z5526,Z1416,Z1416⟩,⟨(R u44 Z2151 44),Z6472,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3024 u60 60),(R Z7369 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z926,Z4432,Z926,Z926⟩,⟨(R Z1552 u126 126),Z6008,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2326 109),(R Z6628 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,(R (R Z7477 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7560 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),Z4516,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1617,Z6054,Z1617,Z1617⟩,⟨(R u109 Z2411 109),Z6702,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3677,Z7746,(R (R Z166 u8 8) u20 20)⟩,⟨Z1148,(R (R Z4815 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1825,Z6218,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,(R (R Z3974 u8 8) u72 72),Z465,Z465⟩,⟨Z1343,Z5023,Z1343,Z1343⟩,⟨Z1975,Z6364,Z1975,Z1975⟩,⟨(R u56 Z2843 56),Z7216,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z593,Z4138,Z593,Z593⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5616,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2205,Z6524,Z2205,Z2205⟩,⟨(R u124 Z3091 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7606,Z35⟩,⟨(R u84 Z1033 84),Z4596,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1657 u80 80),Z6094,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2499 49),Z6770,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,Z7787,(R u65 Z221 65)⟩,⟨Z1175,(R (R Z4839 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1848,Z6254,Z1848,Z1848⟩,⟨(R u56 Z2640 56),(R Z6981 u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z498,(R (R Z4008 u8 8) u72 72),Z498,Z498⟩,⟨Z1365,Z5424,Z1365,Z1365⟩,⟨(R u39 Z2035 39),Z6408,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2921 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z696 u13 13),Z4316,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1489 93),Z5733,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2246 44),Z6560,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3211,(R (R Z7439 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R Z7659 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z4738 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1736,Z6130,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6803,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3823,(R Z7839 u64 64),Z292⟩,⟨(R u56 Z1216 56),(R (R Z4867 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6292 u64 64),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7071 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4029 u8 8) u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,Z5474,Z1400,Z1400⟩,⟨(R u45 Z2095 45),Z6444,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2986 124),Z7343,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4383,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z5978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z6596,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3297 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7696 u64 64),(R u1 Z104 1)⟩,⟨Z1119,(R (R Z4761 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1789,Z6178,Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6851,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3868,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1304,Z4957,Z1304,Z1304⟩,⟨Z1950,(R (R Z6330 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u56 Z2794 56),(R Z7166 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4079,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5535,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2170,Z6480,Z2170,Z2170⟩,⟨(R u124 Z3030 124),Z7383,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z936,Z4450,Z936,Z936⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6016,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6660,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3351,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7578,(R u65 Z22 65)⟩,⟨(R u84 Z1021 84),Z4531,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6064,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2469,Z6723,Z2469,Z2469⟩⟩,⟨⟨(R u84 Z177 84),Z3688,(R Z7758 u64 64),(R u84 Z177 84)⟩,⟨Z1155,(R (R Z4820 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u44 Z1829 44),Z6228,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2603 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z475,(R (R Z3980 u8 8) u72 72),Z475,Z475⟩,⟨Z1350,Z5090,Z1350,Z1350⟩,⟨(R u39 Z1984 39),Z6382,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2850 56),(R Z7247 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4148,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z5656,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2230,(R Z6532 u64 64),Z2230,Z2230⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7425 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R Z7626 u64 64),(R u1 Z39 1)⟩,⟨(R u84 Z1037 84),Z4652,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6778 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3762,Z7803,Z244⟩,⟨Z1192,(R (R Z4844 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1856,Z6262,Z1856,Z1856⟩,⟨(R u84 Z2664 84),(R Z7008 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z502,(R (R Z4012 u8 8) u72 72),Z502,Z502⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨(R u56 Z2042 56),Z6416,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2934 113),Z7307,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4328,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5778,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2253 44),(R Z6568 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7673,(R u65 Z71 65)⟩,⟨Z1099,(R (R Z4742 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1751,Z6138,Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R Z6817 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4875 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z1917 109),(R (R Z6300 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z528,(R (R Z4045 u8 8) u72 72),Z528,Z528⟩,⟨Z1407,Z5510,Z1407,Z1407⟩,⟨(R u109 Z2116 109),Z6452,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2997 u126 126),Z7356,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z905 u20 20),Z4402,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5988,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2318 109),Z6608,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R (R Z7463 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7706,(R u65 Z118 65)⟩,⟨Z1133,(R (R Z4799 u8 8) u72 72),Z1133,Z1133⟩,⟨(R Z1812 u103 103),Z6186,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z6859,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3876,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1315,Z4968,Z1315,Z1315⟩,⟨Z1956,(R (R Z6340 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u39 Z2801 39),(R Z7187 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z564 u79 79),Z4086,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1442,Z5550,Z1442,Z1442⟩,⟨Z2182,(R Z6490 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3034 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4474,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1566 29),Z6024,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),Z6668,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7500 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z970 84),Z4490,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1581 93),Z6036,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),(R Z6688 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3641,Z7736,(R u65 Z129 65)⟩,⟨Z1140,(R (R Z4804 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1818,Z6198,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6872,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z4993,Z1322,Z1322⟩,⟨Z1966,Z6350,Z1966,Z1966⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7193 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z573,Z4099,Z573,Z573⟩,⟨(R u84 Z1447 84),Z5597,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2187,Z6502,Z2187,Z2187⟩,⟨(R u124 Z3079 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,Z7592,(R u65 Z27 65)⟩,⟨(R u84 Z1026 84),Z4562,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1643,Z6080,Z1643,Z1643⟩,⟨(R Z2485 u80 80),Z6759,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z189 u72 72),Z3726,Z7770,(R Z189 u72 72)⟩,⟨Z1165,(R (R Z4828 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1834,Z6240,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z488,(R (R Z3994 u8 8) u72 72),Z488,Z488⟩,⟨Z1356,Z5105,Z1356,Z1356⟩,⟨(R (R u39 Z1998 39) u47 47),Z6392,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7286 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4162,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5692,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u108 108),Z6546,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7431 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z7641,(R u1 Z44 1)⟩,⟨Z1042,Z4690,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3769,Z7809,(R Z270 u8 8)⟩,⟨Z1198,(R (R Z4853 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z1866 u108 108),Z6278,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7035 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z507,(R (R Z4022 u8 8) u72 72),Z507,Z507⟩,⟨Z1381,Z5453,Z1381,Z1381⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6430,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2953 62),Z7321,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4350,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1498 93),Z5962,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6582,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3257,(R (R Z7450 u16 16) u80 80),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R Z7686 u64 64),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z4753 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1759,Z6162,Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z6839,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3850,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 Z1267 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1937,(R (R Z6310 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R Z2781 u120 120) u126 126),Z7114,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,⟨Z1412,Z5522,Z1412,Z1412⟩,⟨(R u44 Z2139 44),Z6462,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3020 u60 60),Z7364,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4429,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1531 93),Z5998,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6620,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z7474 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R Z7530 u64 64),(R u1 Z14 1)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨(R u93 Z1594 93),Z6048,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),Z6696,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3651,Z7742,(R (R Z162 u8 8) u20 20)⟩,⟨Z1145,(R (R Z4812 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1822,Z6210,Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R Z6880 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1330,Z5006,Z1330,Z1330⟩,⟨Z1972,Z6358,Z1972,Z1972⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7199 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4130,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1451,Z5602,Z1451,Z1451⟩,⟨(R u44 Z2197 44),Z6518,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3085 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,Z7600,(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),Z4587,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1654,Z6088,Z1654,Z1654⟩,⟨(R u49 Z2494 49),Z6766,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3737,Z7783,(R u1 Z206 1)⟩,⟨Z1172,(R (R Z4833 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u44 Z1838 44),Z6248,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2626,(R Z6970 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z495,(R (R Z4005 u8 8) u72 72),Z495,Z495⟩,⟨Z1360,Z5164,Z1360,Z1360⟩,⟨(R u39 Z2031 39),Z6402,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2902 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4187,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5718,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z6554,Z2241,Z2241⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z7654,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R (R Z4733 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1733,Z6122,Z1733,Z1733⟩,⟨(R u113 Z2516 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z3797,Z7833,Z283⟩,⟨Z1203,(R (R Z4861 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1870 u108 108),Z6286,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,(R (R Z4026 u8 8) u72 72),Z511,Z511⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨Z2083,Z6438,Z2083,Z2083⟩,⟨(R u124 Z2975 124),Z7338,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4378,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),Z6590,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3261,(R (R Z7455 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7691,(R u1 Z101 1)⟩,⟨Z1116,(R (R Z4757 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1763,Z6170,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R Z6847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3857,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1292 93),Z4952,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1945,(R (R Z6318 u16 16) u80 80),Z1945,Z1945⟩,⟨(R Z2785 u126 126),(R Z7136 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z554,Z4070,Z554,Z554⟩,⟨Z1419,Z5531,Z1419,Z1419⟩,⟨(R u44 Z2152 44),Z6474,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3026 124),Z7371,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z927,Z4435,Z927,Z927⟩,⟨Z1553,Z6010,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z6654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7567,(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),Z4519,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1627 u16 16),Z6056,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2420 109),Z6704,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3679,(R Z7747 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1149,(R (R Z4816 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u44 Z1826 44),Z6220,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2590 49),Z6912,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z466,(R (R Z3976 u8 8) u72 72),Z466,Z466⟩,⟨Z1347,Z5028,Z1347,Z1347⟩,⟨Z1976,Z6366,Z1976,Z1976⟩,⟨(R u56 Z2844 56),(R Z7237 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,⟨(R u124 Z1455 124),Z5624,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2209,Z6526,Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7611 u64 64),(R u1 Z36 1)⟩,⟨(R u84 Z1034 84),Z4619,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1658 u80 80),(R Z6098 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2500 49),Z6771,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R Z7793 u64 64),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z4840 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1850,Z6256,Z1850,Z1850⟩,⟨(R (R Z2652 u20 20) u60 60),Z6987,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z499,(R (R Z4009 u8 8) u72 72),Z499,Z499⟩,⟨Z1366,Z5430,Z1366,Z1366⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6410,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4318,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z5737,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2247 44),Z6562,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7440 u16 16) u80 80),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,Z7661,(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R (R Z4739 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1737,Z6132,Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R Z6805 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z293,Z3826,(R Z7841 u64 64),Z293⟩,⟨(R u84 Z1228 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6294 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u62 Z2743 62),(R (R Z7073 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z522,(R (R Z4030 u8 8) u72 72),Z522,Z522⟩,⟨Z1402,Z5488,Z1402,Z1402⟩,⟨Z2107,(R Z6446 u64 64),Z2107,Z2107⟩,⟨(R u124 Z2987 124),Z7345,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4384,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),Z5980,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),(R Z6598 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3300,(R (R Z7459 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7699,(R u65 Z115 65)⟩,⟨Z1121,(R (R Z4762 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1799,Z6180,Z1799,Z1799⟩,⟨(R u113 Z2553 113),(R Z6855 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3873,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,Z4959,Z1307,Z1307⟩,⟨Z1951,(R (R Z6332 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7169 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4082,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5541,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,⟨(R u124 Z3031 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z955,Z4466,Z955,Z955⟩,⟨(R u29 Z1557 29),Z6018,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),Z6662,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R (R Z7484 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R Z7587 u64 64),(R u65 Z23 65)⟩,⟨(R u84 Z1022 84),Z4536,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6066,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2475,(R Z6730 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u84 Z181 84),Z3706,Z7760,(R u84 Z181 84)⟩,⟨Z1158,(R (R Z4821 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1830,(R Z6232 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z476,(R (R Z3989 u8 8) u72 72),Z476,Z476⟩,⟨Z1352,Z5091,Z1352,Z1352⟩,⟨(R u39 Z1987 39),Z6384,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2852 56),Z7249,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4151,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5666,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2231,Z6534,Z2231,Z2231⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7426 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R Z7629 u64 64),(R u1 Z40 1)⟩,⟨(R u84 Z1038 84),Z4654,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6106,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3763,Z7804,Z247⟩,⟨Z1193,(R (R Z4848 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1857,Z6264,Z1857,Z1857⟩,⟨(R u124 Z2668 124),Z7010,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z503,(R (R Z4013 u8 8) u72 72),Z503,Z503⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨(R u56 Z2044 56),Z6418,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2939 113),Z7310,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z722,Z4332,Z722,Z722⟩,⟨(R u93 Z1494 93),Z5954,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2255 44),Z6570,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3242,(R (R Z7444 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z7674,Z87⟩,⟨Z1101,(R (R Z4744 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1752,Z6146,Z1752,Z1752⟩,⟨(R u49 Z2525 49),(R Z6828 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3837,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4883 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z1920 u103 103),(R (R Z6302 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2750 56),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4046 u8 8) u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1408,Z5512,Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z6454,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z7357,Z2999,Z2999⟩⟩,⟨⟨(R Z906 u20 20),Z4418,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5990,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),Z6612,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R (R Z7464 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7726 u64 64),(R u65 Z125 65)⟩,⟨Z1134,(R (R Z4800 u8 8) u72 72),Z1134,Z1134⟩,⟨(R Z1813 u103 103),Z6188,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6861,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z4970,Z1316,Z1316⟩,⟨Z1960,(R (R Z6342 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u39 Z2803 39),(R (R Z7188 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z565,Z4087,Z565,Z565⟩,⟨(R u124 Z1443 124),Z5558,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2183 u108 108),Z6494,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4475,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6026 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6670 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3366,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3401,(R Z7511 u64 64),(R u1 Z9 1)⟩,⟨(R u84 Z971 84),Z4494,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1583 93),Z6038,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2359 109),Z6690,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3642,Z7737,(R u65 Z130 65)⟩,⟨Z1142,(R (R Z4806 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1819,Z6200,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R Z6873 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z4996,Z1323,Z1323⟩,⟨Z1967,Z6352,Z1967,Z1967⟩,⟨(R Z2835 u120 120),(R (R Z7194 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u44 Z574 44),Z4118,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5598,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2188 u108 108),Z6504,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z7595,(R u65 Z28 65)⟩,⟨(R u84 Z1027 84),Z4564,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1647,Z6082,Z1647,Z1647⟩,⟨(R (R Z2486 u80 80) u108 108),Z6760,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z194,Z3729,Z7774,Z194⟩,⟨Z1167,(R (R Z4829 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u44 Z1835 44),Z6242,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2615 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z489,(R (R Z3996 u8 8) u72 72),Z489,Z489⟩,⟨Z1357,Z5108,Z1357,Z1357⟩,⟨(R (R u39 Z2001 39) u47 47),Z6396,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7291 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4166,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5697,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2238 u108 108),Z6548,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7432 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R Z7642 u64 64),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4691,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z6116,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3771,(R Z7811 u64 64),(R Z273 u8 8)⟩,⟨Z1199,(R (R Z4854 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1867,Z6280,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z508,(R (R Z4023 u8 8) u72 72),Z508,Z508⟩,⟨Z1382,Z5457,Z1382,Z1382⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6432,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2964 62),Z7322,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4366,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),Z5964,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6584,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3258,(R (R Z7451 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R Z7687 u64 64),(R u1 Z92 1)⟩,⟨Z1108,(R (R Z4754 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1760,Z6164,Z1760,Z1760⟩,⟨(R u49 Z2530 49),Z6840,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3852,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1281 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,(R (R Z6312 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R Z2782 u120 120) u126 126),Z7124,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z546,Z4062,Z546,Z546⟩,⟨Z1413,Z5523,Z1413,Z1413⟩,⟨Z2145,Z6464,Z2145,Z2145⟩,⟨(R Z3022 u60 60),Z7365,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u84 Z923 84),Z4430,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1532 93),Z6000,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6624,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R (R Z7475 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R Z7538 u64 64),(R u1 Z15 1)⟩,⟨Z988,Z4514,Z988,Z988⟩,⟨(R Z1604 u79 79),Z6050,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2381 u126 126),(R Z6698 u64 64),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3671,Z7743,(R (R Z164 u8 8) u20 20)⟩,⟨Z1146,(R (R Z4813 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u44 Z1823 44),Z6212,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2587 49),(R Z6882 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1332,Z5007,Z1332,Z1332⟩,⟨Z1973,Z6360,Z1973,Z1973⟩,⟨(R Z2839 u103 103),(R (R Z7200 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 Z581 44),Z4134,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1452 124),Z5610,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2198 44),Z6520,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3087 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7601,(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),Z4588,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1655 u80 80),Z6090,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2496 49),Z6767,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3738,Z7784,(R u1 Z213 1)⟩,⟨Z1173,(R (R Z4837 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1845,Z6250,Z1845,Z1845⟩,⟨Z2628,Z6974,Z2628,Z2628⟩⟩,⟨⟨Z496,(R (R Z4006 u8 8) u72 72),Z496,Z496⟩,⟨Z1362,Z5418,Z1362,Z1362⟩,⟨(R u39 Z2032 39),Z6404,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2907 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4188,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5724,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2243 44),Z6556,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7436 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,Z7655,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z4736 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1734,Z6126,Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z6795,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3799,Z7834,Z290⟩,⟨(R u56 Z1205 56),(R (R Z4862 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1871,Z6288,Z1871,Z1871⟩,⟨Z2731,(R (R Z7069 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z512,(R (R Z4027 u8 8) u72 72),Z512,Z512⟩,⟨Z1395,Z5467,Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z6440,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),Z7341,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4381,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5974,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6592,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3263,(R (R Z7456 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7693,(R u1 Z102 1)⟩,⟨Z1117,(R (R Z4758 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1765,(R (R Z6174 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6848,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3861,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1293 93),Z4954,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1947,(R (R Z6326 u16 16) u80 80),Z1947,Z1947⟩,⟨(R (R Z2786 u120 120) u126 126),Z7139,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z558,Z4074,Z558,Z558⟩,⟨Z1425,Z5532,Z1425,Z1425⟩,⟨Z2156,Z6476,Z2156,Z2156⟩,⟨(R u124 Z3028 124),Z7375,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z929,Z4442,Z929,Z929⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z7480 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7576,(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),Z4527,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1628 u64 64),Z6058,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2435,(R Z6706 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z175 84),Z3682,Z7754,(R u84 Z175 84)⟩,⟨Z1151,(R (R Z4817 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u44 Z1827 44),Z6222,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2591 49),Z6927,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z471,(R (R Z3978 u8 8) u72 72),Z471,Z471⟩,⟨Z1348,Z5041,Z1348,Z1348⟩,⟨(R u39 Z1981 39),Z6368,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2846 56),Z7244,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,⟨(R u84 Z1456 84),Z5637,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2215 u47 47),Z6528,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3096 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7618,(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),Z4620,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6100 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6773,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R Z7795 u64 64),(R u65 Z227 65)⟩,⟨Z1183,(R (R Z4842 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1851,Z6258,Z1851,Z1851⟩,⟨(R u124 Z2662 124),Z6992,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z500,(R (R Z4010 u8 8) u72 72),Z500,Z500⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6412,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2928 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4322,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),Z5738,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2249 44),Z6564,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7441 u16 16) u80 80),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7662,(R u65 Z69 65)⟩,⟨Z1095,(R (R Z4740 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1749,Z6134,Z1749,Z1749⟩,⟨Z2522,Z6809,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u72 72),Z3827,(R Z7842 u64 64),(R Z294 u72 72)⟩,⟨Z1229,(R (R Z4870 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z1905 109),(R (R Z6296 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2744,(R (R Z7074 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4031 u8 8) u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1403,Z5493,Z1403,Z1403⟩,⟨(R u109 Z2110 109),(R Z6448 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2988 124),(R Z7352 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z883,Z4386,Z883,Z883⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5984,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2316 109),(R Z6600 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3309 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z7700,(R u65 Z116 65)⟩,⟨Z1127,(R (R Z4763 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1800,Z6182,Z1800,Z1800⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3874,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1309,Z4960,Z1309,Z1309⟩,⟨Z1953,(R (R Z6334 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u56 Z2796 56),(R (R Z7173 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,⟨Z1440,Z5542,Z1440,Z1440⟩,⟨Z2179,Z6486,Z2179,Z2179⟩,⟨(R u124 Z3032 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4467,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),Z6020,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3355,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7588,(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),Z4551,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6068,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2482 u108 108),(R Z6747 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z182,Z3710,(R Z7762 u64 64),Z182⟩,⟨Z1160,(R (R Z4825 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1831,(R (R Z6234 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,(R (R Z3990 u8 8) u72 72),Z478,Z478⟩,⟨Z1353,Z5093,Z1353,Z1353⟩,⟨(R u39 Z1989 39),Z6386,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2853 56),(R Z7264 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z615 u108 108),Z4152,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1468 29),Z5671,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2232,Z6536,Z2232,Z2232⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7428 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R Z7631 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),Z4656,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6108,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,Z3764,Z7806,Z255⟩,⟨Z1195,(R (R Z4849 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7011,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z504,(R (R Z4014 u8 8) u72 72),Z504,Z504⟩,⟨Z1376,Z5437,Z1376,Z1376⟩,⟨(R u56 Z2047 56),Z6420,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2942,Z7317,Z2942,Z2942⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4334,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1495 93),Z5956,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2257 44),Z6572,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3244,(R (R Z7445 u16 16) u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z88,Z3581,(R Z7677 u64 64),Z88⟩,⟨Z1102,(R (R Z4745 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1753,Z6150,Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z6831,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z298,Z3841,Z298,Z298⟩,⟨Z1254,(R (R Z4884 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1924,(R (R Z6304 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u62 Z2754 62),Z7089,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4047 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,Z5514,Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z6456,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,Z7360,Z3012,Z3012⟩⟩,⟨⟨(R Z907 u20 20),Z4420,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1527 93),Z5992,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z6614,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,(R (R Z7465 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7729 u64 64),(R u65 Z126 65)⟩,⟨Z1137,(R (R Z4801 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z1814 u103 103),Z6190,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6862 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3878,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1317,Z4978,Z1317,Z1317⟩,⟨Z1961,(R (R Z6344 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u39 Z2807 39),(R (R Z7190 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z567,Z4094,Z567,Z567⟩,⟨(R u84 Z1444 84),Z5576,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2184 u108 108),Z6496,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3038,(R (R Z7406 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z967 84),Z4476,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1568 29),(R Z6028 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),Z6674,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3372,Z7491,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37273 ok37273)
