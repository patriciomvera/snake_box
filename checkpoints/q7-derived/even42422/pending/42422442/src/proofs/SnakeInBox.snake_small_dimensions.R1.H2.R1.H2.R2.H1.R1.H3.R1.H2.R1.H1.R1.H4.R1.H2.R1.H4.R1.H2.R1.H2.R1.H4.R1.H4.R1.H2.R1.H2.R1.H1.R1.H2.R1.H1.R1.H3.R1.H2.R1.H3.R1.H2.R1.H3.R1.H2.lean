import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s35781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 882786896731209748) (lf 57349)) (node (lf 1026919682161262724) (lf 1134986279256309776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 8265060178308352278580) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1107993270875504708) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 79167186255888) (lf 8560172045895129923620) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 7527046284777389129752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 127556839309448) (lf 1080987063388209230) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584210991) (lf 9076428662987640897544) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 810742501865848876) (lf 882806687403638840) (lf 5435957263)) (node (lf 101716973740197) (lf 864786790262095902) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 738675560569667598) (lf 48933972369429) (lf 48933972369429)) (node (lf 974963) (lf 6789041407241773760524) (lf 974963) (lf 974963))) (node (node (lf 12282159239) (lf 1008916274136809539) (lf 1044943972181147718) (lf 12282159239)) (node (lf 101717107974297) (lf 9297969755648862617644) (lf 101717107974297) (lf 101717107974297)) (node (lf 761941) (lf 90170356072484) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 738668410120208398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1153049057888632852) (lf 1204363)) (node (lf 319525) (lf 8264925050528321617936) (lf 319525) (lf 319525)) (node (lf 117111478853765) (lf 8265042165009354391606) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 140750777180230) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 1062939679261392932) (lf 13624254603)) (node (lf 131404458745999) (lf 7822230218754297856024) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 1130504670667014152) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 8707538817509052563464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731948684) (lf 918829992434565166) (lf 1071957873766563896) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 864791188308672542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1071941932995690510) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825560) (lf 7305649320498383061004) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3825410057) (lf 123151745400899) (lf 1108015258624950352) (lf 3825410057)) (node (lf 1564843) (lf 1008900880974069804) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 1130511269750145062) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 9076626824669780443150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 828744800714293270) (lf 11074084997)) (node (lf 466953) (lf 864770298527350800) (lf 466953) (lf 466953)) (node (lf 15503794375) (lf 9298059838636526469184) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 129752774836312) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 1134996726496591896) (lf 8707691956389057855526) (lf 95117487743109)) (node (lf 532525) (lf 7822320290746845429784) (lf 532525) (lf 532525)) (node (lf 100949364644899552838074382) (lf 1130538755527983112) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663525096) (lf 8560036922513145774088) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5704458261) (lf 1008905283517022260) (lf 9003083065844430651448) (lf 5704458261)) (node (lf 101717107859607) (lf 109956397858846) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 1130531059751780372) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 828739302619283468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 172045) (lf 1080987066810892384) (lf 140753863868504) (lf 172045)) (node (lf 8389107765) (lf 9298023799943902789678) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 140748629696550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 9003056021156922195982) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 747687704002871332) (lf 4764917767)) (node (lf 3020251173) (lf 9298239956233342550032) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 1080973869248528456) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091621) (lf 1108015261108060268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81605370723237347941498886) (lf 10939383838) (lf 1098969576328790054) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 8855446045267516456984) (lf 16308936883) (lf 16308936883)) (node (lf 62127843385361) (lf 891797947766325260) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852433461) (lf 8560181037701221892104) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 105558351306816) (lf 1071964470836396100) (lf 954862087049461892)) (node (lf 3825655861) (lf 1135023662652096542) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 1130531059885998102) (lf 1827019) (lf 1827019)) (node (lf 141304157438144) (lf 1062926485121859596) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794689) (lf 684626313432203280) (lf 794689) (lf 794689)) (node (lf 516143) (lf 8855446057362144362542) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1130538758749208632) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 9002749779680795328532) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3293523) (lf 1153029266679037972) (lf 155659)) (node (lf 3691307015) (lf 7084324422609508073488) (lf 3691307015) (lf 3691307015)) (node (lf 1630403) (lf 1135006070466002996) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 138001997496390) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187370117) (lf 774708755769425936) (lf 891802892078989348) (lf 110511187370117)) (node (lf 1433647) (lf 8855211858086892765208) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 9298240000213807661152) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 639585919782993928) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361882121) (lf 918828887084204067) (lf 8781532985775163473976) (lf 44531361882121)) (node (lf 103916265447589) (lf 1008901980485435422) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 1130504671069667342) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 112161125417036) (lf 127550328864848) (lf 13745439023113)) (node (lf 101717040857240) (lf 8265006130714777223212) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101305045) (lf 1062939682415673380) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 7305658328797149446158) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 1153055654958497812) (lf 7158066364012550996100)) (node (lf 466983) (lf 7379508356586416799760) (lf 466983) (lf 466983)) (node (lf 125908377182341) (lf 8265060179407863906358) (lf 125908377182341) (lf 125908377182341)) (node (lf 860233) (lf 138004279394384) (lf 860233) (lf 860233))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 9003056033251550101540) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 7084369463003828371480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990904631520952460) (lf 1130512367248523272) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194665) (lf 7231862342004387381256) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675923) (lf 954858789453594670) (lf 1062950674377670712) (lf 1543675923)) (node (lf 31339772698647) (lf 954863182198259742) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130538755930636302) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693417238545760312) (lf 8707601870102859120652) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84122774184073) (lf 131954482479182) (lf 140753863868496) (lf 84122774184073)) (node (lf 1466523) (lf 9298113870836938735660) (lf 1466523) (lf 1466523)) (node (lf 6510288977) (lf 137999850012710) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 8560172033800502018062) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 891795195497594902) (lf 13221601413)) (node (lf 10920940896786177097736) (lf 9298023783451228373008) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535120453701) (lf 8855355995265201438784) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478797) (lf 17181925464) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774698310208405636) (lf 95662008287262) (lf 7305793449980110340134) (lf 774698310208405636)) (node (lf 7583834157) (lf 918817892102406168) (lf 7583834157) (lf 7583834157)) (node (lf 44535523155985) (lf 1130481581190922252) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662547) (lf 828737103596027912) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840614172431630340) (lf 1135006073083625524) (lf 891820483728162884) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 1135017065582231582) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288921) (lf 1130534358286712852) (lf 6510288921) (lf 6510288921)) (node (lf 9335178535360133824700) (lf 8781478918390379118604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253977) (lf 1135030262339436640) (lf 1153051262549065832) (lf 253977)) (node (lf 12953559221) (lf 8265042160611307880494) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 891813891691561016) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 1153055654555844622) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 9076545771971115532324) (lf 11208302727)) (node (lf 7315234853) (lf 819738698689265688) (lf 7315234853) (lf 7315234853)) (node (lf 57730333810761) (lf 8855446071655795523656) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091565) (lf 1130537662861443182) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783705509597364358) (lf 116553870237726) (lf 8781695105466144456742) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 810742494416699422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461298454544) (lf 137998105247756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 134706483601589) (lf 1062924286098538504) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650343447) (lf 1008911876090232867) (lf 9003056050843736145988) (lf 30238650343447)) (node (lf 4362543159) (lf 7084333445201925619756) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 1098963531296833558) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 9003056020057410568204) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 9297843639466133225488) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 747678907372978196) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1044916484390387732) (lf 1138821)) (node (lf 127005875364007) (lf 7822194185559232315408) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 9298167918430513791028) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375))) (node (node (lf 900799099506311300) (lf 864780748316999696) (lf 90165859713060) (lf 900799099506311300)) (node (lf 61026049810471) (lf 783709903281045528) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1130481580922486792) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 5534689829625983565832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 139273) (lf 107213927071788) (lf 891813886658396216) (lf 139273)) (node (lf 134702591025301) (lf 864790088797028382) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 1130512367651176462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913337) (lf 9002677717688710758412) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301641) (lf 1008918473160097859) (lf 135247849783376) (lf 31337759301641)) (node (lf 417835) (lf 8855337969871575646252) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 1130537657895387172) (lf 16980353237) (lf 16980353237)) (node (lf 3162391) (lf 8781397854696597929998) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 8560027923010472411158) (lf 2483101701)) (node (lf 7046897703) (lf 9297969740255699828752) (lf 7046897703) (lf 7046897703)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957033582820) (lf 138004682096720) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3020038157) (lf 864780748853870616) (lf 9003074047650059616292) (lf 3020038157)) (node (lf 4362461229) (lf 7379562404179991855128) (lf 4362461229) (lf 4362461229)) (node (lf 1062970472097415308) (lf 137997836812296) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 8707601867903835865096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 1080959579020197934) (lf 8707908139066776682552) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 900825483422728222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577519767) (lf 747682760227078164) (lf 16577519767) (lf 16577519767)) (node (lf 2072701) (lf 1153011673955860492) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 1008922875703066708) (lf 1108013059601662040) (lf 828746454143238280)) (node (lf 2056347) (lf 8264952088618760306734) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 1130531060959739942) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375401) (lf 78071231807502) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 1062931982679932950) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 9298077826646756917264) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852103) (lf 1135012667535769664) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722466349) (lf 1130534363923857512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401540) (lf 100060054863902) (lf 9002893904764476096550) (lf 918828891648401540)) (node (lf 925713) (lf 9298077831044803428376) (lf 925713) (lf 925713)) (node (lf 53331750412305) (lf 738675560435449868) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 7305793433487435923464) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 1008906378532118582) (lf 1153030369411907652) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1080976068271767582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 747682760361295894) (lf 778315) (lf 778315)) (node (lf 210014103650366) (lf 8560172032700990390284) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4362330129) (lf 1135039055815114819) (lf 1153055660595642472) (lf 4362330129)) (node (lf 16980091061) (lf 8265060175009817395246) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 138001058037816) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8707538824106122330132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 8560118002699601379364) (lf 13355835527)) (node (lf 130303739125925) (lf 83568118448152) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1080976068271784012) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368016167116) (lf 1130538762775740532) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95667176464518) (lf 131948911812638) (lf 8781713119864653971494) (lf 95667176464518)) (node (lf 31339638464533) (lf 918828887084204062) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 1130533258238197772) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 1071931485487562760) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256524826167014998022) (lf 1080969474624847936) (lf 1153051260133146692) (lf 10256524826167014998022)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 828752501791981604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326211) (lf 9076861010750892507148) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 819734300642754576) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 8265006135112823734324) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 138001863344196) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 9076545763175022510100) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1098959680724205588) (lf 1138823)) (node (lf 1035927981531652258) (lf 7084333429808762830864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 7822284278442500816950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 89619861979152) (lf 1098968476817162276) (lf 1138699)) (node (lf 131403384971431) (lf 7084360455804573614104) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 1130493675550572552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 8707529810309797806088) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 810743601377476654) (lf 1153030368606601272) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 954862082686615582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1044920335231418382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852597337) (lf 675616915825278988) (lf 7852597337) (lf 7852597337))) (node (node (lf 3825410069) (lf 1135019264605519939) (lf 1099005860212703312) (lf 3825410069)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 140754334023716) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 828740402130911246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 747680006884605974) (lf 4630683653)) (node (lf 860197) (lf 8264961079325340647440) (lf 860197) (lf 860197)) (node (lf 12027628456416746422278) (lf 900825483825446976) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131957033566408) (lf 138005219033168) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5167751181) (lf 1008895936929988632) (lf 1153056755543883812) (lf 5167751181)) (node (lf 385041) (lf 8265006119719660945432) (lf 385041) (lf 385041)) (node (lf 61028197523471) (lf 1130533257969762312) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011731837160) (lf 6789149491433807593480) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 900818892459933748) (lf 1153049060304551992) (lf 1220629)) (node (lf 101717107957911) (lf 1008911876090232862) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254024700054) (lf 1130512368053829652) (lf 135254024700054) (lf 135254024700054)) (node (lf 14020088509751603462204) (lf 8560036924712169029644) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101165338640520) (lf 1135023665269669972) (lf 1108015258624950360) (lf 101165338640520)) (node (lf 532541) (lf 7379562416274619760686) (lf 532541) (lf 532541)) (node (lf 843877) (lf 1130534359494672422) (lf 843877) (lf 843877)) (node (lf 3260721) (lf 1107963581578215438) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 9076861016248450646038) (lf 4764803079)) (node (lf 11745452171) (lf 8855391997673941401616) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 9298167925027583557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091627) (lf 140754334580840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43433863553039) (lf 107215269134366) (lf 91265371340838) (lf 43433863553039)) (node (lf 3557187603) (lf 1134990677303214104) (lf 3557187603) (lf 3557187603)) (node (lf 44535388905489) (lf 828747552983023628) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679221) (lf 9002893888271801679880) (lf 7852679221) (lf 7852679221))) (node (node (lf 810731505810817156) (lf 918839888039215168) (lf 1098986069003206724) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 131948912164894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 141304224555201) (lf 1044912086343876620) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532505) (lf 6715299469142098378768) (lf 9076897092324469669996) (lf 532505)) (node (lf 4228309039) (lf 1080959575597367342) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130533261190987832) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 738671708118220820) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 1153022670682914852) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1134990677302820888) (lf 130303739076749) (lf 130303739076749)) (node (lf 127556839325892) (lf 9298167931624653324364) (lf 127556839325892) (lf 127556839325892)) (node (lf 9298226494919463764140) (lf 630578719991365640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898509) (lf 138549404860446) (lf 9076897053841562697766) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 1080958476085461022) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728659) (lf 1130538755796418572) (lf 1728659) (lf 1728659)) (node (lf 1103514964915290292) (lf 9003056017858387312648) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834823) (lf 918844280247222307) (lf 1044943972181082182) (lf 100615582834823)) (node (lf 4362543129) (lf 810742496161595436) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 6789077437138304417806) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 79170071937040) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 7822320306140008218676) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 8707691946493453205524) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 8560172037099036901396) (lf 90117)) (node (lf 8412526040113556504708) (lf 6420241635954756255760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 8855355988668131672116) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1130538759554515012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370119) (lf 89619861585936) (lf 9002893903664964468772) (lf 110511187370119)) (node (lf 1062952877763674252) (lf 774702704026288152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 1135030259721961550) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 6051171642093026263048) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 819749701120606252) (lf 882806687940509752) (lf 5435957263)) (node (lf 101716973740181) (lf 900815587817930782) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 747682759824424974) (lf 64327135158341) (lf 64327135158341)) (node (lf 974951) (lf 639588118269378572) (lf 974951) (lf 974951))) (node (node (lf 819738705199775878) (lf 1008916280780783688) (lf 1098987168514900038) (lf 819738705199775878)) (node (lf 106115288719513) (lf 8264961094718503436332) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369933) (lf 137999715860516) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 8560027918612425900046) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3539291) (lf 9003074038853966594068) (lf 1335435)) (node (lf 3825524773) (lf 8855220860888101011472) (lf 3825524773) (lf 3825524773)) (node (lf 125907571875973) (lf 8855337975369133785142) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 140754334302278) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 89620398456856) (lf 1098968476817227812) (lf 11476787339)) (node (lf 855780147877691534) (lf 8264952076524132401176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 882790748243132424) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211049) (lf 8781325793804024987656) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731948680) (lf 918841538044854318) (lf 1098979471933440056) (lf 9731948680)) (node (lf 9002857885867424645268) (lf 900819985864507422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 1130534357884059662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693418338862825528) (lf 738667310071709708) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5972893705) (lf 123158389325902) (lf 140753326932048) (lf 5972893705)) (node (lf 1564827) (lf 1080958476085739564) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 891803996086911014) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 7305793436785970806798) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 8560117995003019984918) (lf 13221568645)) (node (lf 860217) (lf 7822284257551779889168) (lf 860217) (lf 860217)) (node (lf 13490512007) (lf 918839882334961728) (lf 13490512007) (lf 13490512007)) (node (lf 15772246187) (lf 138004547862616) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 94568939094046) (lf 9002839861568947552294) (lf 112709673787525)) (node (lf 368657) (lf 8265042148516679974936) (lf 368657) (lf 368657)) (node (lf 44535523156041) (lf 140747891343368) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 8707610875103090622472) (lf 1990771) (lf 1990771))) (node (node (lf 3556941829) (lf 1008905279020490804) (lf 1153052358839484472) (lf 3556941829)) (node (lf 135802102669479) (lf 954873077803057182) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 1062934734143586324) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513900345131196) (lf 828739303156154380) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279072875734794252) (lf 1080987063388209219) (lf 140753998102616) (lf 1279072875734794252)) (node (lf 499757) (lf 7527172397661583638574) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 140754334040102) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 9076842997451894620174) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 8560036937906308562980) (lf 4765048839)) (node (lf 3020251149) (lf 774702701744472088) (lf 3020251149) (lf 3020251149)) (node (lf 57730333745221) (lf 8265096218100487585864) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823949) (lf 1130538762238869612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81605370723245044590043142) (lf 5235040286) (lf 1044926379995103270) (lf 81605370723245044590043142)) (node (lf 12282388627) (lf 9298167903037351002136) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298487368) (lf 85221547048972) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 68727329169461) (lf 1153030365385375752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813060) (lf 107215269249088) (lf 1098986069003272260) (lf 954862087250813060)) (node (lf 31339772813337) (lf 1080987063388209182) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1062934734277804054) (lf 2056415) (lf 2056415)) (node (lf 1157563658807279808) (lf 1098955282677694476) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6510092305) (lf 7822104113566684741648) (lf 6510092305) (lf 6510092305)) (node (lf 516127) (lf 9298167915131978907694) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 140749837656120) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 1153011674492731412) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 8560181044298291658772) (lf 286739)) (node (lf 6912663591) (lf 7379472327789397770256) (lf 6912663591) (lf 6912663591)) (node (lf 1663171) (lf 8265096207105371308084) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 108862053744710) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187435657) (lf 783715955024183312) (lf 8560181053094384680996) (lf 110511187435657)) (node (lf 3154436111) (lf 9297933715856727310360) (lf 3154436111) (lf 3154436111)) (node (lf 15772246155) (lf 698134917183275016) (lf 15772246155) (lf 15772246155)) (node (lf 132507192058031) (lf 8559928836122088685576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 139277) (lf 918828892922937388) (lf 9002893914660080746552) (lf 139277)) (node (lf 103916265447573) (lf 1080959575597105182) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 882790748645785614) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928259766) (lf 7231790286609372577804) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346069) (lf 112155421147203) (lf 129749620555856) (lf 48929945346069)) (node (lf 105565532897432) (lf 7527172396562072010796) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305037) (lf 1130533259848810532) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 747675608838094862) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3440993) (lf 6789140491931134230550) (lf 1089541)) (node (lf 319497) (lf 7527082309176361648144) (lf 319497) (lf 319497)) (node (lf 8412670172896167502018) (lf 8855355989767643299894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404873) (lf 129752774836304) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 783715955561054232) (lf 9076843009546522525732) (lf 1155085)) (node (lf 1071961176664227982) (lf 819738700300075032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 85221278613512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194641) (lf 738665111048454152) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570207763) (lf 1008901984982138926) (lf 1098979471933505592) (lf 5570207763)) (node (lf 30239992635415) (lf 1008906378532012062) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 140754333843470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072827) (lf 8781388846397831544844) (lf 2072827) (lf 2072827))) (node (node (lf 101715094462613) (lf 138549404860494) (lf 1062977062656868440) (lf 101715094462613)) (node (lf 2056371) (lf 8855446056262632734764) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 91269867700262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260711) (lf 891790796914212878) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 8560181045397803286550) (lf 11074183301)) (node (lf 1400875) (lf 918813494055895056) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 9298077853035035983936) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564993069) (lf 1062977065811017832) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918813498284261508) (lf 98966985670686) (lf 882796791798988838) (lf 918813498284261508)) (node (lf 7583670289) (lf 7822338305145354944536) (lf 7583670289) (lf 7583670289)) (node (lf 53331750412361) (lf 698139315498287116) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 828737104132898824) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 864791194952532022) (lf 891820484265033796) (lf 99516071190675)) (node (lf 135801968418967) (lf 112155421147166) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973286937) (lf 1098963531162615828) (lf 5973286937) (lf 5973286937)) (node (lf 210014640652382) (lf 9002839847275296391180) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 253969) (lf 1135030259721961539) (lf 9003083092232709718120) (lf 253969)) (node (lf 12953559213) (lf 8855337970971087274030) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 1130512370469748792) (lf 1876131) (lf 1876131)) (node (lf 3408183) (lf 6789077440436839301140) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 1153012775078117412) (lf 13355786375)) (node (lf 4094009357) (lf 864774695634059288) (lf 4094009357) (lf 4094009357)) (node (lf 48933703852041) (lf 9298167929425630068808) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057627309) (lf 1130538762373087342) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79174434898054) (lf 123156241842206) (lf 9003056034351061729318) (lf 79174434898054)) (node (lf 1482805) (lf 819749693805658142) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1044920335097200652) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104664461525) (lf 1098953083654373384) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238650327059) (lf 1008911880586788928) (lf 9076843027138708570180) (lf 30238650327059)) (node (lf 3825655833) (lf 7379481350381815316524) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 1130537656955863062) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 9076842996352382992396) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 774698303697960976) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8855256909476329340980) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 107762542051396) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 747678907909849108) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1098959680724140052) (lf 1204357)) (node (lf 127005338427527) (lf 8264916043329066860560) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412128261) (lf 9298239976024551850036) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 878307490117713936) (lf 1044925280483409956) (lf 900803497552822404)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 698139315229851656) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268718) (lf 6051198663690790535176) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5435957257) (lf 1008900885470511148) (lf 891813887195267128) (lf 5435957257)) (node (lf 103915996881045) (lf 900818886352863262) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 85221681266702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986815065) (lf 6051207673089068548108) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945346057) (lf 1080976068271767619) (lf 17180590160) (lf 48929945346057)) (node (lf 1414164371881738282) (lf 9298059827641410191404) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980353229) (lf 1107975678689460260) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 1153012773601722382) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 9076536757075279380502) (lf 4630585349)) (node (lf 7046750217) (lf 7084369458605781860368) (lf 7046750217) (lf 7046750217)) (node (lf 8412670172895966150788) (lf 8855446061760190873654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992019110461640) (lf 134150821412944) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167521805) (lf 878307490654584856) (lf 9076861023945032040484) (lf 5167521805)) (node (lf 3154485265) (lf 7527136356769936703512) (lf 3154485265) (lf 3154485265)) (node (lf 61028331806791) (lf 1044920334828765192) (lf 61028331806791) (lf 61028331806791)) (node (lf 141303419363565) (lf 9002749773083725561864) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 8781695115361749106744) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 918839882200645662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135254830104774) (lf 1130494775867523092) (lf 135254830104774) (lf 135254830104774)) (node (lf 1711436585663037532) (lf 7231871351402665394188) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84122707067016) (lf 1008922871206674499) (lf 140753058463832) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 7084369475098456277038) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 1062940781927301158) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375405) (lf 1044913185855504398) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1044917583902081046) (lf 1105927)) (node (lf 11745468587) (lf 1080943082922950672) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 8265096213702441074752) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930162339885) (lf 1130537662458789992) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1171471) (lf 105557411520542) (lf 891803991053746214) (lf 1171471)) (node (lf 11216124835161132335120) (lf 954846689524039704) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 62127843434513) (lf 1130493675819008012) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 882780299124572168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 1008913531129298998) (lf 107758045757508) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 1135019264605519902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154291384394) (lf 828747553654112278) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1720439936224313406) (lf 9002893890470824935436) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 6509813777) (lf 684626310210977808) (lf 1153056760107286632) (lf 6509813777)) (node (lf 16980091053) (lf 8855355985369596788782) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1044936279022436408) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 9002686729286012026900) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 8707691955289546227748) (lf 11208417415)) (node (lf 130303739125901) (lf 954846689523646488) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 8265096220299510841420) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167084) (lf 140754334679156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95667109314694) (lf 131952334995486) (lf 9076861025044543668262) (lf 95667109314694)) (node (lf 64325255864357) (lf 94563234840606) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1071941932861472780) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 1098953083654438920) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256632912558071889926) (lf 1080969471201927232) (lf 1153055658179723332) (lf 10256632912558071889926)) (node (lf 3825639449) (lf 8855220876281263800364) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1130504672546062372) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 9076897039547911536652) (lf 3449251) (lf 3449251))) (node (node (lf 3557138469) (lf 864770297587548176) (lf 3557138469) (lf 3557138469)) (node (lf 106115624304824) (lf 8855301945472603127860) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477)) (node (lf 3375437) (lf 828743700665794580) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8707908119275567382548) (lf 1204359)) (node (lf 1035923583015338118) (lf 7379481334988652527632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 8265006136212335362102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1098987171132375110) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 107212048023568) (lf 1107975676206120996) (lf 1006739467)) (node (lf 131403384971407) (lf 7379508360984463310872) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 747682759421771784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946281) (lf 6789077433839769534472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 819750800632234030) (lf 101160975990840) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 1008905279020367902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1130531059349127182) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852597305) (lf 6125057699778824273932) (lf 7852597305) (lf 7852597305))) (node (node (lf 5972893717) (lf 116553870327875) (lf 1108013059601662032) (lf 5972893717)) (node (lf 1548443) (lf 8855355984270085161004) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 828753601303609382) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 828740402667782158) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 9076545764274534137878) (lf 4630814725)) (node (lf 3825508361) (lf 8855256889685120040976) (lf 3825508361) (lf 3825508361)) (node (lf 98531217785703672605851654) (lf 7822320312737077985344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 17181925456) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 1008889885857701912) (lf 828753596270444582) (lf 81000834017446539126980612)) (node (lf 925743) (lf 9298023787849274884120) (lf 925743) (lf 925743)) (node (lf 100949364644900102929465414) (lf 1071941932593037320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124990184) (lf 7231871349203642138632) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3556941843) (lf 918833290969448500) (lf 8781713129760258621496) (lf 3556941843)) (node (lf 135802102669491) (lf 1080969471201902622) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254830006422) (lf 85222083919892) (lf 135254830006422) (lf 135254830006422)) (node (lf 141304224719085) (lf 9002758782482003574796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101165338624136) (lf 1135023662652096579) (lf 140753326932056) (lf 101165338624136)) (node (lf 8389140541) (lf 7527136368864564609070) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 1098969578946330662) (lf 876645) (lf 876645)) (node (lf 3309873) (lf 1044913185855569934) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 6789149506826970382372) (lf 1543626759)) (node (lf 15772016811) (lf 9298113855443775946768) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 918844280381472840) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 1071986464089030764) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789794827) (lf 112161125400606) (lf 1044926379995037734) (lf 43432789794827)) (node (lf 7717953587) (lf 8265096191712208519192) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192781) (lf 1130504670935449612) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566549) (lf 1153029265873731592) (lf 8389566549) (lf 8389566549))) (node (node (lf 954846693886673028) (lf 918839882200670272) (lf 140750642348100) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 138546787237918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 85222218137622) (lf 2056413) (lf 2056413)) (node (lf 141303419248833) (lf 1098955282677628940) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 794649) (lf 7084234350616960499728) (lf 1153055660864077932) (lf 794649)) (node (lf 4228309023) (lf 1135002771931119662) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1071957876786708536) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 738671708655091732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3506559) (lf 7305793448880598712356) (lf 1122313)) (node (lf 130304812884109) (lf 6641602569237720039448) (lf 130304812884109) (lf 130304812884109)) (node (lf 110514207752328) (lf 9298239989218691383372) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298240007367613317292) (lf 630578720528236552) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973577) (lf 138546787147806) (lf 1153055656166457382) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 1135001672419213342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 140754333827084) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 1153049057083326472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268893319) (lf 918844288233209928) (lf 1098987168514834502) (lf 10268893319)) (node (lf 532537) (lf 7822230229749414133804) (lf 532537) (lf 532537)) (node (lf 794717) (lf 1130512369127571492) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 6125057700878335901710) (lf 3178761) (lf 3178761))) (node (node (lf 810742502000967812) (lf 954842291477135376) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441922744) (lf 8265042163909842763828) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 1071964473856475204) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 9002839851673342902292) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 9002893894868871446548) (lf 155653)) (node (lf 1368103) (lf 6641602564839673528336) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 9298077846437966217268) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 140754334285892) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 79169333739536) (lf 1153029267752779812) (lf 84122371432581)) (node (lf 8707709974640019669132) (lf 7822194189957278826520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 9298167936022699835476) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 6124958618387998687240) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 864785697394393132) (lf 8560172056890246201400) (lf 1140957193)) (node (lf 99517816152213) (lf 95662746484766) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1130494775464869902) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 5534689831825006821388) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 1080973869248479299) (lf 1153049061244076102) (lf 1253401)) (node (lf 106115288703129) (lf 7379562415175108132908) (lf 106115288703129) (lf 106115288703129)) (node (lf 761933) (lf 1044925283906158628) (lf 761933) (lf 761933)) (node (lf 3244301) (lf 8781388847497343172622) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3318163) (lf 9076861015148939018260) (lf 1335443)) (node (lf 2617548809) (lf 9297942718657935556624) (lf 2617548809) (lf 2617548809)) (node (lf 125908377247941) (lf 9298059833138968330294) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584161865) (lf 16845045840) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 83567380250648) (lf 140748494929956) (lf 13624270987)) (node (lf 1071961176664260774) (lf 8855247886883911794712) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 1130511267736879112) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211025) (lf 6125057697579801018376) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731932296) (lf 95668451000366) (lf 1107986671322398776) (lf 9731932296)) (node (lf 1499191) (lf 918834384642424862) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1098963530759962638) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693418338862694456) (lf 738667310608580620) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5973155865) (lf 131952334995534) (lf 1099009158747635792) (lf 5973155865)) (node (lf 2056383) (lf 1135001672419491884) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1130512369261789222) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 882783597659455502) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 9002839852772854530070) (lf 10000375941)) (node (lf 860169) (lf 8265006115321614434320) (lf 860169) (lf 860169)) (node (lf 1035937878814244998) (lf 7822338327135587500096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444023324234301610) (lf 138005084799064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 94562496643102) (lf 9076626837863919976486) (lf 112711552868493)) (node (lf 925741) (lf 8855337958876459368472) (lf 925741) (lf 925741)) (node (lf 53331750412365) (lf 140754333794312) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986913395) (lf 9002758780282980319240) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704425477) (lf 1008913530995081268) (lf 9076897063737167347768) (lf 5704425477)) (node (lf 135802102669463) (lf 1008916274136809502) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 1130533258775068692) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 8560117989505461846028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080563215) (lf 1080987068958376032) (lf 8781713156148537688168) (lf 2080563215)) (node (lf 8389107757) (lf 900815588220796974) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 882806692436803640) (lf 1925349) (lf 1925349)) (node (lf 3506485) (lf 9076861011850404134926) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 8707610890496253411364) (lf 9597689991)) (node (lf 7315234859) (lf 783709901133430808) (lf 7315234859) (lf 7315234859)) (node (lf 48933166948361) (lf 8855392028460266979400) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823917) (lf 140754334613612) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387275) (lf 13086867486) (lf 1098969576328855590) (lf 96216999387275)) (node (lf 16308953267) (lf 9298239960631389061144) (lf 16308953267) (lf 16308953267)) (node (lf 101553310987325458780586000) (lf 137998105182220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139104664576213) (lf 74772696924168) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 954868685058244672) (lf 140750642413636) (lf 1237015)) (node (lf 3825655861) (lf 1135030259721961502) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 1071941933532561430) (lf 1826971) (lf 1826971)) (node (lf 141303352131776) (lf 1107962482066653196) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 303139) (lf 8264825971336519286800) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 9298239972726016966702) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 140754334187576) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 6789149498030877360148) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 9002902902068126203924) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7527046280379342618640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 8855392017465150701620) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 138001997561926) (lf 6912794663) (lf 6912794663))) (node (node (lf 684626317392527492) (lf 810737552788455440) (lf 8707755005684329529380) (lf 684626317392527492)) (node (lf 7449468967) (lf 7084333434206809341976) (lf 7449468967) (lf 7449468967)) (node (lf 1053954476615417994) (lf 1130480481410842632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957436268774) (lf 9002650693891923230728) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5435957261) (lf 918841537910636588) (lf 9076680890955053170744) (lf 5435957261)) (node (lf 101716973625493) (lf 1135002771930857502) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1130511268139532302) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913385) (lf 666609716570521612) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677910025) (lf 112163272900684) (lf 130849266401360) (lf 1677910025)) (node (lf 105565532881048) (lf 900814488709169196) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980386013) (lf 1071946881670430756) (lf 16980386013) (lf 16980386013)) (node (lf 3260687) (lf 747675609374965774) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3490145) (lf 738672807629848598) (lf 872488965)) (node (lf 860199) (lf 7822230214356251344912) (lf 860199) (lf 860199)) (node (lf 7822338331541218279556) (lf 1008906378532208694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789388489) (lf 138004547862608) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3020005387) (lf 810737553325326360) (lf 1153049058962374692) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 8264961083723387158552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464460) (lf 137997836746760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584161873) (lf 738665111585325064) (lf 7584161873) (lf 7584161873))) (node (node (lf 5570224147) (lf 1008901980485607470) (lf 1107986671322464312) (lf 5570224147)) (node (lf 65424633159703) (lf 1080963973643681822) (lf 65424633159703) (lf 65424633159703)) (node (lf 14966907031) (lf 698140415546802196) (lf 14966907031) (lf 14966907031)) (node (lf 2056435) (lf 9002749775282748817420) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 138546787237955) (lf 1071984262045827160) (lf 101715094462601)) (node (lf 1400987) (lf 9298167914032467279916) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 137999850078246) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 891790797451083790) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 82469278318614) (lf 13221666949)) (node (lf 3154485291) (lf 7822338300747308433424) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 954868679756595264) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 1130533264412213352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401546) (lf 98960543219742) (lf 882796792335859750) (lf 918828891648401546)) (node (lf 532497) (lf 8265060162915189489688) (lf 532497) (lf 532497)) (node (lf 62127843434569) (lf 1130484879725854732) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235091) (lf 954863187500105782) (lf 8560181070686570725444) (lf 117108257235091)) (node (lf 135802505322663) (lf 954875276826345502) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210304249880) (lf 1130537656821645332) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 210014640652350) (lf 9076626823570268815372) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 532511) (lf 1135030264486920288) (lf 1153052362060709992) (lf 532511)) (node (lf 16980123837) (lf 9298059828740921819182) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 101165472284728) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 7231799298206673846292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 828752496758816804) (lf 10134610055)) (node (lf 7315234829) (lf 900803493189894168) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 9298239987019668127816) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590573) (lf 140753461534830) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783705509597364358) (lf 123151745310750) (lf 9076843010646034153510) (lf 783705509597364358)) (node (lf 29140480991253) (lf 864785690750451742) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 140746615816200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327047) (lf 1008911876090257472) (lf 1153049061109858372) (lf 30238650327047)) (node (lf 466999) (lf 7527055302971760164908) (lf 466999) (lf 466999)) (node (lf 2056395) (lf 747687708499165220) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 1153049057351761932) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 783705503086919696) (lf 1400995) (lf 1400995)) (node (lf 532537) (lf 7379562419573154644020) (lf 532537) (lf 532537)) (node (lf 6778560549) (lf 138001863278660) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 8560036929110215540756) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1044916484390453268) (lf 1335429)) (node (lf 127005875298439) (lf 8855211853688846254096) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943860034904130) (lf 7379562420672666271798) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609030) (lf 918813493921341456) (lf 1062939679261327396) (lf 900803498022609030)) (node (lf 91277957943849737030778894) (lf 8855220865286147522584) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162573) (lf 698140414741495816) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436235950) (lf 6789068426640514777096) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 1008913530458210348) (lf 8560181064089500958776) (lf 5435957257)) (node (lf 134702859460757) (lf 918833285130780702) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974708232082422267924) (lf 137998239399950) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986815033) (lf 6789077436038792790028) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846103) (lf 1080976073842098252) (lf 1062977062656868432) (lf 48932092846103)) (node (lf 1564861) (lf 918828887218683948) (lf 1564861) (lf 1564861)) (node (lf 1135030266232471756) (lf 1130538757407031332) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3277079) (lf 7231952417295469838350) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1153011674626949142) (lf 1409392645)) (node (lf 466981) (lf 7527091316375616405520) (lf 466981) (lf 466981)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 138005084799056) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217707533) (lf 918841536568459288) (lf 9076897052742051069988) (lf 42334217707533)) (node (lf 7583686701) (lf 864774696573861912) (lf 7583686701) (lf 7583686701)) (node (lf 44535523106831) (lf 1130531058946473992) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363561) (lf 9076536749378697986056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 819754099167117364) (lf 9003056044246666379320) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 105558351282206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122059885166742) (lf 882790749048438804) (lf 122059885166742) (lf 122059885166742)) (node (lf 1711436585662906428) (lf 747674509326467084) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101165338640532) (lf 1008922877850550356) (lf 1071986461069115480) (lf 101165338640532)) (node (lf 1548349) (lf 819750794927980590) (lf 1548349) (lf 1548349)) (node (lf 17181712606) (lf 1130533259983028262) (lf 17181712606) (lf 17181712606)) (node (lf 3457325) (lf 1071934784022380558) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1071939182068957206) (lf 1543577607)) (node (lf 11611234443) (lf 1134986279256702992) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 9298113881832055013440) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 1108013062084804712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 105564055535646) (lf 891803991590617126) (lf 25840603766799)) (node (lf 1466419) (lf 1008889885857792024) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 747682759690207244) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 882780299661443080) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 1080963977066709046) (lf 1044942872669454404) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 116553870327838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 882790749182656534) (lf 1827037) (lf 1827037)) (node (lf 141304224686305) (lf 8560181039900245147660) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6510092319) (lf 6346364587667236257808) (lf 9076870070726705397868) (lf 6510092319)) (node (lf 1564735) (lf 954858784151945262) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 6789140490831622602772) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 9002839860469435924516) (lf 13355901063)) (node (lf 103915460010125) (lf 1008889885857398808) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 8855392030659290234956) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855504637150434525356) (lf 140754334695542) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187857) (lf 131948912074782) (lf 9003083055948826001446) (lf 1187857)) (node (lf 64325255864341) (lf 954857684640038942) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 140746615881736) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615582834835) (lf 1135012670153392192) (lf 1153056757691367492) (lf 100615582834835)) (node (lf 466997) (lf 7379508371979579588652) (lf 466997) (lf 466997)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1153055654421626892) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 900799095143383056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 9298023803242437673012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1130531062973005892) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 828743701202665492) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 9003056024455457079316) (lf 1335431)) (node (lf 1035927981061849222) (lf 783705505234534416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 9298023804341949300790) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1130537660177088582) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 1008895936393117712) (lf 140748494864420) (lf 9597722763)) (node (lf 131404458746023) (lf 7527082313574408159256) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 1130494775062216712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 675614716265152520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724123619464) (lf 864786796906020910) (lf 1044936275599687736) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 1080962874132037662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1062934733740933134) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852466233) (lf 6789140486433576091660) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759285257) (lf 116561319460942) (lf 140753058463824) (lf 31337759285257)) (node (lf 2056381) (lf 9298077842039919706156) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 8560117990604973473806) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3195245) (lf 7231952421693516349462) (lf 9463472261)) (node (lf 7046897701) (lf 7379562399781945344016) (lf 7046897701) (lf 7046897701)) (node (lf 12027736542807803314182) (lf 8265042170506912530496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 127553751547992) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 828753596807315494) (lf 95117487743115)) (node (lf 4362461201) (lf 7527172385566955733016) (lf 4362461201) (lf 4362461201)) (node (lf 100948774286038799349235726) (lf 1130534357481406472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663541484) (lf 747672310303211528) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704425491) (lf 98966985883700) (lf 9003074058645175894072) (lf 5704425491)) (node (lf 105015777091751) (lf 1135012667535654942) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 137998642053140) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141304224719069) (lf 9076545758776975998988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269907) (lf 1135023667417153620) (lf 1099009158747635800) (lf 1269907)) (node (lf 4094074925) (lf 864786791201767470) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1130537658029604902) (lf 876647) (lf 876647)) (node (lf 3326257) (lf 1098956382189322254) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 7231871364596804927524) (lf 4764852231)) (node (lf 15771984011) (lf 8855446040869469945872) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852101) (lf 7822338331533634011208) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873069) (lf 1130534364192292972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 112155286855710) (lf 1062940778772955174) (lf 43433863667727)) (node (lf 12282405043) (lf 8855392002071987912728) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 882790748511567884) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566517) (lf 891787498379329544) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087250813074) (lf 918841539252813888) (lf 1044942872669519940) (lf 954862087250813074)) (node (lf 1515577) (lf 1008922871206674462) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 85222218203158) (lf 1810587) (lf 1810587)) (node (lf 141304157569248) (lf 1107962482066587660) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 532497) (lf 7379382255796850196496) (lf 1153056760375722092) (lf 532497)) (node (lf 516151) (lf 8265096203806836424750) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 8560027921910960783380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 882795692287361060) (lf 79791760533807327459983364)) (node (lf 846771849111306380) (lf 7084324427007554584600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044945627757707400) (lf 1008922871206674510) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 783720904101576748) (lf 1153056755678101542) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 810743593928343582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 698139315632504846) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135041811574325428) (lf 9076861008551869251592) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282175639) (lf 109956397858883) (lf 1107994367903793222) (lf 12282175639)) (node (lf 466969) (lf 8264952087519248678956) (lf 466969) (lf 466969)) (node (lf 6241820749) (lf 90170356006948) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 6789140487533087719438) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682631049378) (lf 1008885487810887696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441906360) (lf 8855337974269622157364) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 1130534361507938372) (lf 16443547845) (lf 16443547845)) (node (lf 3408207) (lf 9076626827968315326484) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 9076680871163843870740) (lf 90119)) (node (lf 3691372583) (lf 6715389541134645952528) (lf 3691372583) (lf 3691372583)) (node (lf 1614019) (lf 1008905279020580916) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 108862053679174) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 107212047630352) (lf 891802891542118436) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 8264916047727113371672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 9298239993616737894484) (lf 15772262603) (lf 15772262603)) (node (lf 110620845065368920025317422) (lf 639585919246123016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 900814494413422636) (lf 8707746009480191049784) (lf 1140957193)) (node (lf 134702322573477) (lf 954858784151683102) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 828747553117241358) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 6051198665889813790732) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910037) (lf 1135017065582231619) (lf 9076861042636729712710) (lf 1677910037)) (node (lf 105565532897460) (lf 7527136367765052981292) (lf 105565532897460) (lf 105565532897460)) (node (lf 1024093) (lf 1130531060825522212) (lf 1024093) (lf 1024093)) (node (lf 3162383) (lf 9002749776382260445198) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3375457) (lf 9076897043945958047764) (lf 1597587)) (node (lf 7046750245) (lf 7084360451406527102992) (lf 7046750245) (lf 7046750245)) (node (lf 117111747289221) (lf 918834384776822838) (lf 117111747289221) (lf 117111747289221)) (node (lf 925801) (lf 127553751547984) (lf 925801) (lf 925801))) (node (node (lf 13624500363) (lf 107212584501272) (lf 8707908128071660404772) (lf 13624500363)) (node (lf 1071952929991475342) (lf 9297969744653746339864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464516) (lf 891797947497889800) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722695761) (lf 6789140484234552836104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 107214061289518) (lf 1044936275599753272) (lf 1204243)) (node (lf 31339772796951) (lf 100060793061406) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269653364884) (lf 1130537656418992142) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693418338057388088) (lf 8560027917512914272268) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846089) (lf 131948912164931) (lf 1108016358136594512) (lf 48932092846089)) (node (lf 1466539) (lf 8265096202707324796972) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 91269867634726) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 882783598196326414) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 891795194960723990) (lf 11074117765)) (node (lf 7046897673) (lf 8855301925681393827856) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 138005219033176) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 95668450738206) (lf 1153022670817132582) (lf 112711552835717)) (node (lf 4362444817) (lf 9298059816646293913624) (lf 4362444817) (lf 4362444817)) (node (lf 62127843434573) (lf 698136016963354636) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 1153012773199069192) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 1080962877555081268) (lf 1153055657374416952) (lf 5704687637)) (node (lf 100617327796375) (lf 1080973869248479262) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 1071941933398343700) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513899808129212) (lf 8707691942095406694412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613777367054) (lf 1135030259721961507) (lf 9076861061328427384936) (lf 10551960982613777367054)) (node (lf 1024061) (lf 7822320302841473335342) (lf 1024061) (lf 1024061)) (node (lf 1990885) (lf 1130511270958104632) (lf 1990885) (lf 1990885)) (node (lf 3522869) (lf 1153052356020912142) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 9002758795676143108132) (lf 10134560903)) (node (lf 3020201997) (lf 810731499300306968) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 9298113886230101524552) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 1099009161364930670) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96216999387271) (lf 116559171977246) (lf 8707908129171172032550) (lf 96216999387271)) (node (lf 16308920467) (lf 783720896249823262) (lf 16308920467) (lf 16308920467)) (node (lf 101553901283135817486237712) (lf 85221547114508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104664576181) (lf 1044909887320621064) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 17044108140563) (lf 954868679756505152) (lf 8707908145663846449220) (lf 17044108140563)) (node (lf 4362543159) (lf 1135039055815114782) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 1130534358420930582) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 140746884317196) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 8855121781696298680336) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 7084369478396991160372) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 891820488761327684) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 7231871355800711905300) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 81369766690836) (lf 1106053)) (node (lf 100617059360903) (lf 774698305979777040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1044943975603830854) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 864770297587589136) (lf 9002902910864219226148) (lf 7379382255801213173892)) (node (lf 7449468943) (lf 7379481339386699038744) (lf 7449468943) (lf 7449468943)) (node (lf 1679437) (lf 698136016694919176) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 1152999579059339272) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957261) (lf 94568939372588) (lf 1153029269094957112) (lf 5435957261)) (node (lf 134702591025317) (lf 819754091852234782) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 891797947900542990) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913369) (lf 8559955859918876213260) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972893719) (lf 954875276826345539) (lf 134148203937872) (lf 5972893719)) (node (lf 516147) (lf 8265042159511796252716) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 8560036925811680657422) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 738672808166719510) (lf 1409359877)) (node (lf 3825524745) (lf 8264952072126085890064) (lf 3825524745) (lf 3825524745)) (node (lf 8412634141899923931268) (lf 1135007169977630774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 130852286480464) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167489035) (lf 819744752580083736) (lf 8781713118765142343716) (lf 5167489035)) (node (lf 385069) (lf 8855256894083166552088) (lf 385069) (lf 385069)) (node (lf 8707854107422429315212) (lf 85221278679048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 8560027915313891016712) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 140749837107256) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1135007169977434142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716375) (lf 738675560972320788) (lf 16577716375) (lf 16577716375)) (node (lf 2056427) (lf 9076536751577721241612) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 138551552344142) (lf 1099005860212703320) (lf 101715094446217)) (node (lf 2056363) (lf 7379508373079091216430) (lf 2056363) (lf 2056363)) (node (lf 15101313244) (lf 1044926383417786406) (lf 15101313244) (lf 15101313244)) (node (lf 3326247) (lf 8560181040999756775438) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 1044917583902015510) (lf 13221798021)) (node (lf 3020251147) (lf 8855355968876922372112) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 1008911876090347584) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 1071984265065775208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 100066497314846) (lf 8560172046994641551398) (lf 918828891447050372)) (node (lf 925761) (lf 8855355973274968883224) (lf 925761) (lf 925761)) (node (lf 62128917192783) (lf 698140415009931276) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 1008906383028650038) (lf 9002902928456405270596) (lf 117110136283283)) (node (lf 135801968320663) (lf 1008918473160097822) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 738675561106538518) (lf 761939) (lf 761939)) (node (lf 210014640521278) (lf 882782498684698636) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 794655) (lf 1135039058432458864) (lf 9076897090125446414440) (lf 794655)) (node (lf 12685058221) (lf 7822338317239982850094) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 138001057972280) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 675621313871790100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 828752497295687716) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 918817891967811608) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 1008918473160114252) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127393965) (lf 140754334629998) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667176464522) (lf 123158389325854) (lf 1153049059096592422) (lf 95667176464522)) (node (lf 64324987412501) (lf 900814488306286622) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512450370236071954) (lf 1062934733606715404) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 139104664330421) (lf 1044909887320686600) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84022336846697872777953286) (lf 1008913531800387648) (lf 9076861041537218084932) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 783720898397323308) (lf 3825655833) (lf 3825655833)) (node (lf 1663131) (lf 1130494776941264932) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 9003074034455920082956) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 810727101253795856) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 7822284277342989189172) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 107762542116932) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 9002758786880050085908) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1062930883168370708) (lf 1597573)) (node (lf 819750800901554310) (lf 9297933711458680799248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926090784102505085681668) (lf 864791189248278582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 1071965573368102982) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803498022609028) (lf 918841536031588368) (lf 1071946878650286116) (lf 900803498022609028)) (node (lf 96218744414351) (lf 9297942723055982067736) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 666607517547266056) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 663569) (lf 1135001675037114412) (lf 9002902921859335503928) (lf 663569)) (node (lf 134702322458773) (lf 98961281417246) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 137998239465486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986683961) (lf 7231799293808627335180) (lf 7986683961) (lf 7986683961))) (node (node (lf 1677893641) (lf 1135019267223158860) (lf 1071984262045827152) (lf 1677893641)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 140748495478820) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 7305739393590442262542) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 6789149499130388987926) (lf 4630618117)) (node (lf 303113) (lf 819734302253563920) (lf 303113) (lf 303113)) (node (lf 12027736546106405347394) (lf 7527172407557188288576) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131957033582792) (lf 135250333057104) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5167489029) (lf 954852741401444376) (lf 1153055656032239652) (lf 5167489029)) (node (lf 532527) (lf 7822284261949826400280) (lf 532527) (lf 532527)) (node (lf 61028331806735) (lf 1062934733338279944) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419347177) (lf 1153011673687425032) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 9076843020541638803512) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 954868679756480542) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104726) (lf 891797948303196180) (lf 135254830104726) (lf 135254830104726)) (node (lf 1711436585126035516) (lf 747674509863337996) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 828746454143238280) (lf 1080980466318344259) (lf 1099008059235991640) (lf 828746454143238280)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 17181712604) (lf 1071947981182058534) (lf 17181712604) (lf 17181712604)) (node (lf 3457327) (lf 1098956382189256718) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 1098960780235833366) (lf 2617319431)) (node (lf 15772000427) (lf 8265096187314162008080) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 8855446067257749012544) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016382146554406048989228) (lf 1130538761970434152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43432789811215) (lf 105557613084702) (lf 8560181054193896308774) (lf 43432789811215)) (node (lf 3691421747) (lf 1080947480969461784) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1130494775330652172) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566579) (lf 8560172030501967134728) (lf 8389566579) (lf 8389566579))) (node (node (lf 117110136283269) (lf 1135007172595253302) (lf 1071964470836330564) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 123151745400862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 141304224686273) (lf 76971720179724) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 204817) (lf 6420151563962208682000) (lf 1153052362329145452) (lf 204817)) (node (lf 532543) (lf 1008901980485697582) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1062950677531951160) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 9076626836764408348708) (lf 13356032135)) (node (lf 130304812884133) (lf 1080947480969068568) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 8855446073854818779212) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368015970476) (lf 6051162634893771505672) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1140973581) (lf 138546786885662) (lf 1153052357631524902) (lf 1140973581)) (node (lf 64324987297813) (lf 1008900880973791262) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1130537656284774412) (lf 1990867) (lf 1990867)) (node (lf 1135041812513849524) (lf 8707908112678497615880) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10268893331) (lf 1135012667535679552) (lf 108857557385286) (lf 10268893331)) (node (lf 3825639449) (lf 7527082324569524437036) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 1130511269615927332) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1153056753933271052) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 918813493921300496) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 7527172400960118521908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1062957274601717828) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 8560117993903508357140) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 9076843000750429503508) (lf 1597575)) (node (lf 8486322024707295297670) (lf 7822203192758487072784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 900819986267308086) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 1044925280483475492) (lf 11476770955)) (node (lf 131403384938639) (lf 810731501045317656) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 828747552714588168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211053) (lf 675614716802023432) (lf 7584211053) (lf 7584211053))) (node (node (lf 79724123619464) (lf 900815593925050414) (lf 1062950674377605176) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 1135006070465789982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 1130533258372415502) (lf 134705007206549) (lf 134705007206549)) (node (lf 7047159865) (lf 7231862344203410636812) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945329673) (lf 123156241842254) (lf 1071986461069115472) (lf 48929945329673)) (node (lf 1564851) (lf 954857684640317484) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 882796796832153638) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 9002839848374808018958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 828744800177422358) (lf 10000343173)) (node (lf 7046733833) (lf 7527136352371890192400) (lf 7046733833) (lf 7046733833)) (node (lf 12027736546106338197510) (lf 8855337980866691924032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 138004279394392) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 1080953530968047640) (lf 8560118003799113007142) (lf 112709673787531)) (node (lf 7583686673) (lf 900803493592891416) (lf 7583686673) (lf 7583686673)) (node (lf 100949364644900102929465358) (lf 1130537656016338952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 747672310840082440) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3556974613) (lf 954862087988478004) (lf 9076861034940148318264) (lf 3556974613)) (node (lf 135802505339063) (lf 918844280247222302) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 1044920335634071572) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719037) (lf 7231952416195958210572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269899) (lf 1080987063388209187) (lf 1108019656671527000) (lf 1269899)) (node (lf 499765) (lf 8265006131814288850990) (lf 499765) (lf 499765)) (node (lf 843811) (lf 1130538757541249062) (lf 843811) (lf 843811)) (node (lf 3375413) (lf 1107963581578280974) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 747687703466000420) (lf 2617434119)) (node (lf 1417261) (lf 9298167898639304491024) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 8855355999663247949896) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 1130537662727225452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81604190059559036492267526) (lf 112163272884254) (lf 1071947978161913894) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 9298113859841822457880) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1130511268005314572) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564533) (lf 891787498916200456) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 105564055650368) (lf 1062957271447437380) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 1080980466318344222) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027)) (node (lf 141304157569216) (lf 1044912086343942156) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 794641) (lf 7526956208386795044880) (lf 1153056760912593012) (lf 794641)) (node (lf 4228243487) (lf 8855392014166615818286) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1130537659237564472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 8707601874500905631764) (lf 3227973) (lf 3227973)))) (node (node (node (lf 84122371432583) (lf 116561319460899) (lf 882795692824231972) (lf 84122371432583)) (node (lf 1062952877763674276) (lf 7379472332187444281368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 127556839325832) (lf 1080980466318344270) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584211023) (lf 9002641686692668473352) (lf 7584211023) (lf 7584211023))) (node (node (lf 139279) (lf 878297596391964716) (lf 7305793459875714990136) (lf 139279)) (node (lf 93091568025198314593222676) (lf 819750793317302302) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610195) (lf 698140415144149006) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 9003083039456151584776) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 109964249645128) (lf 140750776565830) (lf 12282159251)) (node (lf 106115288719541) (lf 8855247897879028072492) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 137999715794980) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 738668409583337486) (lf 3227913) (lf 3227913))) (node (node (lf 1026915284114751620) (lf 1080943082922557456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 9298059832039456702516) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 7305793440084505690132) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p35781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ec84c85f125c91cf639f86f48a3f147c39e86f2a663170435a9330a6771a6431853398c2a49da99bc40108794cd684b86b521394cce200860d08794cc631d9096a65f100498d532da4821fa2995c7d70fe11eb641287aca65306140d78fd902524c72993c5d50de54c961ff85eb0a12106a954d2d11efd14ee2048473255114e629c855f0a754c8e03b925ca64313c429b531f8a16106a349c4070d254c76200843d02e24c443f6531b8c1610f21acc06701250d5e1ab839f06b114a62788528a63317c431a53178de60b8433d531590aa1e2a989c013001e060a988c8490f290c8e0388444863f0c8c1cb831ea61f1624986c5a50b5d48fe03b923ea61707a402381faa6130df41bd8a988dfb04bc0ac46f78b1216ba33dc6fd0b8e1bda33bc67b0b8a19da983c58d0eaa16ca982c86b0f6b214c3da53038dba1b8462a53018ebe16d297fc6010405146e28d8570a5fb18f434752fb813a032297cc6c70de94bde36385fd0de94bd634b86baa5e316343af52ef867e0cec1d94fc187d20d427cecfc11f393d169788f4325de3d127cfc5c30b8a1a3a7cecf9b1f3a1c647cf4fc19f821c7c38d8fbc9f833eec38e8fc0a2434474890869b223d4bce3fa88670ff93fce0d2819b1fe54bc69788f630e363d7a978c71f0e3a3da2977c7191e95448e891919923121c7488e5123a246463c38d911aa2471c7c38c9122a5db1b1c90e52eb822e03fc0858f02a5d3027407452e78e561d82972c6c70df1087e30f821ea5c7075c0e58a76a5bf0f9c928487d880e16242c584328b6f077c96f45b58b6e15542da47d590fa0e4c3ec87d4a5c30cc443b87cd90b61f3296fc1d7039629d296ec70b25b70d3c29a52d9868a14d21fec1df07f94b5e0ee81d7039629aa96ac09d01954b4e0df80ca89e713cc36952d1813a03aa967c30302b14b360f6825500514b2e4e981cf13c938ce3868e32a593183c34652c787ce0fca8dfc01d0bbd4516306843b880210ea896d1450e361c648965145a28a1c7c8df52c585ba0eca961c7110e1e449a960c1eb0c36177a95fc4770c5d4af630d80690435296e04a8065024128c61458a1c945b296c51886db1459296e36e86e114b54aee430877ca5734a6440052b78fce217c3bd52b58036008407552b38e1a38e2958c46d08a632a2957c25305454ab61e59270a5571444434880f90b6203a954c04308614a9e52392a5839a27fa366c5df0e5a1b342b852a394ba4a860e58b62a53f183c318485990d21c943b9c77310b14a762bc8732a5370ffc20c4437880210da94cc85f0fcd4a5e2ae856f09514a560cb818d03423f2a949c9d3039a276a948c2a30d214a3e69f8197030e32cc0338d5ea51b4a3464a818719254a360cb818d1a594a2e1ff85e508be1062944c19b0a162b6a943c25307654a163778744a50704bc0ad40d1890a15dc24d40cd819a004406852818b1e1074254527f8dd61b942ef4747878a195439b43fd83ae077455c41638b261d1a0aec15d0026058a1fdc1e9008217fc1878200812f0ff41ca83fa812b025c0078094a4fb0134216476d801a1db43b5527ba3ce209a93cc5f3085549de0f58341043949d61aa853705ba13c40b0519b8c2a08728c8c5f10c61449617283b29f87163c2564fbf9f7e446c88e871322493efe7df91890e2e466a7dfc71f0e2a46427d0d2751f863efc38f8fa0a4eb49d47dd87151f3549d638b87131f3949ce20381e9009e00a2250c5f9094210ca938c25304f9211642f88449a43348c6908570a4df1804027842ea4db20943f1526b8c26499a934c131076502a60df80a8902f212440b526788121112932c6190c420a9292ec40924b91bee18385ff0d961bea931c5870af62eb2930c59d0b422e828fac67d05511ffe8fa87fea4bf18f4346525d8c42111292dc61f043949660f5821ea4af04cc0c15255825e060a3fdc7fb10e6209a929c14d02a600a2928c2530551493e2c78524a49b07ac310821ea49713c429552498fbe1e1642a8784a48f0f341fc524590e61fea41fc855107d1f1e36386f28ef31de43e352438e561d1a920c8610fb948fe310821c8eeb1dd43ff523d90ca20a23d4c7e3104a1ea291dc593095d48e61e5920aa46f1f744308814a46b1f0c42d879aa46706fc07552318dba0f0439a522f8c7a19ca916c7c310b621a2915c6170d1921c643888730f7d48a612982a48c73170c38546378c6e170c31c52278b9e175434652258b86171434652238b3e47c2910c77710d9487e05586472415487630b870a909b21c4439884c90a31dd442851ff878647fa90dc74f2433479c431521790ea48564329202a427167c33f874aa4230f2c1f95203877e480a907c38523c948360f681ef0765482e1298282a41305f40d952078e560f4c3378748a40b0194048801101d5480e2c386dd0e691e6643387988f83219c3e05201860247ea8ffc5870c9e1cda8fec2dd23f7094c1e783b2a3f3161c39a469582aa06ea349c5fd086103c634985cd0d2903be077801901e147de34087050e9920ce33f859f0e0a1d2a3b4c769106617028fac85310f11ede42987b6a3e7168c3a851f18cfe1d428f7c3e70ebd47b60978028a3d713c4293486590ce21923d1c8730f4547a643d87a7905e1e9a8f3c87310e147961e483f28f3f0f3c13f47778eee1e7a8f1c487094d478632283ad0ae1) (ReplayFast.packedGroup 6 0x178607a85e10fc71fb404647dd8d8e1c2a2f0d087106a11dc3f381a920da424483e8fd90fc6417c30680630a1600e4200843d0fd221843ee85e108351f9e836938520da40b484390910c2a07ac10d828901ea4aa43f345e18bc24e1a41ac0f501221fb601e87e782163c8a005d2e51d56424c00587af8812184c23a84448f1707ac91f415f83d6466a0a4c3cb04f9002e84392e51d56424c0af800b030a0524816933920be1e2c23b909120fa1ebc046803f03363f623d7c60d00c60614200808703363f64097843d0fd221843ee87af1e4600dc992909906221bf23d7c06302323dfc14587af03051e2e0c288348293063c848400ba1264b94755815f210e002c23b909120fa052428f81ad011a00fc01e8fd91e46142c4f1852909e217c429285550b1e14cc4ef8611092e4cfc318451fa1224b947559087080240b4030851f03ce183421e87e910c21f743b5878b011a00ac01f803d1fb23c8c094850b001a02bc20b478b8802018421e87e710be204c0d793291fb2142c0e7854c8293424c9728eab210e057c005847720fa424404581490f164ce482f860d00c63c8c01b84010fda0e249988311213210f499693248fdb018c1a287af21360a3499790970fd221843ee9325213242743c7c5f10d6a4a7a3c5d09325ca3aac843815f001611dc83e81491e4600dc043808b2122100481680610a3e183421e87e90fda218442487dd0f2a4c9484c81c11fb20c441c4832502e6049c0ac451fa126417c0f586150a3d0526843815f0016022c23b907d212204647bf805d268a417c306828b26ae40b43d7838905d6052492a8fd88293017420080390a1610f43f487e70fd6218442f88550f1e204c3c581490a9a00240e780de8f5f18340f38325068a083484d87af26564cba9abc05d0802071421e931d0fd6002442a878b01bd4d160f5861524ee147e10e83430a71002e005851f0121002e005902d035a20d6049851f807e00f4998400b8016417c3068063106a3c8c28f8093007e4cc69a28fd88a3f06bc28f4431880e10c241ac03d0232024c7bf81c52651002e31b840103d6185493b821d0c6a4c648168325068617842f7909900c2426c84a86c50c164c6c3f487ed10c2212441a879502e6002c998909c82bf41b40af81a52121057e836815f0bc24d5c23b909120fa4e1e2f4938721294e3621d938b81c24e2698a87eaa70f1c5c84e909b0d6e4e0a9abc6350c2a10620afd06d02be40b49ab9384a70718443185357a1221f8e0f5861526ae087228fc1c11fb1057e836815f2709106682f822920d90d361d382a282bf421c03093831e4641b420081eb0c2a4df410e821b20fa0c9420c909126f23f6401f815f011a42441f4861507da41f479183750e3a1c5c84c909b213a17c4363851f0c621adc84a84b1092e28fc9078a2a82bf421c200937d20fa0c94030909126f23f6401f8f23006e022c0908401064a01849bc8fd91afe35f414b829f212e18241a6843d06921fa43f6886110921f743ca841b264a05cc27d9099024e0c540af47bb8c62177c12d8689055110669be907d006e18540f5821b0512100431b86350d3217bc84a849708321f8c41287bb04da0fb41695383a0da4e0c9c2c22920bd4e0e83681eb0c2a08748489383205a4d5e1a79356a707421c9c190910c2a07ac10d8289043a0fa4192937d20fa41b4200806126f23f649c292a980c2100438e9099213a17c431886990d6e1ad484a90970c1218ec21e87ef104a212c34384b925514e16836808b02323dfc1f681c514d60dd438e83f314ce0c5484c53838c2a07ac10d821d07d200f48368093012218d408c85f11efe42641f69383205a0d3c388909aa7070714598920f06ea2c4a9c0c3e506a20e5c1f9537f8c124cd29bec61526f711dc9b253798072142c094841b02e61f6c9bbc85f0f214b9608892e4a6c3101c0249360a6eb0c2c1c653738c76195a9b8c31102b94dbe31886370be611ea1a6c34d21354db62e885d300514dae19c83b28f5b1eb43f75361894a10ba972d09325ca4d742f081eb0c2a08743188635064a4d8484d824120da49dc816936b20fa17a499fd33f21294dae2389091000a421a9b0c61526c14da60be81b8869b1c5c836434986920d341d9534583823c8a972d2e5212500160c9860b00094b96972934526c718549ae535b83d60872972d35d26b64b949b3907d2122184c84a81eb043a4d5c192906d24ee4d8c81652e5a6ce41f4019909126d2417c02b822f20da4b943ee88610efa068c03e53698c264d860f5936104394d9e309847126cb17cc31a5363832601541ff803300fa1df43bd886110be1f743c893250832106c0b99099092e13ec28581271e463f64022831102c14d861a1824120d94d7e3f78687104a212a9add087048241b49ad935d8456417a002c059080210f43f387ed10be21243bd879500094d6e02c840103d6185493b821d205a0c941a1909b26361f9c3f6885f10921dec3ca90910326001603e800502e54d6601080cea68b17bc9a253578e2e426a9aad1ef07654d4e1468686a6a30d0c10e534f87fe00cc20d534d8d62183c348534b8d62497a9a4c0ab02494d1e3588690a68b4cfc3185343a64e19c29a0c6c70e761bca99fc6b721394b961ff803308364c9428592e521320c447ec533d84b60eca95dd2bb0fb94b96019841b264a)) (q (ReplayFast.packedGroup 6 0x61c7ee5259853e186c92c4837853e20da9aec38307e50fd61f283f4a6af00dc24991f989ce200c4009241253247e29a8c05d087a0a3c9c5534585ba0c629a0c61f04354cfe17284f2a673096c2ef473f8e7e19ea290c52108654cd62e6867081c7016c0715333a47e3e12924c5e9013600dc13680bb24924a6a998d225253d4cb6307934a81c70714071532b89f600e420d53298a16105a98fc5ef0c614c761888522a637162429252ff8b16129a972c09325bb00f409052cf829e04da7c2c0371f094b0e2f5841aa57b0e541ad52b9808617cc21752a980d2024a945c6110c694a160e78bfaa4fb00e499252798d6a18ba937c61126f520e641c9071045a416a92ec5b92535496e2c584a9249b15842d7523f900a1f7a903c42f085a17f4293485b90b641ba349c5210d2535ee6bc8d7b0ae147f61b68375161d47e694d85b9087513a62749098a3c3181c21d519b8c0e1ab421d84e9a57213a28a2c5ef0c5d3e16249928a90e717e4217486787d20d4a430c8550c6d217e35a863690b7090c84f48558eb6025a429c60f24bd212625a84b31f0920e6121822920c520de30d821a905f2ae40e68a74905b018c999418b83164de2412c61f25b90186030931c90471cbc8f047e78d3e1f9a410c131259d207e38692c28fb31cac94240d1898a03420fac1e503e910561ff8414882f0ffc20b4439880210e228ec4630a391e863ec87a0900f20bc4034811905e20b23fcc82f10211f5e41787f88ee31f5c3b847bd8fae1ef23c0c7d70f0113be41284ee8fdf20943f747f790a61fda3e1c85b0f851f4e43387d28edf219c3b747f590ce1fd2404c87310111f2643987c88fa321243e8480590aa20123c1c8610f051d9e42f87668b8320e42e0481d906e17022a9c8230aa5206e40e85529033207c2a948099032154a403c8210aa51f4e40d855289df202427747d1900e13ba1c9c7d307251dbe3e88392801b1dbc00647678ece00323b8c771001942763068063096a10ea21ec05d08790c8e2048322a13707a497f44f38e5a13ca84cc0632289058e3958162a12f101c93e509587ce4842250c40709411b4e2039278826f06f409b448d8e5a1b4a10dc1eb043508660f582188817102c246420383d2080a100c1e9040107f60f481fc83ff07a40ff421783d6085a216c407085910ce20384328c8b1cbc32247458e561d123a1c72b0e851d06395874085d307bc17441fb83d207ea3a4c72b0e91424e1e391f8885f101c217442b880e10aa423c073108d42460399338a10f01dc926507d880e49ba836c593240d417e02e80631ef51e561d383a106a50a1e2dd868685030a041cc82868f1b1e54424878ca05b11cc9334fd98c3a499a28ec0390a393dfe30c92669e4701ac92e4d7d8c7a19c214ec5f926c10a661f491fc843b01a40f592bd0c360a6414e821c82df0fc49ba400582de0014848871f0e2641b484d8d7d1d5701a4106421d843a35fe19b83b29afb417c116800481db023400880ec908f07ac1a7925a907b07ac1a1861f043108360f5820c901b219c406451d87fe179498f451b8a3a146a20dc3ff083520d61e883b2843f01cc0f5834f043d1f8e2fb9340887f07ac1a0923e82df05bc755420d8c3e4d420b7c245000b424c0b7861308120014223820d087e3aaa20cc1af08310836115909302de184c2048005088e083482f47cf8b1e149a3d6c613088b102421fc06b0889083603b844482df05bc02990870802424c3d68eab00ce01a4032902d20be3dfc0f3860d087e183c308909721360a4c25c832d041910fe3d68eab2126001484384470c6a17bc84a863702de01947bf806920be014c99a828b0c1a100425c87cf108e21543f5843e8f9f12e431d869f0d0d1eb684993630fc6421a3d5c8611079083610687ad087d05be8438005088e424c0b7909108b2112c3e78eab20fa417c021937b03ce018c30680930c1e18440c281ad035e425c84d902d1fb204a419681730f2a21243d5828d04191e1e42f87868fdb215442347e784da17a424b93728fc7424c0028447089e4d9483e416f82de421a20cc03f012505be3f18418801300240b747e3a1221f3e002909308b2112c755937d20f91e462238634801721cc3e78392800b002c002806b1d5601dc9ae40058016421c002806920be01947bf828b0c1a019c81680ff2122063c9ab451f8c220c2e31a85c70e15001684980050015036e1e78320800b001482f822b1d550016755851f003a01cc037879100e640b4848806f1efe147c30a908700a6007407d81931afe35f43f180db00063f64002838907160864181830b07ce0a241d98299212e12e49c5843c800b0c941a1800521351f8e2008d7f1afa01f43c087d70fe24c6c21e909b212e0d0c1c4838b04320f241f3829907660c0c06d8fd88f233dfc30a8eab210e4dbc07d902d1d563dfc84881850c2a048c3c8832504320a249bf93568f2340b47bf81c5000a426c1a189f081b700bc09480db00f9147e28f806908311dae2f7863d0d6219d22f0c32502dd10f630484b90875036e3bd885f0f221e043eb87f10efa21843b58401087a05c421c85bf01b6003228fd06d04823aaa005d09325ca3aac3d7800b01ea4b9475587e321264b94755800b0bc203d40c281ad0fce024423b851e8fcf4b947559093001617840d6818501ea010c28fc51f20f9) (q (ReplayFast.packedGroup 6 0x95c338539f8a4e148c9cec04d10e54e6e0e09000a733175433851e587ca0dfc8f25397809607ea9cac3e3038e1d3c0b286ff06a94e2e2fa81fca70f2e8c05c8c70a6ff0f941c183f6a6fb27844eb80dd13a54de62fa9375808207fa9b2c47502fa024a8f6c06d23d920d637c86f305ba20d2961c80b0a2d04c609882e8a4b301bc92c51c7813a04928c3c0711efd45be28792c29dfb4a6499b48198eea206241bc06f106d282e93580750a6d10f6300916e805f012c85940099416471c8c380091dfa00bc9b2843ca6e3003c10053658bea4a7a994c04502c14ade10d829926b549de0399276a3bb012c2ff831704014756024842ca37318040278432a3430f949075187805e282c8e386b523b945be0278430a27f0c943c54693809a1a4a879c49d0fee2062859c5f520b30c34100502580ea49aa243c4870c893f1616e83549ee3184c1914e638c2611c498c4e6185d60e1a017c0091dfa00bc50591c71cc2398c7b880470879398e50591c70056002477e822b048208dc08390f3227e42cc848804f009641648b7902500aa062403e877d2482468424993292371398673090b30bea111c0048efd045643cc30a86349cc3002411b8efc941700241228efc912b188410d41098c12016401684b30212282c21d402f80123bf4017843d846e42ca017c0091dfa10f489f802f045643ca21ec00904823bf2017d1d52342002477e8e631cc2045412291c70bea2254848820100a601dc0379059061a461c7e2902508aa00bc0c4843d14174adc03e45eb80820242258c5ff040100d616e83e906a900267318e61237200248598041006a01ac2f591c726ca43cc3c584b10c42086c14c8a0a896317ac8e38009216601048dc84b104014d962f59375238d4c962aa8536a3b3170c9334f23879e482a2f5c7af0069178606284aa831705548f5416782ee04da01ac167230e46e47918e611cc60024859919b21e601042fa8201006a062c7e281190bd63dc400485e12165062e0c591a089d3019c0d680928317398473180092166466c87985f50316461c01a80f5237212d42d484e90d321a94319860f23a9466e0208069112942762fa81fe8317062c8d04a0b83fe12c62ff84b08bc30c349ca418ba30e062c01a8081001242cc0208e631cc211e444a85f521e608042f085eb845244fa2f0c18b22de00d42238009216646e41fd830d23b240942f580390bc21f6c94c909d1f8a0464505418b88ee059e8e38009216646e438c91d90e3e0fec89f4009a37200d48cd8009023207c41408f7104ce4c940c58166a64b01942398f7f24d646848ea86a5238e1aec2348b90a337466c0b3c16720b1466e7e28009006a03d48dc805b234216a4992919b238e4d949b88451270d4dc60e28b40a6cb12d49c3519b806a03d40048fc500b646848dc85a9264a0714234919b230e01ac5a084b727154c96223847308ee461c8e3919b896a466a0c5c1650a7100260b39059237245bc0c7822121e601a411c91c70c2a4d6c192821b051208d489f803b0bda07c401a91a108ba00247e281191ee20a04255818b04ce124c0458b8a801346e422e818f006a03d40e280090fb6178420d9325204a13ec8ec81af26e1002602d878726ee002406f527d8b12149493cc55f0b5d062e8b781f11ee20a04255826709262a0201ac18b00693c8e22891a0941707047b845e18a16106a0c5c0671cc639840b390b300824e4489f824304524e5a0b3c239044208d48e390f3212244fa01ac0351ee200f42f0918700d6059c9bf91c682cf059c11690f282cf17848c3806b20b2059c7e2805b006a3dc401e91b91416111c239916f07fe1794046878b064a062c9cc90249417178479191868bc34df482c4167806a3dc401e905923720194048808d088e1784879805f1416461c30693370fd24904114913f035e409411081672166471c1fd847723b249f48b74a0b88ea08b48e345e180ca00d47b8803d011a024404e91b903d620dc8ea9379230e102423984750c421e2c014916f238e468435d821b07d20b8c3518355035e409409b81170a1613d452c42638c1e49e201ad1b9006a3f14131806501560244021804122de42cc14082670bc2042c50545e188ba4682131c0351f8a0194055810b26f2461c239847522de471c8d084ab0d5a124c52786bb045a20dc8794167848608e49b2403584c641640b3808901064e648128129006a17829ccce631cc206bc89f8235048608a48599397a38e225487945e1810603dc04d85e1272b070481248958c2a17d43c9d35b0436080414c81fe8bc3061402d81af227e07144408885048608a43b691c721e61e4c30a85e126b5059e13180f70136416402d81670a711d9e300820082cf02ac239847522de471c8d084ab07fe00dc2498f85112a27dc4ef87db02ce1d9a131c09501ee02ac82c81c1204a00fc0d7913f07da07144f98263064f0f2c1f9826b87420a0a131c0f720b207141f689f3272a42cc4f5826b04c60c9c90781fa864f0f541f383e513da27c414783270faa1d329cac0f7015607c4133828113d54e4e30081fea723019c0d6808ca71f01040fd538b9efe47529c3c7ad230d4e16035937f88ea02423d7c06b0f5d4df60b29379886a14e29bad1b9044e08c49b2d0b3227e0fec258c71923b112ae255855909614ca601c9328a6c719ac35d5361a062) (ReplayFast.packedGroup 6 0x1a0459187050e9a21d443293d92126480c9ddcb430daa50845894c3f86ba0e0c1c28b231626189c38286dd277648c260ac325040e0db485f944f22652ac68f293c5164527762cd93c4909b1c1439245038392277442681cd0a062ac251ed21b27b118be1e994128a07072c51e93fb0a0618bc61f85b50eaa0f8c2d18c41078e161c39a886323ce1d3c9e286ff182a4f8e0be91bd8b4a14dc2ab85ae904b162c2d7462f8a0618bc4124bb9818251aa412cc41078e161c39a886323ce47c461c462f8d32140c2c69427186e30e42c284c7090a168c33f91f110ea21e43e9877509da12ec25f843501a603745dc82530b4a14cc29a817d104a171c2e786c7244e18bc8de91410e3e472a412d21d104a0a9a281c50318821b5436e94570db651645f651f18b420f8c8f845038daa0f4c2c69413284e1d2461f8c370c8e30e42c284c7090a0f8c2d1867f0ea221d43fa87d309324f8c27685030a4630eaa36c6810ea151ae05e8028a8d30b7418e5427818a19bca1354678ac212b2a32c6ff2891518e2fc8430909b0734426546190c6479ca2fc5a3278951762bf872527721cd29f0d3ad093139862428498909b277473093e1109a4fea9f0c3cf07a62fb436e8c40909b277473081c915624f841ed8c390b42515c61c86d5064a0e1ca2d8c41282641b43a48c3f186e191c31384c70e0a19fc3a7884d0d5d516ea2b86d50db6516661d815524f2149aa2bc5890b1a30ec36d8c409cc327749f0835d1cc22fb41e793fb28b20f6c61c85a128ae424c620545990c6479c61c85a12789515ea098c3f0c4e512a730c9dd27c20c94730545585ae28a2a29c205065d28a61e08a28a8271634a0954518bfa10baa27c61b0431513603782a8a8971c143a793d30e4551260be8536a7c327749fd93fd2892155c2aa85730b1216340e6835d182a30ec6208381078e2fb433d86e3028e4f84a25873510d21f0c11c82fea7c30f1c1ae86370b6a1adc39a886910da1f0c3bb82ff038607c49f0544b87022fb40a3901d035e06ac77c822b21d60d0c29b544993ba4c349fd544789ea04daa22c20f01ce0a8aa09c7552825510e3aa85b4a883218c918543f8b4203740e3543b84fa307e2fd820094530bf43e188690e6927764ee8a29183e425415d943493bb27741c18a29184a27741c2838306ba307c514943aa87b0f2c9e7543b8d32168c1f1928505ae1c145e6874f286a21dc12983e70f9a0cbc1989437840a059415282a3230e50daa1cc4f10a6950de913921d0a71307e51485a307c627741e58c1f26fe0fe404b83e706ba0e146129285179a50d60e78bc8983f28a4a1a8a2913ba307c1c18385184a50c463354358eae50ce0e78c68983f319c60f83cb07e60f9461294318b464f1443a8865039e480c5fd4c1f87960fcc1f28c25183e319e0e78c6a984b073c6104c1f87960fcc1cf85a3278a21d443293d9039e318c84981550daa0c725ffc207065d28a651485b4979b0b5c3828207065e1f3443b93c4975f16349e04a298b460f8c4ee87590eb62ebc1c18385184628a43a8874f0cfe1c1460f4a2990ea21942d187590eb627745d78383070a308c1f7835d0796072c5148bff077e309431388770ee61f3443a83e30e0a0b5c3b782bb06620cbc391824b179a059410286e1054a0a8c63385a509e2461c29a4a29878e161c90187371452191c3268bf7018a482c141942f8242049412a8c6580fe03ca611cc6d18462ff490b93c4975f1d6c3ac85a307962ebc63683f3073e0f9461193c510ea219484992030daa1b6c5fe831d02aa31925d7d0950b460f8c5d794190ea12ebe3ac887510ca0aec84a83cb179a424c90186d50db62ebc5e3942da41e50ae0aa839f063950a624284bea84f493425654258b061934a11c3c70e6d50860aa831ca83f189c391541d80de00a2a0cc6810cfe2f1255ec5c7273127760e4940f0392505c56283cb07c6168c0e589dd157a4f3c15d8a8e957b50643ac8ac7078e161c3a8887510ca480c849873715361b6c323864d15822af42c480c5095a04840928f230912506e03280f2a83319fc55f54178392503ca0ac75b0b69504e3349242a82316249e0540f839e2b0aa06c86d102216aa94ed3c50db621d4432929ca8170dbc38293c50db615149ea54098242049413e93b780ca4edaa03c66b280b031414154038afe48c2a00c3110cf54ffe03a9254a7fb4ff40ec81cd14d94ff655881c916614fee0e781cd18794fe65a3864d167d4fde1f083e316054fd61e693ce8fff1ffc25d53f38b3e121432153f183e209f29f7c6850ea14fb60a39028a7d70b5c1e086dd246204fc91682fca7d321d49f3c8652461190e3a887ff097d029e053864308154f9619083a704fd4f8e20793e30c8e12629f1c40f20fa126c9f0c0ab05014f7e05581c2a7bb1c1436d859f07ba1d3c90c9092a7b715fc36d8734a7b31b6c84953d795ba07245af53d58e4a4f4e3b988768faf1f5c43d53d1900e21ea288c80f0a214f3e1f383f8a79b0f9c15453cb8f7e4f268f393c4a78f167c9e2c3dd27871c143a753c18b4a16c29dfc3bd0afa02e49dec14703854eee39193b98ee621a29dbc04101254ed60e48b50a767072457c53b183922d9a9d7c61d08894eb63eb886ca75717fc0fe53a990d24e9e3b98728a0a73eec0e29052a74b072457253a390d61fdc24e53a184fa)))) (q (q (ReplayFast.packedGroup 6 0x21541578b90984b0c0c281859716d62e3ca0a8b8f0b6a1d642d18c3f18452b162c68ac4984319f410283e705492e3ea198b8f072e0e541e4928518ce50c46128bc98706480c43183e30b4652325c7d433171e30841f381cf055e2f229e5c61f0431308661f83f3241e0d7494283bd039e31ac61086dd0b460b5c0f993cb05f550ce5c79433079a30fc3ab8097279e0fe41c283d5250a50d461283bd0b46523aa4ad2590245524e37182fca92313e409b548da3ce5232a47c24d151d522601f8090a90f0f343ac937ea84f0f349215419879a2e4e3ac83f896eb15cc2d74b6b8b2e140c1819427058a2dd415d8b6a96eb0f8ca0c8b9323ea2dd436e909310c651ac5c654198d320f343ac93cf01e218dca0c9480a90701bc10b54818c4e47328f9c3e323e551de3ae8096a84f0b145c7541790ba1ca2a07c383258d4f4e1de81f306ea0bfa9aec5fb03fd2e3e0e78b8ea3eb0f9c9074ac787864efc37187a110de51ba562c75924852afe2c18736951f1c1416b87d50e9d29fe10783888b2f2b1428183030b2e072453f8a8f158e47fc43191e723e22afa547c3cd0eb24f3c15a8a8e958b140c8fa81c9158947d6a0b8502a3d31c949e9874e9cab47a40e34b4981a647d2591c3e717952ac62fd81fc8b2f0724a0743938f9a0e4a281c503166251dc5a3859706ba2ac4a418a6c9563165c1ae9477168e140c59894810b2e51dc5a38e551692140c598857906ba166c1ba8b1307922ac443a886526b90bb617681c28b2f522443487c310c6479c1818503166239545a49477168e509c2cb8b450b362bbc5369487278a2c8c1f283c507e6483c1cb8b1303e61b7417d838f291b1d3ca45c6ff02fa0d52a44d477168e140c598830315de39545a4942714da165c5a294870af248c458983c926b9521e2bc83c5070a0e0c5898b2305ae07cc36e9231290b48b417d459794da2bbc1e2875b10aa0e141c18b1316460b5c0f986dd05f61efc3e191e710d251bc59f858b0b66165c9e25427a8ee2d1c2818b31284e520e0ed948190aa2d12a3ad46f2442070aa13c30315de39545a485031662509c591837f29022c4c3e186dd10d2424aa13c503166251dc5a3948306062bbc72a8b49078a1c14a138b13079252143ad9474a90b4f3c1578b02a84f04fc36e82d7284d52061e2837f29022c4c09f86dd05fd520e2a48545168a2d0c3ad9410a9030dfc0f98b12a8ef0c0ca3b547f85ae0d9417d547d8eee070a72ac30315de0f0c72a54798eae025a72ac503166239541819478a8f715d429f85aaa8f31d5c5a39477858a2bbaa39c1fd0bfe17ec3a4544f870a025a72ace550a062cc41e681630cce513c5a38b0328e618dc313947181e24732a27d3f5166139562818b3f289e21d4a388b4516621d641e68e5516460f7438283f907ce2c0c3a694738d0a2d02a38d44f10ea140c59881db14da0f3461f89dd1645513e1818aef0172140c59887f528e21d643ab8b45168e15dc32884db289d51c63cc830315de140c59883cd012e51c43a2858d0b222d145a181db277e29b41c28b12a8e30c0c577850316620f3404b87c10daa51c453694730b1a51d60ed8b44a8e70c0c577850316620f34a398b450daa1f042818b3106062bbc04b947103b629b2a39c6d50f821e641e68759017216140e1809728e229b409f814116261f645a1547186ba4dfc1c28b2316260b5c0f982faa8df19542c18738a8d7479c91154598b061d1aa2bc39104c20beaa27c49d090a2d02a24c38f05f950de242849c8a070c0c1608aee86070c0c1f5850327f9509e17e872510bb1de442e4c15841e3f02281c3030a0630541678b46a82719ec8e04c158a06504c60a8b48a8270c0c28183d3282607845a24c158a060c0c0f08b45261a16245a193d910c6479c60a53f98cca4fae32e85de982b15542ab83d7182a4faa9fbc08502494fae3a793c50dfe512459153bb8daa424a9b0c3d70e9d30562cf8b408607140c59883cb06062d140ed8a6d187e2c8c1ee859b0af61c143a7887510ca30545a3935d070a4d845898b0324064f3c3ab8b48a6bb025c1f98757073e2d24918909327b24eea60ac50306062d1459883cb03b629b461f8b230b361a649ae83e716061a049b086370c4e30529b0c3dd06ba0e145e68b12a6bb140c5988303168a076c53686990b360f2c61f8b2307ba1c143a788770f9a21d41f9920f06ba2c4c1df82d70ede0cbc1989457049650da61fc3e526b90c0e2818b3107960c0c5a48759282616345a387450daa30fc5918e5587ca0fe261fd43d16061a049fb87050e9a21dc3b9809706ba507a181c5031662509c2c383c707960c0c84a83f310aa2c0c9fb83e5168e1a0459187050e9a21d443287370c8e4fe406283268607140c5988c3f14da161c1ae944f168e0c0c591837f16261b74918862710d21dcc3948545261e2d0a181c503289e2d1c1ae8b31284e30fc536832507ba1c149f58b130c6e189ca2c83ef28ae4d841028303041a187c037870b244e4b7a181c35d1cae39548fd82d506060cbc80f87c90336215c393536184a60a8c15280e7244e487472b8e5521da47ec11083030602495c9b05459a87a515e15d8b02a89f140ca0a8b30a7d7161c9f54c3f987e50545a354278a062cc44fa81d714da30fc5a3875b287a0ae45814c3f8b0e0f2c61f909507e62c0c9fb839f07ca) (ReplayFast.packedGroup 6 0x17d42b783ad074608ac1208db31bae185410d86c30bbe191441b87ba8f7b08dc65b4791813603dc05d419d87360eb414193fd033a1e443de826d0ade15745b684ad19561254087882296db1ef4021803f16da2e5e0e08d3496db15742b78043095e00fc020826d092e07046978d3b0d56043c5cd8a0d010e2e2c11084491a6234dc30d928504351ef62b7855d1916010c020803f095e4feca468ccb19ba15742b58ce70a4a142c5cb47918f220674727824519d6183c67593fd002a005c1cd83ad05060e8c11582370482335466887bd043617d45b64e4f837e03cc14f822b19a91e463c88e4f092a09147134e4f8ade1574256810704da01ec1cd83ad0506208e0928a0c8f2308dc3c8807b286a09b49fe839b075a0a0c2b781bd0aba15ac0df9273009617d42578241104607f4295822b1b3e34c46dd84970a1e2e5a411c22b1b351e46120819d0c1e041c13693fd002a005c1cd83ad05060e8c41b821b104617d43c88b6d8baa1eea411c83700f60e6c1d682830ade1574256811f000a12545064791906e183c00b81bd037e49cc2fa92c10d86341c6e284970f224922361c3a90ad60834a53419da7fa005400b839b075a0a0c2b78565074615741d4856b10462db4152949d046e091412087bd033a363472786c31bb51ef61d4856b19a233ac66c86c38bea185410694aa833b15742b793fd0aca15ac41183ad07462db4152949d046e0914120819d095e00ac00a801707360a0c08386c3291a09b42b2856b141a1ef46e28de7294710fc421c20d0a6d1ef61368af10d3e1f9c42187bd295124260e08d3e8d871b0c6f985e90fce125c227883b908249b494d46c38c121004136863b0c2a528c6b88dc50bea17a43f384970bbe20ec48486c30ed1528e848820d294552ae2ef94a783fa1232a51c565086a398e2b5853c833b005400b83a90ad6013c0268cd11b0a35c469786150be608340ce85df091a4c6473184471af20424002549d875a0e8c5b682a50aba15942b7856b10464ff400a80170752529ca51840f293a08e411a8cb3193e18542f99091041a177c2468e630a69528ea538c8b04da0e6c1d6828327fa0e8c5b682a929461a7c2b7855d037e12bc65187e7092e210c57887bd01d652a614480f5039a0b4aa53c39b075a0a0c9fe856f0aba010c02084af27f6529c042948d15e2072454054a7837e0eb41d18b6d01d60aa2a51ccf3197600fca51549da93a013c0218c96a93b328c0208d74a9370d04989419d837a06140ce81891ae2353c1a0818296db526c5b6949d2943325ca1a8245043618546c2549d96da526ca1a82370472086c30a8cb296db526c5b68cd104720884675949f19a92db62ae856f27fa010c257839b075a0a0ca4d94a127f6010c5b6949d1ae92db6021823904422db424b8df3293e367aa50cd8d04720884a5054a581e63482a4dd3fd0096526c67994a38382351aa50cdb71c9e527e30a821aa93715742b781bf037a49cc25793fd00820e6c1d682832936322c1158cd5043618541228ceaa93709b4a4d949d892e2db65b686851729526e651822b1b3e086c30a82451be552662368deaa7f752649fd8ceea933099c1368d88a92f525c147828b1b6d525e2b785650aba15ac681948f851a3482a06c1bf01e524360de81bf12194ff6a06839b075a0a0c0de81bf27fa09a4136890d19a14ff6a06839b075a0a0c2b7855d27fa12bca46890a921b07fc0f485c90051242e0de81bf12162434014548da91a12542488cdca91b338c24b8deaa863072445453fd87360eb414193fd037a06fc939943128b750cc23b9435a86a088411b8c9aa86b35b41158c96a86750cc11c822d1ad950ce6c282211b5d50c60df81bd080e00a42e5856f0aba50caa06c39b075a0a0c9fe81bd037e36cca06802903d250c2a19c4ad085d50361cd83ad05064ff46d9940d286308846c4540d8b9207fa9fec56f037a15740df81eb0052101c2e484af27fa33bca0681ff1b1150362038df704ce24342498e2aa7fb15742b78407095e4ff42ae856f080e12bc134890d281a33742488ce2a81b101ca0653fd8b92101c9fe826d121a503624b84951bd54ff60ff8cd091ff06f40df88ff11fa00a29fdc26919a11f662c883d10fb107f618781fca50b1a2c933465b8cb6198c2ef46418e5e19042b8522d83da07ac1514e558cce164c278841d184a148c8f1927e98db166c2bd87d298cf13c42924c3b84b20aa2330c577286d196633086590bbd30e637386ed0bbd30de2e785c30df130963158c23888211e22b0c5670ac214da5fec1df17db073c4f945979146075445c43038b2e0c0c9fe450387c63952181c5970a060c0c9fd4b91a62e0c625c2ceb1214e08cc83242aba45a0bfa153c2ab07420a9a3a3c577281a1d1a181c5970a060c0c0e68b85261a15cc2c58c370b1a31042c48c3b0caa02e41e18b9110c621ac43687f70eee070c61c85a1090a14164048505093d2f2e055811c9723161c1e181cd0e6a48c4a2d8bec971f1bfc1a94b6b81a6071a3cac79505492d260bd81b89647163498645978a060c0c2cb8b6b171e2c8ca0a83c9079a0e641ca8397171e2ff45c88b49055e2f2a5fec3f10b692d266368bfd2406218c2d18c230f46479c9ca8b4923e52c8e18185030b2e2dac5c78c25070a319c42a8b23241d319e2cb83030a062dac5c78c25070a)) (q (ReplayFast.packedGroup 6 0x15424980bb09ca015c6f38455020e06741d6839b04fa1df4358822b0482367c3bdcdc5005e42443bd477d833a526401580ad0bde294c08f8c5d0c6113960ce86990d4a214c6fd40bb80ae01542479499005602b40ce83ad037a0e6c0df927304fa1dac05d93870d4a0a1e11b8d8c817706fc0de92730ade15942ae856b082e1adc0df81bd24e6115405d82671b2d02ee0df81bd24e6101c2b2855d121e2e3401484210b5a2e7c11b8ba10a7e360202bc055091e526401580ad033a0eb40de839b037e322c6538493194649cc13e8c970ed6099c65d86a5096632bc5d14055833a526401580ad037a06fc02a8c8b00ae325c9398ca3265a0a1a003c449006e139c9ab8803000e1e0c05d4287994e112401b810f037e32ec35284b30c124d442dc8c8f100620040799241108a0a24143929a80af01540159499015a15942b581f1046a50d402b8c9e80ab00ac2b781bd0aca15742b581bf00aa11542308de724e6105e11b8d7a80ab041c0ce9499005602b42f781bd037e01546708059045608dc66a8cd124e652bca588cdd0d321ac48fc8325896633ca0b9c4b51c9e331a02ac237293200ac05685650ad60154a1a94a900af4244106853c80ab041ca4c802b015a0154016822b0482368c6e4861526b6424401783251aae05cc69b4055837e06f49398055005a041ca4c802b015a016402b87e90fd61fc49208783100a1e043c8807d045609040c284e5096607f420b84fb02824ff43be41fd9bf607f4685477d96da34c441b8cfc89cb076c272405780aa041ca4c802b015a0674120805683fb20dc6cf405780b206fc0de9273005a015c0fe877d0f0a426421d925d1b3d1e1625984b5265a15bc1d68565074615742b581bf054a52923bec02f00b206fc0de9273005a17bc30a935b212252bc19286990d621dec9ab84b316da05cc6b2477b9bf634d46aa8189021107f60178059037e06f493987e50f0201f4115877b041a07f49978e008ef734c40cf8daa83fb01643f2878100fa17bc30a909103fa12cca5786b1297a2db20fed33b23f1015e02c81bf037a49cc0168dc50456366c02b880303fa1f7c3c287911a0e20dc6ed85b98d4a12cc27341fd837e06f49398dc5253616e4a464057a4821e0c94d87910b72341c21d88370966376a02ac02d020e0674a4c802b015a17bc2b781bd0aba06fc12f826700aa1df43bd877f24824a64402824100ae49cc254876b037e06f4939890d009625e435284e7096637246f38d3703fa45bc70d49799bf62db46ed916f03fa399a02bc56f0aca15742b58d7b1ae20164a1a820d265e364a02ad499005602b44bc805900ae01546d18d57212209046e4497984ce00b40839499005602b403e822b048225e46d18d791b9242440178d57031234da4bcc2c50482099c0839499005602b40ce81bd037e2fdc2738801253210ec304897924e64cb46c64bf7848208ac13381bd037e12cc25a897924e635b46c694a1053e34024bcc26704be526401580ad033a15bc2ae84a90ed625e45b6cd8d1bb600bc6a3497984be11ec09c8141027e2db2056c56f037a15740df8ceb1966389c707802d020e115420080591bc62fdc1338d8503d249cc254847d1be625e44bd80ad0052012c69f913f0efa01f41158241030a06246d794b51ba544fe920876d027a105a5fbcceb1966389c70781071bc6016422a802d0ade06f42ae81bf046e36140f49273095211f46f98b8b12f600a402581f71a7e2fdc09f814700fa4aec20b4de3837a06fc2498df324e62f3e11b8d84805752645e78de3005633ac0df81bd081207ac014804d121100aea4c8de31c4e32cc08381bf037a10245e781eb005200ac6f98461046e36140258d3f26ee357c89f8172a6ef10fca5b417380aa04a40c4807d0ef64ddc0b94de3979e15942b594a3033a530ca6286b70482378aa62cbcf0c424c7c0ce54c3833a17bc5e78621298332bc31854bfa51614daa5cc17d036d32be35b8cc2979f52fc64d8cab191652e40ce856f075a06f41d1855d0ad606fc1149435193e49cc01784a91946324c2928caf0926142c99682a519760a345e754bfa97215bc0de855d0ad606fc083822b048250d466a8da71b3649cc01784a91b3e14946988dab0926142c0928a4ca97b06246b254bb9b4e367c6b6849304ce2e2aa5cd499196608ac6d754b78482374aa5ad49b1abd52ce152940ca96300b40198cdca95f185431854ad9712073c57654a9846e09046b84031806200b466854a7994e11346515499a94e06f40df94a924e652b42339498a95b32ac22f8ca2a9530914a4e54a7848a529a083c115020e338aa53d4a919761a8ca538ca3191632ac7c28493021e1f7c40284e7096e323ca55c12524654d4604d80f709724d42a54c19d0c7a330c359822d1936186c34654a7837a06fc939949d8472325a92fc61924bd523602c9336a7fb06f4025815aa7f718f4960536d914e0734459531d837a15742b5815b263a0562942c3430e1549262b2856b086a14d277ec1f704f9375e47581cd12d5018e031860d1df9350e0de81bf26d931761d683a3037e183c30a82a501e52db62f7855d0ad631745fb852b0dde4c642e686788d8706742f78634833b4ff40ce8cef0d861eec65b4823821e124c50647bb807e07046a146c3833a0e6c1d6828327fa005400b86c3048a392a361c2371b12) (q (ReplayFast.packedGroup 6 0x221c0e688928ef72ff45224325860600c61928031089a118c70543259bce37cc22b8dee806300c470741fd8b92172c01440ad839207640ed8b388063112c71e402b833a02b40fe802b265a389a015c02b006207f419282431b9a08341fd8e331c6d19d627d814127fa34ea192c5b903fb00ac01881eb0ed619d43f881fd08a6117c6f341fd8fe219d401880ad0c36086c1448325021e19f401581eb0ed608143bd8de703fa181c02e809b096a4e323bdc1bf037a00c40f5877b005202b441b8325021e15bc2ae802b0ed612a42498121112d1dee3f886750d5a0674018802b03d61dac056932d106e0c9408780410ef6124c7c287df100a139c11c8d01096a35e23f8c675006200ac0f58325037a06fc2048029008200fc11c81c11a5d1dee02088448ceb0674018856f0aba00ac0f5876b095202b49968837064a043c0de81bf1be6124c33a8409005200fc48446759a321dac6f981bd037e383c22484b5131a316c525808700510c96056819d064a4cb46754325806202b441b8cc7020600ac0f581bd037e0c9402080290812338425a812111350c9611c8cd0850f00fc0b040ad850e00ac01881eb037a06fc0568e27064a102401480410b7308e40024325850e02b47138e2f005600c40f5876b1bd6338c0de81bf1c0e11349a88d1301d60c0c043808b1a8600a49ad81bd0aca070469d815b02b21bdc8f2877a815b00ac01881eb0ed606740de81bf015a17ec02082011a8600a49ad840923ca16e433a8493064a1df233ac4090cea1df647281cd12c516e62b7855d0952237c0e6895c815b00ac0188287015a15bc2ae81eb0ed612a40ce83ad073609f42dc877d0c421fc44228823010e499a3bec56f0aba12a43be8b95108a124c3f848459be608e46ba477d864a19d42498823010e2e2c224845f1c1d19d66f384b31bf516e60de81bf0052242c2e485d70cf219d448886bf098a1d5448a40ad84be105c056877c882f010448640ad83d61dac20b80ad08be33ac1338d84815b07ac2b2856b0b7202b43f882671b0a090ca518d708b731dac20b85b90fe3334411c8cea8b73043c13384931b0a363499985b88f0b1124181477d99c6099c0024417882e3372348c08b0c690a1e1d683a300621854015821b055206742ae81eb037a15940df80eb050e021c04580290b5e1a443bdc77b03b24db2003c493000d1dee46c86c3839e25ba348c5ef07360e8c1fc84e58d6e18c2143c0310c2a1b0a018c4e5006102b62b785650aba15ac67082671af500c61d680ad033a0e8c1518031292e50cc05dc63d269900c605d83a3075a0a8c018839b015a09f401582870ba623f413380b91af224848169296850f00c4056802b0ed61a4422394330ade15942ae856b24d60a1a3b5c1bd037e101c02180288d2302ec1d68031073602b413e802b0ade15942ae856b095250cc3488475050f0a1c6d14691a86615bc2b2855d0ad649aca5d8287844235ea05dc0ad050d00c6056828707460eb427282a30ade02ec1cd80ad04fa00c4015819d0aba1dac3bd84a90d22124c3be878504ce2e2c04388228f0b043c6b6905f1a02183425a809b05164e323bec1bd037e00a4485877d13111dee1d183ad05461dac0de81bf0086350c01485d90ef61a5ca4b477d84ce12d4680477ba8b6247a3b5c1bd037e112434880431a8600a42ec876b268e525c47e892504ce2122348cd751a16367c13384b505162dba272c0ad09ca1a44a19476b88a6114471e4691833a0e6c1d680ad04fa00ac2f78c5d0ed61ac495f929689cb0eb41d194b2850f33541108cd081770a1c1cd83ad015a09f40ce856f0aba101c25483a3281a02ec152441784ce35d2143c39b075a02b413e819d0ade157420384a900620e8c1518287082e525c05dc76b286502b6018802b033a15bc1d681bd074615740df81e924e601042548d43005202b405d82a3050e043c20b949725fa1a6435884e51b5e340c6cf8453096a01749ab44e5851608b468c44179246249c24984b51a150a1e66a8cc702e712d41458926817700c40df81bd24e615bc2ae84a903d200ac0208029015a067405d8cdd089248cc181808b0aca157467385af0b52041e45e81c911dd02ee0df81bd03d2010401492730bf602ec6cf8041020e08041868b96820f08a46e240bb821e124c224889711be25ec04581c9116902b6204802b07360e8c6708de70926237c0e081c9039a34dc45a895d035e0fca02bc1e9008200a2018cda719c608b411082291c4e00146e6802f00610156a1888c28063070469d402b875a0e8c0df802b006232ac703810700aa38bc02b82a51b4e03cc146811f1a2612e450e4057a93200ac056861500aa0eb41d1821b29560aa202ac19d293200ac99680ac8063015c0188055293200ac056819d01760a1c20b849319c205cc19244179bce12cc25a8dfb1a1618f4358860f0d220a7c1158d9e850f015402b80310176123ca4c802b015a06742b783ad037a0e6c2b2855d0ad606fc939827d0ed6105c2598286864b0c946704031837a06fc0189273296102ee02b802b0176338422a8107033a526405684e50c0a18249a58cf289cb016421d822b046e09043f88cd519a233643c0802f212201f46658189199d02ee02b8055091e526401580ad033a124c05d8de708aa13943b5822b046e09046cf877b1ae91396a4c802b015a) (ReplayFast.packedGroup 6 0x5f40da40bb8352023202bc057075a0e8c47281fd00ca01a415180bb00fe165c6a98d071b3603fc0e2828b13d9165e0fe80bb00fe015c1d483a311ca01a41a8806507360fcc33a8597038a03fc4f9836713e1165e1148d0281770e8c0fe8065075a01a4151806b001e015c1cd83f3172a165c04a81210b6650cc31980bb122118ce6d382291b9916ce2fd827903fd165e1d1805707360fcc2b281fd25ae157404085af0ef507f61d1805707360fcc2b2855d005600f40fe8093011a111c2d78597082f1b0c48741fd805600f40fe8d43082e0e8c02b839b07e606f42b2855d037e242c01481eb2866210c048863313121adc35885b324d623843de88b5121a12e4717490b8746015c1cd83f30aba242c98686c3839a1b0a485c55d261a243a3dec0570f7a3722472c1bd037e019c015803d082e2394a1981eb108e00a420485650ad614ca472c067005600f40fe8d430746015c1cd83f3037a15942ae8a1f0306024c04688e526ca262442385af265a18c45ca86b7121622d250fc067005600f40fe8d430746015c1cd83f3108618d2487c8d903c223ba421c1bd0aca15740df808b0b5e1dec4878a1f0052072c47747bd8ade15942ae856b005608d420b8d7a8ceb08a46a840578aca15ac33a81ad0f7a210c02b490f83be1dea02bc675035a15942b5890f00ae17bc23a94be80af1ef4487840900ae50ca50fc89d039623aa4c4c1190055243e33a81ad10891ef633a81ad00d6211233ac3ad074615742b58675121e0194034806b00ce0a8c6a88cff1aae08b4110828b1abe353c9969379005e0fec6b287bd1a5a35a429584b91aaa258e2878bd4921f19d40de802b007a024c6a18417121e11dc98e896303060d1447249638ad6157429285650b5e356c6aa8d5d1a5a16a4944490fa86649dc6a782391abd105e13c841691cb15942b584750a6519d633a800f007a00aa46fd2d7252507f60de81bf03f919d633a806b02ca211233ac67502ca15942b5809311be50cc23a853491bf05940de85650ad606fc0f5820d0052102429e489ba51614f233ac3ad074617ec10081ff061a09e4411802b00ca01a4151867511361ef623b92b90cd618da33ac2790056019403583a3075a01a41518823061a0fec2ae856b0a56237c99687bd292e020450f89d7143a244433a48df805601941d183ad00d20a8c411889b9136237c040937d251e061c1168d3091bf296c01547bd875a0e6ca0480948f7706b4a4d9390823f047c715477d875a0e6c0df80cb019a011c13f4173889e10ea08fc77d0f7a05cc6c4811f060611dc11c8e4a823f1eec3de811f19de01243be847300d62e5a3bec77d02e6047c67783ad073609fc091819c8f7b05cc6c4811f19de15bc2ae84a70f7a0eb41cd81bf007a09fc067477d82e6362408f8cef075a0e6c13f819d02321ef20cec56f0aba06fc06680c90092129a0b9c11f19de15bc0de855d037e011c0ce8db30efa49cc25392d302e6046446f4173823e33bc0df8047037a1df40f480290812384c0ce8db3075a0e8c68e82a302e51df63be89891ac51df64878e130efa06746d983ad074605944728d1d096a0a8c08189631461239603288e4931306746d9806711bd258e1d683a301a612d41458079054602045e2490f80d6239665b819d17451df63be8cb708d639023bec77d00d61eee70984511c811df608f8cef008e07a40de81bf24e600a42048df70892384a0cec19d00ee01cc422419d833a06fc0de81e9023e33bc02380290812384c68e84b511ca17246a1820126b607348f28962833b047c67781bf008e06f40f480290812384c2e48d43106e080472d935b096647943be411f8156047c68e87bb033a237e1158cb68f7736cc037802a833b047c68e80ab16dd015e0de81bf00ad047e0de81bf023e32dc0ce8db30f7612dc25a8e5b1c26102430c806b24ce11d472588df005207a45c548df80822e2a3ddc11f196e15942b587bb00d6019c29a47bb823e32dc2b7855d015612b40de81bf11be37dc24989890f75237e05583ad037a0e6c0df876b24e6262414280b9121d067608f8cb7015601a40ce47bb931a1eec014411f81f2034c2b7855d015612b41d6839b00f62e8c0158283023e01dc46f8e12974708ac6d94b9f861a149a5cbcd4324cd2e565c68b3503922ad25c6c1d9039a29c246fc4b511bd2e2e1138d8896df01940ce4b6d801e03ca525d23f2535267e0e78b3292f701bc0794979844e00124aec1c913f924962c39422924708ac6e04921845636da48fc12501dd242e1d683a30552525c4858e6d09723882488c8b5121b12dc25a8e1691c323844af81d5133d242e5828bbd03aa2f5a2cbc1bd037e0c0c043808b0052165c484c8b1039223522cbc1d90b2d225603b889491bf283c05c8a4a916b15bc2b2855d0ad6344c69084b31a1d226e68c822d1a051dee3bd81e1039a27f2429c22b048a36ba424c02b001e2124647806f11360e6c1d6885305064274a1a4853913600ac4248c8f00e201b42f788530c22530244dc02b1092323c0378897993608b465948538aca398a424c02b1092329c03a8c9500ee326c14583a301a60eb415188529127529c659485381a6208c08d81c513d92126645802b001e49240398c9b286a08b411481c11966327c8598c92908b15942b58534904700ac088810b01fe322c0328cc68fe3))))) (q (q (q (ReplayFast.packedGroup 6 0x485690a87a4a53b051ca494e179c2e480a661c61519854a5e37f8536a527170c37a528f8b0e49ce9f4945e8ecf013c3b3525d8be21bd2927d23505f928a62c38a28a4930a0c13f9247808e12c2919c023002a032a900cdeb0ec947de0238045063146fe1f38848a2df0f5c911513fa3ce4d82896c2a9054a01bc96850b3a95e0a92843cbab210e2e0a84dc3d10dde16443a450878c4e2e8a71ec42702ae493a257c58f095e159c2954c639c7a010418c4ac39586152c2a28c6295872b6c2a08ac2a0bf17c437985cf0c6139b61e492c69ccf195463b4e63888211fa72dc5f50be20c7a0afc06902bd393e2788e4b883a493a720c1ed03d60a9271ec3191bee07fa71bd30504dd38ce9118b569c5f1cbc99e4e2b852e3f02713c4f10b1e107429145cd8bde18c42e686729c4337341534e1b9c1e01cc1514e1790c6384e2cf93c899771cb465d4e0f85520a8c705c61b26b5381e36b87689c031b1c31c86f29bf747943b04df7863217fc18e4df3863617ec4e24def878a4f6a6f5c5930cce1d226f3d1e71215378e036818285230f648f387c90522002a6edc7530d0a2e826e9c5810282151428c4dcd8c3e1c2a35cc5f70be21ae26e4ceb91d4a08f47604dc58aaa14926e0c5690ab614926adcd89007a356a321c59f0c8536de0328069054530560bc8c14860f0e9c183827e9b670dec1be8ab89b5f1cac1e78c9b04fe157418787489b570f648fb4da7886646e4024827c9b470db41be8aac9adb18446b6870a9b3f0904122822b217d366e33f8c4e9b2f3bec11c8eb69b270f74a354d8d85ba0d42094c12904f9362601e808c9b0b32841218cb49b031bcc18d4d7b80ce060a6bcc6f3064135d6308870a9ae321ec4854d6d8b8e18c26b4c685190103b603280ec9acb1d4c3428c4e9ac701a49a04d5f85520a8c30d8d5d80d24d6a6adc0190195355e0b483309aab4f2c843821700e614e26a9c3bb0e69354612983d10cd21d24187827e85230a443a64d4f870207f26a3c66b0501058e33381629a77167c9f74d378092149269ac06500da06ca698c1ef19b934be24b91009a5b1554a334d218e5e095c1d94d1d80ca024268cc1bb036a019c048429187220a441974d13837a0b7c8fd4d0f83ee054418f4d0b8db61514a2e4c95a8b24eb464a4d0783e20c62681d221212534060fb92d48b2b16542b84cff8de60c72649c0b30fee324a67ec58f194d33ce20e84aa992b160c32a8c9499df18f413f4ceb86d22caa673c3a707320eb46674ce3874e0e6418d4ce185c212324e2c31b063a012c0ff49c1938227142ef4b998c9e2e6266ec2df005133661e791fb241a0b842ef4c8b8b1e10746458522993f055464f4cd5854a330c154419d8aba15bc0ce84ac99a301242404ccfa41a4ce41d94ccb808e4272663c06f0419330e037935a99770b841d94285850a0c8264dc3cf193532de0fc828092f343844bc9198996701242194caf80d2085a655c253079e01dc900827c994f10742534ca383ee0a0264fc41d0a51326e13f830186020eca64bc30d0501325605a8c93899250da647c2570c89322e2b384a6957f193455f4c5d82aa14a25fec92103fe01042404285874e0a125fbc25304fd2f3e344868b0bbd2e8e1ee944a972f11249ab4b8b877a515a5b7c59b25392b161f0946c8cc3131433047838f06529a084c455021113be20284ee8fa310143e8490b8b46242a52dc03922dd28c61e2946e943f17d4100498989721a7c304828f0c761a1a491d12d0e1a1c54389912a840717ec10145218bfa1482490c04f2725247e1e68ac4922311dc95c490f809e426a486d07d053a09f2485c3e30e9d23961e881550dde0c72470c58b0b5922d61d0839504fd21263ab92468aa712142be855290870a94154809d28391ef61dd93da866b19bc0b14203808e09e41014333866a0e3c1994521809a14823c8ce8504423a0a04dc1bd037e026a3c4c5f726851e0e22d84671bcd1dfe03680f28ceb073462345bf80ca26220b9c0c50ce104a633580ca823f007c8df409b83d2011c0144079801e48ca03bc11f005b01e402b8853013616cc015807700f2015c04d85b300561ef4429806f00e615942b582451a3204a401686750a7904a670784b51c4d026e1228bce80af01e402b8849196616cca4e402d8c7a01e41d4856b10a6186c3de9277048a08dc7078d191abe3614200805901fa17ec2d9802b19d6007c007802d01364b0410081ff061a0c3c12f8d3f091a0624094883d051203843c493150f061db43f5877f0f2216fc0b9807d091e37cc223907c8f7b0914a5b407980f2210c2f787bd0b6600ac2b2856b2516110c29a407980f2210e02b87bd0b662124015807300ea01b49968921116a210c1158da2916b08ac6814843805601b41d18073075a0a8c41184b9292e046c50e40798f7a16cc0158057075a0e8c42186130c2a183c03c82a5123d210e3de85b30056003c84e85ef0402007c02b884907460ea44218355116a18c435b8922916b0eb41d1806f04324cb4154484383d217bc1d4856b061e12349f586308b67011c2d947bd80ae50d430a87bd09ca330a3dec057286a08dc30a8d9709cb17bc2724675875a0e8c41e944d041918ce33a863319650476022811c8d8718a418146758cea36bc1128d848ceb08cc11f8d6c8c67326c1138c968b2f383c2278df283fb) (ReplayFast.packedGroup 6 0x19443278a508003112424885e90876000494d411d807e047241dc30f248d0ea61d483a306a11f9e24b803710761f9aa9acecb214b063c74d41f5807607d2842d085216e1424852553390ea21944925531a4324d82a2bd457181d54be33f8ad8aa5b088c75e552b827214a28edc5a5287145c68b891daaa5354a47588ecf04463b0aa94d529047608bc8325529a0e6089486055278b1e148aa92c069043546ee0628280a2e346ec2849170aa471d643a255218b1247aa91ec5870b5648f4849551f870a51daa8ec2dd07025082a8dc3cb187d058e1e6875702c5197e0f98004890f197c24355198b4e545e3b283348fab09343ea8ac4aa2b01bca4f537187c6071a10cc219042e170c9b84d3b87c234eaa89c3ad00ee191c1cd8282a72b168c9ca48439c82210a547c3dd151d47e622491f8aa23108416f802897670f745d9550f8472088486d42e7837a0b9aa86c1cf03b6229aa82d505019d542e76a845f1ddd54260ed8a68aa0f0c6c3498318aa0b00840ad5503872a0d52a6cc1e129b153460fb94d0aa03006400780ce82cf052c0b354ff8bfa10caa7ec019001e0322a7dc6210bbd32ce2528cb2a9f3211c2994e89847e089486d425d84ba191207ec0fd29f204547444285850a10b2a7cc0fd1f6153c6a6e8ed529e23bbaa7bc3d10e9153ce11082371d7940460f494f29a030f3c13f8d01050513ce80881c11eb10b7e27a82de85c30b8427954f588ce454a6c2c6692135343e6c28241048a3752183c3cf03ee343c1838318a9bb53748ae844f230153ce0f6827ea9e3113476f54dd88b6119c8a554c1a9820b34a6e54ef8bf619e2a76c43d0955059e27c81669b1b05f46c654bda97a27aa993c5f7264e19e2a75c9c50b9e1bcaa74c5f10bea0c6aa73c1650a6953962f98430850b013c14254e3839e169c2db81db13a50c1e1e783069d9b0f4461c87489cf3045c73c4d9f9b3e3b3411682431d713b366cf8ec104523b3275fc593094d3ab6a718ebf04423ab2a71c237045641825b7c65516dd10be21780150bbd4b3e061802885bf0b7c96754e18b96176433c54df8bf64dd20b3c2df02cd53764f582c1298113ce37484f282af05540ab808ca9b717e435d54d9839e2352697cd2f223d535e8bb918908b63b924cfc1e1133d4f961e793e4a9ab073c0f081db14d5534e2fc842a996717e46594b91879e2e42a5fc2df064137de1bd94be857b37dc15e54d182a20142a67ca430db62922a66c06b0bd552ce0588eaf817227da184c0411a390c0618483009b9306cc18681b8848f3abc12394b3044e08fc6e442479d5e091c1188dc8a9673a9c119905a9d5f3abca59822304763722a59d0bf044a3b32757d07120c608bc75749db8b4e07841fe81db13b50a161e78049009a0a12158c2b12965532e1d38399064152d6036806f1b192fb60ef81e117d92da6a5a8b6899bb483466e83b2a99301ac09140fd81fa040c77254b395da2c0415989f296d352cc5b482c3143152d616694b4a98f173c2e186f2858f07a40f782c6a98b152429f8a72a98718a43944d81a9860b346c054c393da0adc4f94d8185722c02163c5dd0b96360215ecb01055e2bb2158c2b115ce0af44f542b185620b1c4f654c195da0b0c4f954bf86da2c82a5ed459140152ee1598aec87b30f645ff54b78a7e2d326fbc2b705822b9a67fcdf719fd52d615b82c1140552ce15c82af141152c600d800f02c152ae15d82c516e12f361b08bcca953248455894a7a61612aaa52caf703922a1aa50cac524322afa514c6dd1451527690c8736a9370b5ca0e544d87660cdc15154418bfe1bd29fed44127fa3042a20c6dd28990d2e1a594409cf304440858e78a933004400780ea9fcb01040464fd59fca3fdc1138fd4a88304cc9dec6cf05d1421e8439496a5430efc2c093bca10f421c1e692a1279e0afca495087a10e525aa11d4232881525e0ee81cb1671421e843943d0572524a843d2a10b6e025c1ae8383070a421c0e58b64a10f0b1457b8b7d0b46421aa30d4612805524e0e58b08a10f1b74843546f8706025aa36c17b00ca06e2a35c36107c22f32a33c07324ad51761138ee6a8af07cc5d544afa7562ac4985890f272e12baa26c6db1815512e9d58ab10e8550c61db82fc87770eec39b542387820a42366c61d0d994dde2e19376a83b09341de876e9ccf160c9184d5785ae0d8c6ab473987821ce25cccb9918f22eb43288c889733399c3268b989ccf399c5d5433587a60cd2a06c3d3076550262fd867086e3191c1b853fd8dc23212365c6cb0de91b4636884f905d14fbe1e9866f249241b29f5c66906e349243a1436986e20da45f8437186e20d9460d53cb85ae0bea9e4c3e924510b9e39682e707654e4e2e985d90d194e46010801301954e3601080caa70f21c417c537d8eba50f2148c2d705214dde2e28696a49f051c9274d699ad22f849b6c67f17ad35a63408d68a6cb00f4065535785c60d5295dc0ab03e221d495d827ca6a30f2c1fc42918e0a0a429a6c6d90dbe17029a5c1470dc20bf29a3c6130bbd4bf636a92fc86d30da45f447718d8e30dc38541438276050c3b8534384fa4cf62fd9314a677083c1514c93992621aa99cc2e307654cce129920b265f09fc98ec047143d4c560208200a60b218c90152fd83e20bea95fc5f10c62173c37a52bb84961dba95cc5f50501)) (q (ReplayFast.packedGroup 6 0x397c8ee86f3265635120abc491092633c439589af08b6296c36d8d45269e267465c811902ad249e1d783a51b6a0a94146892690971a944d447ef8bea12cc397872b0c2a1fbc3388d01075e0e94152884a9a03124434e8c70909736d4352828d17b11fbe30a85f508b61cbc1d7872d074a07a434c862b1312124424986491b6a0a941468bc48c9316cc703443993ca1cbc3958dc71bea17d421c8df90ce21adc70244399b8e37d46f6872f08721a6434e92c91bf910e66f68d011bfa12cc6808dfd0c1210e46e38df50bea37b44f2845b0e5e1cb40f489890c9212544258cdf0fde027421d805300b2329408c80ea9a0310e43238dc71bea17d439783af0e5a0e740f4860f0bbe005c0ff82831b8e37d42fa81e90e5a1cbc30785df002e08040ff88371b4227941d7822b194a046468046499b8e37d42fa89e508b61cbc39681e913121924302860f0c2a37f46d0863b26a51926397872d0e56177c08f89af1352192470286b51bfa18243438289051a527c6d0498998e2316c4c6862b0bbd10e66e38df51bda116c68684b5087226243f5443980ba10e24c4c72f0fda26246fe860f0d1a1ad47024dc7848609141168dc7194a3684034820d1c054ac623c8090a3c3017425a91e09c0737fc70152858e5e1cb439581e90b6617ec67685df0c5619c282cc72f0e56416433851d9806e552a82cc6b71c75381e35b8cfa9be318442994d458922124c6a285b3199937061228cb89ac34ee4849482d905a37d26acc72d0c3e4a12416ca5b0fb64a646ac861f10593566396870b068620b64168db088cf17fc2334d17809641625dac70d08ce39125cfce590e1a39ca522ce070fb5119e396872b23ba119a44dc22b1b85119e6e086f288b7111c44d845b20fa119c5228455089e37b2522ccad08923292233c89b088e116c83e84671952553c6f4445b88b6226c2338447075e0e741d289e51242179c30a860f0c6e501c15280ef173e29146d24b9f875e0e941528b9f195a32f464e8c91051a55225cfc455045636a2522c22b195127962b6855b095216cc253445b88b6226c2339553196925760e08d4088b7119c44d845a8b6f16dca71895d13c9276e1fe89db13ca0764522445ba56232b422d8e089137119c020889b143e1d9c5cf953f1c212e7e44d87670082287c233953f2a79226e6f8806508ce019c034801f088e1cbc1d7872d074a0eac0f482a3173e54fc44d8e091a2236946ac8e11051617d494585df06b6387c307832d176a386244dcdf108ce2e7ca9f8067003e111c397872d0ac615a40f4953d0bea177c2e1889a973f37c403495471ac201945cf8d169ac336a42288dac9a2f34542288d16973f551c22384671be2248430085e720fa476404a83a5075e019403482a300ce0a2caa49563097238c43078b9f1ac1558e50e82cd04522ef41c28dceaa9312d40818a1caa8f111c2338df1124218042f3907d23b20e941d7806500d20a8c7048d111b4a551c1458e110206287430784b71c3147661d283af00ca01a41518067073a501c07891d91c1234446d28e19096e558a8ecc44723b25522ab1c6a505162f62aa4c3a5075e0a8c07895491b5234146dc84b50d4a0a3c5ec554981e2552468a8d230d4a0a342598bd8aa9303c42b185692a923944308853caa930a2c2b1856909722f64352889b1c51476622991d8aa8f37c423380691b4a2e7e1188467088e156c2b4953f2a9210f41fd8b9e9ac30e941d782a31a363584aa38385038a3602aa3cdb104523752a9ecdf5089238a26f8c4470082024423383af073a37c4490907d280e18dca9e95471c12115c714554788d21144708553d9c1a54f471f4df19be2551c70684491c49551e22e844b1c1137c66f48ded08a237c2a9cc3af073a07ec10085fb0505119e22384672a72558caa89547088e119ca9c95632aa201040358093268e1024397856d0762158c2ad856903d218043b3853b29f61b340aa852707f63efc234822d1b595546020806b012653349a38df5124218043b3853b20fa05540629550aa73119c9a395391bea55ae9a381e90c0253ecab4c22b1b6154e6233846d08de37c4ab4870d2a72510471a55698ac610240f4855b0e5e15b41d886010d9a38e26ffc7150e1a371ca208dfe9cd739ac3868e68aacf18ec34d8656aac74d1c65a8cad08d232c2aafc70d197d119eaaf846708be558aab2c22d1939558e0f494fb23b308b46d44467aabe118c233844723b201ac6585561851e2dcaaafd3471c52557622e8e3ea68f07a42fa9346a9f71cbc396840929f5556e30d872f096a1a5c14f8c90aab31ab465655579bfe1c646f855559c3a1c3470f54418e5a1cac1879440aaa7384422a8e28aaa335040e08cecaa9f118470445038b46140a9a3c72f0e5a10249a3554d8e5e15b41d885630ab6380c6f484090d99552e24b929a9aeb1cb46ba5547aa8e37c422f8e24aa93374422b8dcaaa8f118c2348decaa8b2fb4a4b89fd039a2912417d4d5105e550e0e481d91671550671c87151b9d54dea9b8dd0aa7f54fc22684571be154fe70684631bd154f62298e24976b12dc5da553b8b5e4b9aa9cc7150e2637422f3c72f0e5a07a420386010bbd10562f38509092210526f0c71f0e263782a9bc7151c8d292e24885e9149613aaa91c3cd2a45491e1348f248bd701a42f54a4fa48e298432a8a4ea48f) (q (ReplayFast.packedGroup 6 0x55e0f4815729f617fc0038491031239a441b81e929f617fc6938e45000e27942b1855b0b5e16a45a78243038a377c21f8d6a8313055c03581890e32090c6e841898ac615a4a51415788121cbc39681e902ae18642ef85ff045a36f438c8dac82af08b46dc407d806e1024397872d03d232d465e86190bbe17fc65f80598e3232c201bc007006e32942488cb50d3a19f432389e5075e0e9403e86bb17a601641528d0f00e20834a20955f198100de003869d0cfa191c4f2845b0082055c2f186bb031212443f38059087600dc67485ff0e3233da02cc67d075e0e94154889517a60a3c02c41898d3a19f41d783a5031210ec1548895045a36820c4c647075e0e741418cdf092a09b45cd4037800207a401b804103fe097c2b1840903d2156c397856d07621b342f180070922559c420926d1f0a33e43898bb482af001c34e86471bea12446fa867d13ca156c2b486bb1c7e055c2ff8e530a46142463a415788b6279462f867d074a07a4a7d8bfd1b6248a41468bd281f3181430786110c2a386470f8da50c761b140f387688177019c05d40e1808219f422d83af074a17ac68e8da51a220ab41498bc51436035c581407d85120a3444a8c9c80c73aac1fd9554806f37fcaa64007800238249a38e29006e000470493471c521024397856d0762158c2ad81e90bfe1b34a20954080071cbc39594ee800300040018e29000e00de71a8245048608b46568dcf1b523aac9594007848a090c65683fb1b9d000e00089e50bea41642fa80010872279422d872f075e1cb41d2855b0ad207a471680031c62001c2ef86151b5200dc67282a5051a08ac1148cad1b9e138c1fd802f1a2a38d469e852b0972258a01bc5e923b2018c3ed4007802e42740008e2d000638c431d8609087217a44f2840108b60ebc1ce855b0e5615a414180071b9e00bc41d8d3d0a5638d42878a5b137a21fc5224007803e0ebc1d28241045232b46d484e30552527a001c00100061ad471d40038e5e4b22000c43913ca116c397872d03d2001c00185f50c1e177c00b909d006e1a3400b83af073a1a6435a828300fa12440008d2b106e226c21d8cc480fb1ad473240378e5e1cac3588670800710e40018491092600dc72685b319d900de003843900061244249803700fa16cc3598cfa80fb10e400184911b82090c1168dd91b6a3aac1fd80090e1a397a01bc9e500a6393407c80368007279421a845b0006014c03e8e4d0d5611e462f407d93ca000c0298007086a116c1d7839d006e03e4055828300fa010491281fe80fb370423e86a718bd00de39783af074a1a34078861b0545000e003845b0d3200dc00185b319da01f407c8cc8800700dc34c8007087210d422d81571c9a33b40008d1b106e36c41158cb5023211e418440018bd2017425a810309ce47e4401880100061eac92092990f0e000407085bd055e195a0abc007006e1a6422d80f900fa016412282431922342475583fb1a521c3469340f9886a20dc07c8047045a091464e806502324ac207cc22d19ad01f625a91e10fd6201408084e6806f00dc21c869900fa02ac00389e508b6043c36080f9048a3e14121822d0fbe201427384eb0b4e4b9c0ab88370c36556c6848d5d00820dfca9c415781560ebc1ce8283074a36d464e826d008254e490781db150103e67268d1b0bd2476441b87db00c636c201bc0070d6627942fd8007006e370c1158dc3045a32d422d822d045237541fd8d171ca62e7c6a0882d1cad01f602e84b501f22e5a02ccd1b045a341201bc72d106e4fec4c684b51a55001e21c89e50e5e1cac01b81570d32016472e85b30bf619e467a825f021e001c25a8d2300fa32f40c48e51048608b46ee8db907f63aac73541898d6e39ba03ec4350ac615a41228241045639446ee8db92122331c29e4059806e10e422d85e9092216ec65e805900664a6c3ed87e525321e042f28115048208ac03e8ddd1b7200bc8488d490312359a2f2ccbd1ca2181ca4645bb887212443238157006e279435d869908b61cbc1d7872d073a07a42fa9379131212d4691828309c7010421dc11925a9055e01b843508722794397872d0ac615a40f480531cba12440ab8e510bea1aac4ca8df10bbd055e21c803713ca014c72e8491086a116c31186a718e2317c25a847d1a4601040ab85c303fe01941d7839d050610de08c92d082af188c21a845b13ca317c23e85630ad2090c1168ddd1b7249dc755853c806f279421c843502ae12cc01b845b1a02014c72686a108f23182029c72f0e56502201bc9e5087210d40ab84b308b61cbc396855b0e5615a40f48699086e16cc2fd867904be1afc21d803727f225fc4c6847d0926090c66d8d1707f614ac6a28cf70a1e267201bc439096616cc4f2872f0e5617ec33c825f0876174401b8493048609141168cdb191a335c1fd861f19ee1c3467c4037887212cc2d989e50e5e1cac2fd867904be10ec2f2843508b6316c23e803700824a6c100924100a510ee676810f000d00de2fd85b3007200dc66692851a2e090c66d40538966182422d83a50e561fa4401843b09ce138c02980f50b4e3f949078760886f279421c86bb02af12cc304845b0e5e0ebc39683a503d217d43f785df023e2634248849310961a64324892704360a2415484370922005c100845b0e5a1cac3f487eb24821fb434385bb02ae) (ReplayFast.packedGroup 6 0x164429245e7936a050445e444f889e0c0a2d9d27b0b5512e62f58409080e179c23d85b50eb612e40e585b301161fc22d9c1cd039222ca25cc8d90b66076404588a6896b12d425c84b31f1512d686f84b51f21179e2f385c90ba218c2302c5a50a6517ae22483028bcf1124204840708f20c0a2f2c2390442438a2f1c5a50a6916f60e5889e8a770f9c95744e39ea2070480144498b7a111c22484e30a7516f6224845d08c6112c22385d10b92102431a91788b77070480545b383ba0734443453b8812101c29d914d08d2452229dc45708a24552083d50d020d143e11490d88893111c2e885c90812112428786352301143e2048449080e452c22f91768893111c2e885c90c6a101c22444e784ce3d82224c44922a611348c4444988a611248ae44e38ba2172431a4467a9ba116423784652299116e22584571dad10ee2318ee088730e046c64437a3ce34ea1d8c58727c2249219ecd3b13450c2636d923c855b0f241fc42938812101c20685290a4a1b542aa87230dfe14ca117c03d19a108365a881e7839a31220cfc33d1afd0626034841882af4794417410989e23714a1c40f9878a193c2bc873680c713544cf405980b2018c07c8469209607147d740f9a09207147d6406388a2114c829405980b207147d98fb108ae3eaa02cd04f208e115c8264053812e0fcc1e6875c806f08d488e40078c4e18a463440038b1a548a000c0031c4a00042f38767006e373c1878e350e321c3c00340378e2e1c7c003ce390c2238a2001c0030002179c00380530c3e00da029c003000e37840019537000f016402980010c02156c2b483fb000d016602980010bce18042b185690a76016430f853280b3000449080030c4646e402c93630d5a1804029853b045a00dc6d28dad1b720fec68b84b31b7a0834699405980021804029853b0bce158c2b486170a6500de11682431b39000e02980030002180401b84771c9a16cc67680591a2e257202cc053000200dc23b8e3f0bce018c6ea403780a6016400085e7006e158c2b48df11baa38fc031c2291b62187c38b8e56806f000421e907d00a618042b483fb006d0166000840f08e65542029c00100c6014c02c956b0002179c70886150456369202cc24500a700043b38053061e018c6548cbf268e016465a405380c6000430081e901f232a49a3805281f3018c00080f92ad609046e540f98c46343a031c0010bce018c30a8d0f0002180468b80f90e5e101c39680632582179c30a8157000639347288d410b66065c0848cec82af091407cc4350e5e0004203872d0c02018c96085e70c2a000c4908cb9196a32f42d986ad0966323408780f90cd611fc83e40f9824a294a031c0010bce03e403195590d4a32d43078cbc80c703e435686a500c600040cf85e681f3116c00085e701f2055c0c4819f8c1e55a20c4c003045636c46da8db90b66090466b8d9d021200bc699819f1b59055e1d783a5193a32d430782a5197a12cc1468bc50c562f6207cc2452ac9014e65a94fb2ac9000e02980f9000632d4ab280f900a6000c65a80011242191c1d7839d0506179c30f8cc11a1e20ecaaf40038002179c00186171242191c1d7839d0506079c070c5630ad214ca001c0011242191c1d7839d050603e41d280030d7603840c482a902ae2f6411782b914a508be000845b18c224842b180c5011646e437b8ad703b63202070c0011242191c1d7839d0506079c0708e1883cf00044908473299a031483e40e181f2191c35d8003000224841d7839d050618042ad856901c211cc7088e0d03ce090c6e583fb1a2e387469c8527041b143463f41e78002038423984b71a220626032843681c30004490907d018a533407040f98002014c2f3860508b64d1c30786150d5603e423b830282af12d42598d2281f332a465e8c9d0c7612cc146935f213101f62b1855b2a75018e1158db880a701ec32380010bce0914ab5806308fe014a031c5630ad237c2029c0010c0215b42ad856920fa10f42568d0f107600de68b87ce800f345c29340038d4e1a7472840018002001c9a3800300f612049914007800600049a382452ad1000600080071c2209140014007800600046f48033000e279422d81e90bea014c70a85e909224a6c3ef883f006e097c03e8e1900c61a6494f407d8d3a4dca01bc0011bd2001c0298e150922000c019845b0bd24a6c3ed85f507fe1cbc39681e92716427400b85df0c2a03e46d28e1d045e0c3c6e54003800e2794000845b0e5e0ebc396839d03d2000c2fa93471bd232a49bc803700a63854141849100c638644c484e300f9018e397872d0c1e177c4ca86b51c45014e000934713ca014c35b8e22806f00040019347000e279434c86ab00a63852001c001000632a40008e1100c600da03ec4b71a21018e0008e1100c6090c6e540638002018a01bc22d1b49000e01b807d0812279439681e908ce055c38c87131cbe39c402980030c3a4fe20abc4090e5e15b41d885630ab607a47218e450bf61c343668e4680fb00dc204800713ca116c39783af0e5a0e940f48e4d1bea16cc2fd8ced29f6177c2498db10c323944152828d08822f0a01bc409000e2794397872d0ab615a40f4803700fa055c6fa8e51092218642ef85ff1ca638fc29185091c7e158c2ad85af0b5231ca0abc1571bfa07a4396872f081218642ef85ff2aad)))) (q (q (ReplayFast.packedGroup 6 0x5c014492f80d640b2493c043085923669a08355042d10de21b88628fd7486448547ada75e14d2339c6730f5a2ddc3268b7e8f5b19543278c028ce730145c08651182516e600085b9194208d464c45b9800208dc1208d7280b3236402c83a5073a0fcc03e44b78bde106635b8672831307244f340e1907e529202cc0e111b21cb42b183a50ab61cac2b485b9124e010c02c85f928c60c0c20c80690312024c2d785270dea483c973441980020eac00289531b0d016602c8302875708e43f5405981c2249c02c806b00d20eac110895c80b3236407085b9124e12dc02c43ab9b6236942298da880b3010c497856d074a156c1d5856909d2106404881370f5a12b444d8119245a016448ac8c7055e230a3d6c55b0ad2481a25bc95d008624bc1d7872d073a158c1d2855b0ad213a404985af122a258c4b787ad054612dc29b921d187e4b9a4b7cda908d236b24b1c5630ad23aac29b49158ab6158c2d7839d1c9a09a44208c3f04421e2c6d844b78d7625bc4b1897f16e62f6448a8269096e347a4bfc56d0ac6156c2b4828b291d258e3f38e312ac234523d6c3af074a461c35d82a512c61eb44b7c6ad0d5238b24b1c11925d11eb62b6855b095a1eb45cd8b73051a3974718849519e9257600080051b0e0c0c4a9c4691b0525162298302924f03844a28927047225160008d87048a32623f3c7e71c591eb600089450f5a362a4a2c26904ce33c2497c001075e0e7413e829d0bb5249e11b8cb48fd708846d845b981c216e46fa8e292aba0c0a2dcc0010b721fac477c45f06052016000822d047235ba3f5c001047235da3d6c26d19a503860709323124d038646c872f075e0e9407087ad0c26461c35a92908f5b184c98c93670f5a0ebc1d282a5125e20143f588ef1c4a118465848ef88ca117465647eb91de15a42ad8523000235bc3f5828d178d201600088051b1d24be6d0822b194923be11082371939038647780e0922b00046c782691cb923be2b1856925b235d246cc9151cb2236447780011b3208846e189278ac615a48488d590a79245600082391b3123be0008d99122a396411388ee922b245473a8613263239cc3878e48922b0c0c48a8e591c9218747ec872f0e5a01ac08f8cc50be6119470249158c3a24542228cc4922b000411f8d9891df4c8c6e148d99bca000411a8d98917b005c1f4825305ba0a6468981bf2a2647dc01494b5267522ce1e380b928e9210642088a7a95a227e0e68af69137005c05f92ce91274a5474a81871d35221e00b85fb27f5026e00b809b005521fe0dd83390365212e425887f1eae12447a7487f892a125c8a9484ba3163d84249915e8ceb267c33a8b4e9083073c0f08aec907f073c0ed8a62806b0e0401a48398fb236143b2483789be20b62d98ac4900b08dc65e4803878e070a3eac3e50fa920062cd8ac48fe30f9c91447ef8b6627723eac37f1f8917ae2f5907304823ac22f5c235046e3b3a2e4c839046a08e411090be897349eca3d440987c21f52203c6dd2479041e0d68538802f102420385eb020e005c045847a802f12e42e48016820f12e40834037806e00123f6c0eb25d51fae0008d831aee14246c847e7800209a400245db875e176a254c0c509511f96a7980048fbf4864a2c47db8b164f023d5c237044208e47604793a0b608ac75345d78796175a3c3c38321291e0e88e9101089a44421fac3c907e91e06856822d20d51a1e1e28657a93a47ca324c0ab0241165e3c185968bb7000413f45d78a76087484a45978b2e224a2e8c001075e0e7413f45c9839e077c44344498116048a01bc239006d0cf62d593e71051005e19e801712dd105e2638485274510360008792867b0fac20b429387a619a43a14027992e0c9a00fc4c7286d005e2eb833d0cae10240138017080e007c0ac81af0891007e32486870cae251414985d10b92007c00b8201043610342ed8fef04423f822edc5c90bb61bd437c86cd8b221d5c33494268c931a1c366440d880e103436a86dd0dc2273432489b48d9b2454157892e867b0cf44e694790baf176c2e485d10bae270434382bb125d0cf632b89450b0e1a1c497923110c6479c19e46878d0e195c4a282930d9a273436e920310d21f0ca1e93d312291b3634393f48d8b19a45fb46878d0e172400b8657040225141df82930d8a27342c386dd240621a443687c30eee4f4c0e1891501564ab2362c94506ea172400b82010bae17442ed872b079a1d5c4e086310c4e1b1484a907103e62452362c6270526009c00b8383058a056448a8fdd1a7e094c110819f1fd91a1e2e480170cae08044a282930bae174400f85db12a64d6c16b83610e161c1451489cd0eae2704318862721da08848554657820e0f2461f801f0ba247d410d892f070a176c4a982070e160db438290c48bcf1d741fc45bd8eae1f62149c5e70b7a0a4c3118409003e005c20384790125179e14986870c52260a149c139080e16f42f385290daa22f41be813f128a195c4e68d6105251126224847b13050fd61bf83f48d0f1024203862308f9195e203840d0dde19262c8852a8c37485c4854609a0ce08ac75945bd882e182447781390b92176c20385bd05d6051c4da86f50a5116f62248983128a0e142de4609827218244da81470892260c477861b0b7b16f431dc08b0375186e4a28385082d1826203840d0c0f) (ReplayFast.packedGroup 6 0x7a40f988b71fc2428c94490829173191c36088bf205204fc5fb44a382b2191c46082f30946193c64686c1111b174c9bd85288947072447c442f8fda22b425383c902b20fc402a82f10c8e17642e985cb0bba1bd445c82f30a524dec251842f011622342da86c111ff077c84348b98b96177437a86470ba600540f48023120e032404586350d8223fc32788b9128d23fe4a488b983e63262251c4a7079222b41f887ed00aa0bc42e9937b0b96177437a8647002a07a436085b51172163c2518431120e022c63f81df111922e62e585dd0dea05640f488b9120e323463f864f039e23e245cc5cb002a008c064808b23d610c2253c8ad0fda0bc432385cb002a07b400e85dd03de008c1d9856b0aba15bc0158c91019e129c45c81590dea23fc04587cf086123fe323856f003a00ac2ae80150046033c25381eb002a00740f4945b012522e62e58015003a00942ee81ef03d20e14049841d02b635e202ac8ad11720e1402a48b9915a1fb42e581eb002a07b400e85dd03de22e41d9802b19221bd408c82a311fe2f4c6dd828b1a49056600a8025035e056245cc3f10b9607ac2ee81e90dea2f4c87d8221216d22b62e985cb07e622b45c786310792240448b88b9171f07ac0f485c8917307ac0f681ef012e215435a891324060a94431859b11fa479c1f089dd0e9e2e3c48148ad8fda0fcc1e483b505e207ac0f685dd03d2172404b925d178e215435a82a5115a0abc49948ad83d207ac2e485d326f6172c31a8647002a008c32a88b9128224ec25580c9011622b245cc1e903d617242e985cb0c6a005401188b90116032436e8906978f07a40f585c9127f174c2e58630917300540128159127e31fc45c8377027e3fea49fc1db0b3607ac0f788c11156424c12683e110c62a3c8f388af171e1d3a483c26d04d23cb23f6c2f1120e24fc1e487ed03d607a45e9826913733adc115906a927f0fe4483c1ed03de241c1d9893983d207aca1a490787e20f240f585dd03d2172492e81e903d618242e485d30b9618c442a87e518fe16a444442f385e626e2444c1eb03d23ab2179c6dd127d0bc603b920d05e20bcc1f887ab8bb2172c0f581e90b921064a9442f38792025c1798383120e240444481eb03da088416287ab046e0abc4a38ec3178e2462444c9350ba607ac0f685dd03d20b14157894711122462483c09707061fb45e981f30ba607ac0f685dd03d21b744ab82c5055e32344998889854a222438587051d6922260f581e90456091483186b120c91fb62e585dd0dea07ac0f4860998be1822179c5b50bba172c1e486f5179e0f243f68889120e07ac0f482f2920f076c46047ed83d607a44a08c7f05e707cc30442f180ee48343f683c90ba6172c00a80250bba07a417883f105e6241c37a863526f6022c2da815911122f3c29488b7117231fc09f81f31fc122de0ed81e9116e07cc842490780ee48341e487ed05e20fc41798939192e241a5e7c91303b622a2483c9170b9607ac00a80250bba1bd436e8907011605645e78fef045a4072483c9070c52474264ed061045a427a64cc1eb03d21a4264bc1f30f0307ac0f4878098e32504456c1db115924e61e483f11112022c49c86290b6a25042a391b291130f2445681c911950bce1798888911b22342e581eb0bba07a40f986f518e21a46854822d20cd0bce44685cb0bba07a437a81f318e242da178c2f1111a0dd417942f5a0e6099c7a342f185e20bce04b85d90b9607ac0f485c9083241cc11090c085e307ac0f485c9012e17642e985cb0bba106492e8691002a00940ac82f303d2066445682f105ea42c2179c1e9202e0bcc0d288ac85e73fe481182f31fbd1fb600a802301ea032407a801d00461fb2648c015003a008c064802a805b07b40f783cb202200b41d94c8d928e1b744e74c7f92821b744e44c7191421b744464c698cde0f4c8084c61a9b2375a62fc23704423b120d0c1a10336068c0d28e948343068476581991d2d06860d081971fe9316e62d8c5f031a065c7e74c5f98b63a5c0c38e9e98b7066c0d1818f1d2130e60d0818d208104a61e5801503da07a401181292021301607a8bfd03ba2352433c1eb03de219a601c015004a16240b04bfd839a072c4484bf79292193c4a34bd392021b7448b48c1915a1b744604bcf920204fc4544bc78d620a9245fc8bf0c9e23024dcc9490dc226e25e2c39506a124fe36d893e9787131ca14418b8dde062a527c7051471285650a91290e1e44f250ac7110e2e46da506ca4f141a28543268a16861314fc184499d855226741514bb988b63b425dac5df1436183c23c45db80020ebc2ed827d0d66210a5cfc019001e032a5cdc1552a412e5e16e838106392dfe2bf87d2890f096c2434b7381160492109c213054d296e2a084110afa1462522c5f10f8d221e12992510546482c443827c887f424421f847884ef0d04657427184e209dc1d94a298112020c0144017813a011400b4a1b8c7a18642ef49e582ea05e444d4017802e47b2217c017085d273600b95109383005c76649bd802e34c24dac01719b926be00b8cd89353005c66749a3802e339a421c0171085267600b93fa932b005c9fc498d802e2f3a4c4c01724a5196600b86589307005c72a465b802e196a4bfc017187125be00b8bb892c7005c966495d802e4b024a9c01724fd177e00b85de8053)) (q (ReplayFast.packedGroup 6 0x4a41788c608d1f0f4c3f64437818a351a178c8b70b6a0bc4094888303a7074c5fe80db11a90bc609481ed03d23184178862f01b625d4402887510ca249490186470f3e24da178c2f1114622b2178c3d30ebd0afe21b920282530f2c808864700ee04a415f86b703d607b40f781e902b222741d942bf83d207b41e5901104fa04a4335923307f20f9415f88cf039e16d44a742bf83d607a4103878120d61ac411b82bf02323b1a094c3cb2022191c34788ad0252249443191e7057234ec44c42bf85e23f1c14590f6825304a445082bf139d22fe395940c917307ac3f88129272522de02a8905039a230a456c5d90b9607b40f4827d02e64042252c4a5121122a6318878183d61e04110823921dd228e3478b2318c122360f581e90f271e4c11082371d711a3e2e985cb03d607a43478631111a22761f785c8911b1cac016c02d00a91a3e1e683f9111a4fd41f285d90ba61a3c2e581eb0bba07a43858631113a1c1485c90fd044e474a44ec91b0d025202446d3f50bb2174c34783e51262255410381eb21ee1a144d248838196220c25188909107032c44183ab039e2272402cd3b12bd0d7e1af82d728611fb633490108d8b0f4c36247e787ce00b20f1c1eb03de1bfc382894b02fa0fa41ad40cb980a032c0f681e9079a09f402a40cb81ea005401180c918d2032a0e9c1d311aa220c0f188ea83a71f9c0ea81d311211f9e4b581d1113919e606d89c884c3098449b44a7894e231a2b7d01109ca0562253c3cb03d61fc41f39011005a4cb40ac42c7870a0b1a130c26101b707341dc83eb0bb2172c0f5801503da17740f488f90b0e129c986930f0b6a162c43e88e70de6236c9ec86db10da1ddc2b786790d6e036c05581c104fa0f3c4bc8c030926401206dc1ef03d24a840e188cb0272036a2b7c8db002a008c2b788c3019e195405c8f6e8adf07b40f4879f0502232c05592a0894f23e42d285d90b9600542ee875f11e650442d888e111ce1bcc43e867111b619348b844a583b2073445144a3839a0774441442fa7260a92163c1ef03d20b1a179c221047243aa163c31902aa0b1a130c1e1128105a62cd875080ab177402a83e50ba61c2c179826107ce0074012842f070a060c48a81eb03d21c1425188ab02d240cc110903a894707ac1578207115205a481d442f80aa17741f285d30e160bcc0f581e90e0a0db4862822120ed0bce02a83e512060f941f382f2883311d429c426180aa0f9c1f2826112060bce157891a84c3172c2ee82f30e621bd402a83e50ba61c2c13083e703d2106447e891903e61c1485a44198b96177439886f503d6081c38290f885e701541f382f312290bf61b1800b0f7e0bf2204c70506ca0b5ca0e87cb17fd0bce2d1826100aa0f9c1f283d505e623f448c891b077a0b5c0f9836105f61efc8f393c312350bf609f82fc85e70bcc02a83e507aa106425184090bba172c21744a38b9617744a4842f80061d64a0886f8883310640e789408833168c02a83e507aa2f3415789028813245ca4d895685e7168c02a83e507aa21d417989350e0a1d4c342893c85e701541f282f300aa0f9420488750b4601541ea93c28813255c1d5c7590b690bce2d181cf122610bc4a742f1851e0a347c942618daa01541f383e507aa0eac00182611202240c47e89130b362f32130c3ab0bba01541f285d30e161b5400183e707ca0e5417982610e8a16442cd82f1039e232a178c3bd0dc224a4178894c84c30f941f386d500060bcc3ab83ef04c2255415a891a84c3166c0f4826112320ad44a342618e0a0ef41b28a8f04c241da179c8eb129e24ac1798940875701541f383e517a60eac204864707ca128c25385a32a664f12204c5dd07ca174c38583e7094a3234204864f083110264a488f912ae24cc2d183bd05ae1022252c3e507ce0eac25184a5039e31fa253c6dd126912962ec85d30eb61a5c35e44a38dba232a217c3bd05e1106600486dd0e0a24d21d5c94911f2255c49982f3877a168c178c24d151d01562e585dd00aa1cac2ad839d0ada0bc437a83ab08320fe402c842f09460bcc25284a7194e265c3f384c51355129e02a872b073a0fe42ec84b702b1129602a82f10b96177439586f507560e741fc84a30dba0bcc02c856d0ab615a40f484a5094e15bc6c544a5a9c2129494044a78dba1cac17980590ada156c253856f8caa329c49d44a783d608846da44a5a9c2129429144a38e5617640f48d9104d2397c25b82391ca510be2e585dd0e561bd40f4894118fe07cc6c8441980aa158c2ad85ae875707a417885cb0bba015439586f517a636440f582211b790bc602a839d07e60bc41bf80550bba174c38585cb0c6207ac0f483ab1b8608846cc43ab8e5617642e581eb03da07a435a8419054a0eac6c78d6f1b2a0a34382891a875707ac1108dbf1b6a1c14134890285e301540acc1eb03d220141d58d8680ab00540f6801d03de008c02a83cd076600ac64880cf02b224e41f9837f05e20e1404942f1803a01dc323856f0aca15ac0128ebf011611cc0c1853482b3015400a8023003a07b40f783cd076600ac06781eb03d250d403b83cd07e6157432387490b96177437c801d0ade15942e98ebf083a499c0ac81ad2871056600a801d012501562e585dd05e21fb44568055094e0f241f8842f0dea05642e984a311724dec44685b518e2) (q (ReplayFast.packedGroup 6 0x161c403886d0f7a4c3c4744517898e190a165c511164623ec2c387ab059622141ff8405261e23a436d93d9115621a42a2880f114a145c0458139028e06ec1c288cc90331b5439b864719150b2e45482cb0f56226c28894151332274426e88189157161c1ff840527b21b6c95548a98b164c3244dc5870a221014201930f11d24f6443188090b3e238a448c75b26a11eae28888d6866b4f644b342cb8a22235c28882cb0c5e231415991bf11910b2e28888e311ea134c28888f5123e191c3ac87ab11ba0cd416588c48f57167c3d54819880a100420183b1112226644c9859f0cfe12ec2c3881891230ffc200840311f623d42c1864d0cfe167c24c92f309750ec61ff8403135a262c1d889a6911b478c02a451196461442444d1e300591ffe3ff916e90cf47c43ffc67f0ffd1eae20284030b0a02cc87945118a221eac2d184050806161c40487d310c621d44339092910f101420188090fa6218c43a8d5310cf1c3c485483581a6048a40dc35d0375144628887ab8b4a2dd40e689770b6a26b42d0840508061d6c4e883e30f034f449114511839a4c3c2da8405080614444b3875b261a26dc2b9858b0b46201c4c7886d284914462d18510876319341d8476b87fe101436d857f25561ef239ec6d51c4d1a3e09c81b28a2315fc1ff840508061b6c288881a8a9f0f2496245158a2a153c28c46798cf2036406a8b588cf32f6406b8b0a8bcb179464e465b84a60e5c171827f2416011c0144659880610143e945df80c60c0a2eec045271a056a2ecc57927d227722e9c04b143d172e0628d2c8adf15bc09f8147158115be54d814117f1005600a8886894b00544554017802a005a251c0151451106600a89e4873b005450d4379802a2ed21b3c015117907fe00a889a83df00544e641ed802a27020f5c015132907a600a898c83c700543b541d3802a26220acc0150cb1052600a89828253005432d40db802a25fa065c01512dd015600a8952805b00542ef4029802a00a2012c27103fd008e51f801d839a27da00ac01d0ade0054252401d805a07ac0f485c9002a032c2e985cb003a0094318863500461ad44338e4107ce0d9c0c18419111900b60f581e90b92032c2e985cb0bba18c435a80231c820fa4385402382521e0412f8054802b233c0f581e9002a172406585d90b96008c01680db00aa052480880c503a61adc33840db81b600b401181eb03d200542e480cb0ba6172c2ee81ef06320c6c0aa86f30c6218d43ab8755011625944b5853f111100b601181eb03d200542e480cb0bb2174c2e581ed0bba0e541cd839d005a05641e783d1120a12dc31a808b111a1eac1b68379129619e441a88a90c1105661ca839d005a036e49b802303d607a400a85c90ba6172c31a808b06ea2232011c8b100aa008a00ac15903d207b42e980cb0e7a13943cf80150ade128c011c9050586224200ac1e90ba6172c0ac873d0c6a022c0f680cb09ca1e7c49f856f002a008c09280cf0cf2078c06d467982aa1a3a06dc5cb03d617740f486f30c1222a40f080db0cf21b6c4d848a992ea1b6c4b24781919e1e0448e473d919e15bc0ac83810e791e0615781288e7b252c2e985dd0e161c1439e81eb044208e4876473d83d607a4855822d20d105660f481eb0ade032c4678129058a25c4157891d115250cc0ac893703e6172c2ee838707d2483439e8c9911861e044ba48a98ade032c35a838707d239022b7c0cb0ba601541e5856f01960fbc016478183c6032a347ccfd0ace392a0f1c75518c1032e06585d30b9622a2065c1e30d1e015446780cb1122232c2e985cb0f0218d404584a4919f0b0409448cb83d6232c11082371d8d232e0f581e913711e463c8822b046e3dea463c1c514e9078e0f180551163097c09441e383d607a40f188b1045208d483548b183d607a483c8221218d0dae11482351d49078e1ae85d30b9604a43c082c1055e188c31a8975123a0f1446a84a503c6242c43a887710ca1dcc9ed94590e4625944ac86d5193e230a1b3c36712960dac458433d8af2151c2cc84cb0679230e36e8936829307b40f4814900a923065c288c121ce089477b48c1847e089c76148af83e60bfa1bcc9750caa25621b3c36706f222ba45cc78b29f122de35f863d0d81103603480410bfe1032459c73b0f1122b6171949090b315e436e8859246122ae0de896f2a25228e3b384aa914304e40e1489d87d2094c15192510e5a1cbc2e8895d0cca4892443c3e904a60a8c107872b07a6221c4b781bd2671221e1e9872b07d2094ca899125110d09c6000827091331614459445b88b2116a20ac45d082902ee01f80ba83eb17b40fa488b8be24be2441c5a326e10ebe1d083ae900b00048cd47ed8bea4c523f3c3e928990c1e0a88306850b534c14245db878e4a72180c0010601129e0ef9496885f0f6c6ab43af875e268a178c3e510910b1e17181751f8109861e9866f280904a645b812903a71a3c4514129825222dc0f581ed03a60b1c1ca83cb079e0bc413082a50cfa318406d897511aa161c9f491f2858f404432382c705e2318425280db12ea235449281e30fd50b1e00a8025058e4f3c1f385db0fcd0b1e16388ab0392231a163c933187e0b1c48d8919251e129a0e9c129116e10bc45681d3117224c4168888a885f07ac0f68395079610bc178c91d03c2036c4954129916e) (ReplayFast.packedGroup 6 0x2646033806b2871263e1d3825706aa1c1c016421f843e14d24c6d323275e0d5a4c5c7ad127d22b60bf88ac92fb03544be4971a65e0a0a4a5c94b048225c22b4c3b30ad24ef429b423b800a08ec7648225217508ee11d952c9313010ca7f4987800a261c11e822321b5261e88e82272175261612983cb287648e24c1c5c3266915ae2b58568930325fc8ca86a3233d25fe34f86a9232d25f606b8bda92f306f49344977a7420a024bac6bf116e1a5a4b9c0d501b229c24b8c2291d7923561f383cb25be14ec46a9227244a38bc4ae48d587ce094c70792df003623524b7c557127e4ffc299496d850617ec13e45698ad21b441d9496b9a4200b224cc4850aee034490f84988e73521439c483188de118c76947798ef220c24b3cc2503d5062e2c8818a92ab259c4aa8b3492cf035c06c8b0092cb11e4021847e92c30554727495f8c3a184423f4285885617f4142495b8de224c20f6c59303d925662cc8485098a12f24abc1391c9d255606a8bbc818f109c06384aa92a7010c439469ba33a1a6c8d1428783720a1c0da495190ca24ea4a7c47f08f617cc219494da64643624a5cec9045642ea4a4c0d501ae2f524a3c18102fe00a22cec59d1695250e9818bf50db62fba4a0c2e90b9e4d6a49fc557264924f6322802c927727ec4f987bd140124e629f89fa926f0b741ad411f8e121c1c08f493587ae0f845d949338ece12c42914931884a549a496d323230e48a2246c4f7091924ae4ee8c1692532774617403582fa00d2481c17b12052476334920a92370b8c45f49198a7e2cda48bc5750aee2d32468c1cf11a1241e1b683d891a3077c2d395450b6e245c4ff859b120e280448c8253212a47d43c393ef06ba27bc4f8862707ba277438282d7174621dc36a86e10f9a27ec197820511a2233c29d491983be169caa285b7122e27fc15d89ec920f169caa285b70796241a48bc3cb120e244c5004907987e27c44ee887510ca4f64483909313f60e1448ad20f0daa50aa489c8490cd21d5c14983a104fe025c1879248921323b459a490793de17644f849058bb22ca2481c17700512406221847a91fb20ac1ba8627274d23ee37088f993ba1c141b293d491eb0f7c06e840291e700a42518b4891db1664262947a8973131425c8d3a91d714d49d7853691d31c1497089dc91cf0f3461f4131a44e04c2471c5a328d523760cf88ab03d20a9246dc1e90d79235e2a086e10e510036988800c91ab489c17447ef8b361fba468c253079648e413e85fb1a2e1d9c29448cf973e4b42466c67b1ee9232e90c91f091930f1c2c3864d19262afa462c411093522f61e78b969177189c1ba872891571cb489248a5826e00a2165c2cb2699050e1658142801b0b2c006481d859620722e0c2cb0b811da616587688edb0b2c3b6468387ce0f2c129936b2129182e341874b0c1612ea44dc2d707b1206640c87348bcf0f9c2f3480b8a8a1b6c9d493d88f57189c9e98375282d1cf69d68660880b07ac32d44038d0a13149f94401a7b60ffe90c89dc87ef17f421542cb8596076c0f081cf0af6101420188d7114a166c636880710ea21b44ee88d107ee23ec1e3920321264f6c46686d511d20f24a8e43f78596073c0ed88a503c2235c202840318da21d44ee88d107060f941e683f7258e1d5c464880111e90ec631686c085970b2c47682cb076207344b643b185960ffc4d987ab0b0e272c20088bb11da168c1d8892d0ae6062c4a183cd28d6202a1d8c2cb0f56161c4e585851322058c4e183ff13660f3420088bb11da168c9638c3f06ba26844a883b10c4e260439e8ba28f570b2c3d589510806101444d88ec8f57100c20282cb080222ec47685a3100e21ec3d5886307fe26cc1c181fd02aa250c90189cb079a4b1c9bf892d0eae2b144e1480b987e2542289c37f1cd90ec616581630762270a200c2cb039223b21ffc2cb080222ec0a0858107fe10143d5880b0a8a144a3d5c2cb080a100c3d544018b021004165840508060f9447689511137168c38288071ae110061658401241e250a200c58105961b840a3840111d9221627b8ce088030ffc20284012585219e0f486ba8fff02740d98d35007a00a232cc42f0f9a19623d5c8090b3e26823c0c4cf0b551dae10383328cb321dc4854401880a100c3d543b18b46100420184cd10cd0cd634781c28597169445487810ed6101420183b1059625844b9859f260e20244bb930f10c60cd2165c3b1059616d498787590eb626dc4e8889b11550ec62d288a90ed619644b0869911521694165898b12fa135c1d885b18b1a1d642d846598f020b2c32c47818ae61e042d846598cfe167c20084030cb21ff425d84cd06051e063b587810eb216144ad47818b0e16144cc476b91521ffc45e87811326169498389990ed64c3c4c747ff964622f416587ff0ed622123ffc69907d61d7c45e94110ffe266a461c6e10a291dae2a0876a917b0b2c181488783a600a42138524910b261c4d687ff899a167c20084030ffd1e069878885117a23a43c089b70b46510c98689bb0ae6221a45ec2cb11631504181489b8a822612442c781110a073447a4885910a073447448858ed6510c0e688fa8f57168c4044781839a1e02047c04300d6023a3c0c58507ae238c20284030b3e1e02288d30d25e216d2165c51111c62c8c28888fb0b3e0b2c28884050806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf04918886310da479c3bb91f30cfa2b543428a9304a625b405580c110860c240e14a31959a20bc54383c50caa329c55186dd146221a443587c30f6a0dd40f98b8b017209ba617c82f04e22b8c3ab8849012e0e845ec8ae3150e20bc13891bf055e2a4a463c13927bd0cce3428ad484e316dc4178cb507962b845668cb707ce094c84a835d0b0a2b5424284c706662b8c32683c7284a01dc434886b0f861fdc00f80ab038248e4180827d154607c46178270866742541ae8ae10b3e19fc658887710f21f343ba84bf01a614ec00a8205155a1c144638332997303743214cb795c20aec5494cb595c22b3454386510b0a02e456a801f0fe6479c658d1f114e932b61c882949957032c1404ca9a27e1e5a653d1e5155a1f7ca2f4ca58d9e3732650c3bf151d00360068170993f1d649fa4c9d8a6a14e427b921d1c41326e1e987492136492264cd155231211947734c97a4ce0c8ca64491b84a60fa448d4bb9a9e2119c5dc4a99956e051c54c4c958c324c8c1534c938902184c23d4c9186ea4c22646cba3155531fe05980b913a926ae34089aa9887121428b45d78bae4b7a60bd52f15c92eee5dd8d3b18852ff6022950497b709fc97e874892ff096463648af8e560a641b3855d1aa1208632888208b3b16642ce484f816a2ff241dc3c5080116f6207847a8a270ddc1de88ae861304e445640f981961df205ad4d50b7a073c0ed80f911a2274c53180b5061229dc328883a86130c248df8a788613325453840f983b6073c2de830901f2144c0e781db14ee076c0e78a630ca202e441dca711043136c2cd85770cfe19843f987f523ce20a442792130b561c4c357451384a60f3453b84db0b360f9c2bb85130b56531414793f5212a13c42c88821247209fc41d874890431644323873b00ee149c29188bf08422082289c82723ce2774534801501a625fc33f8a7081f3073c0ed83090a26298c53c8a7701f221ac3fb864d0172198453845138b7a12662d3937c861316f48df85bd03b6073c53c830914c6516443587f70caa29b405c86608613166c5ed8577079629c41e3830914e6144c53489dd0bb221d453387990fea21941808499212602ac20786d52a56070a289c3c7212a0f2c1f385770a26305c4b68a67019602ac90188ad10da04e4a3e4c7195f219545b34c058cfe3012636c3e9258931a605c89ea95831a2c5604c03898a300a630c7ef165d317e07280e7005130be16a82f8880b0004202497f904e49144bf8a6c982f15dc107818101ce0a8c15383a70cfa0d6c09186ff01020c0c14784d50b653016069897e933b344c6d786470cda01dc6558cbb0196039c4ce4c0389b62d625ffc121024600f4067496d84a649c4a89896d000223725fec1db17f916f60ed85bd17fb073c53745bd96de16f40e78bf983b60aec53b4bf795ae2b641e394a08b7b16f45b7c1db039e299247ac1cf14cd16f60ed88f516de1d5c04b884907422f642d380e1049a21241f2859b039e29a41e18a8f14ce16f453984b914e12f663ab83cd052619a4141883b04fd2f5626a830297a713143f74b6f97aa076c5e985a701c216dc5ec81cf14f229a45b78a7297df09540794bd583b62f545f781cf14e629e41ffca6907fe4f625f7cbd503b623445ecc1cf14f229a41e389dd10ea219484986d517b22f6e2628a7097b3277443a87f50f3229c42bb84850806034c09080ab0936070c207952a97ab076c5e9c8f523ca15dc0e78a6714f248c443191e71a7629c25e7c5470b552f362bb8599178f13144e845b38b3616cc3a5492192424e5c2924bbd83be28025dac3e129352ece1d08848971f2d442678b4a970b021c0924a6d83b629c24ddc665196d15263f78afe851f151c2a48a6c851b26ec147828d1f152dd6544945915c92d26326865115152b16326865115f5087e10f8532958318ac35f4a9b8cfe2c124ddd0df05163ed24a0c5490a8e14fc5604693809a1a4a474c00f1281100e1f084028bf70f7447440258bf6009241ec83d1aa925fe26289ba923b1aac4bf454f87ca153a1a3c34728cd1df61e9891c811f11cc047463d81ea1df2180d09504a60f9ca8983cb06010de631e8378952f174464d4367879e0d9a529c3d30cd21d221ddc64d077528a68f38d3b1669287654b94251529286e277881c93db05045f748f583c223d24f2c0cb024127461f086850b661d4247ac1db15662a3455a88f514d5122e529868114390976245825c8847108c301440584a610124d9c253136633524e7c923235d20f644a883d068214e229ec3410a792736a8780049397010c219490da0fa243413f49c9848a08dc85649c38f16185423e44258b1e1094292496b8e0e1c244b54995932a14e24e0c9a50c6126ee2cc94289373258c13e49b784ae33ba202c20f080a026c1d949b384021acc13f468da5be14ec19b868c932f08444cb49b196b61764593494180262502346c3e704a622fc346868b0eb91a361f38253079638bc1d9868d0d6617423bec0771046191c3be440585ca084420249ad8dc22d82180c30104f926ae33f8a9092d70cec4b5460789e2181a0c8c1912099269e2f792b8934b1104308853893474ddc10049a1874e04dc4b1450f8a1e446a07bcf9901ee3d024cdc38907e518e62e3863893330e1498e49978e120d5a4cac4f70e151a4e43986930e91264e021803f0a49) (ReplayFast.packedGroup 6 0xe4c16b8bb50e0a1f2c1ec439398520e4c61845158a2a2fc40e68b1a8a2b0bc402b88e70cce0b0462986e1028e4f4c3e287f90eee4a8405584ab024a103c0458515137f150461e48e78b82314c62383938dc24efc0a388c886c71f0c9e942fd8f2e479c69d8c4e85e303841788057105e058c1e6875706c616443a286d51382035c1de82d707ba4f3c4d5824d05f90d8e0b183cd0eae27041ee80d7077a0d8c16b93cf0e0a26ac126800b07261efc24e8b5c85e3015c417816301ae275c02b82f1105d109e0ff84268c4b04ac2c281c280af015c2e08c5711ce18948fa8be1055e2eaa473c057181e2eaca2b88e718662d8c16b83dd0e0a0dd41de89bf0b46242c547887510ee094412787c10f9a0bec17c8331065e1b7c02fc05f0287082c0a148e780ae170462b88e70c4b015c5b1805703922b82217c65916c50e4e16b8393085d015e3958625079a268ca5591f507ce4b1c61f835d058a2df45c1862705ae1c141ee8ba10b3e20cc5d1887510ee1b5437087c10f9a2e9c1978591045608843a48057077e328417c824b02720ecc368852693b34c2c9c7811a93af072459549d383fe04821bbc36306ed27064988aa29357072458449a3858a03824b9c5a3151d24c60e48b1a919b07245a746258b821892464d23527a50dde1bb8be8918b1a049b6489f8dde389a256c25b2455109e25584ad084e122401447d78dd624c21a6c34d06b51f4604581b886131f04184876e8f7b268c35d430984960c223a1c2b716111706160889e8afb0adc0e68b088777074c0d94347886a11fa165c3470ce9050e0a185c105960b6c17d434787762ce41a383bb18b2315c1e3864d0b06366c32b43bb868e07345b18b650b060eec2be88628d0f0fb48a14347868e1a1c3dc8b390b460f8c12983d318ae1d9431387bd18361c141b6890b174621dc36a87730e8a1d0c39385910cda314c6d3850922da4e0c8ba47bd802a034c28b8c4e8f732efc15d8c568d0f315c312c2c517110d1e16783468afb479c8b78b568a0b270431b449d877e4d2a1bcc3bf25421b84927435f986e46421a3c1cd16c50cce03f802884e309c491a92a086130f4c5ed4271828e09c20a5c14b02a200a2138c6e106bd04ae05c8b8881af04ac184801f068e09c42be862506f21d6ca0883330db6035c9e7943d0792127206bc2710afa18941bc875b28220ccc36d80ef0a0a035c1e588911f9221541d0867b061e044413e8d5b1d1d18968df862f0a0915f6138875b282216944f085b106f2274c19986db27b2218c8f38d3b28be275c4ec943d23ca12760668c7f119909c61a3827107560de43268583093a072c4648a70893b274c4f083c7093914f61b2942281af25cc54880d714c914160e58a650566298a24ec67f0cad0de64f481cb14f10d1e4ef81cb14dd0cce53981cb13c509c697189e6803f0c240959415003d098e3428cb8804f1a1c092401f861204ac00f85a50b622b94567930f15ba15f453b85a315ae121401393d910c6479c4048d3b23e6242c9e384ed152a19f437f8aaf07ce42543f892df068e24b429e402795ca2a245ba886323ce4f1c55791e5158e2a9200fc3090256007c53783ab15a22b248f888750f3221941318a81124a191c84986d5078e161c36d923115962a74a9088c7004d098e1d58ad123e221d4432864f078a1cdc2bf8332803f04ac184801f075609c412983cb261e0d1c181890d04c6191c326920b15b229e456f80ab23e21f5c195426380b20c0c138909506ba094ca1e83e7079601dc24e83b304c619f433f87f114e22b4c19b85a30c4a1b6c6464263893a160c18184d70f7a1ee49128a7304c64c5c31286db23310d1e9878253212a0f9c1e585a5261a155c2ad855d07660d1c3f89225244e369c1bc920b152e09fc0608200868f0cdc1a38ca50a6d007e1d58b49261e12742c185050b060f1c55f886310d621b48f387f70eee007c8f8890b15061c149df8aab23ca2a7a282ca7315a61414542449d982e2b6453c8adf090a131c8f883e30afa21d432187f501a612723dec58322ae104453987b9878e195a138c27114f229c453283c70b3e5282138c9ab0b460f8c8f9887510ca28741388bf68d0f540404e80f28a0b19fc343430991be0c2455987b90256510c55d83c7261e2adc28293db14fa218c8f38ab5278e34ec5548a8d07d229ac8f9890b0cfa1bfc53446d783ee00a2282c65501724c3c55b85850db6516444c886310d61fdc55a84850b3e1412184c30911bd0cce9878aca861304ac3dc87d1261e28c436b83d70c5e0c2446287bd10c6479c5c6859f278e1d3c3a883330dfe19f41f48a69a452494410780e50b4a16bc49f855702fe14cc0658029170a4c8a518d30f0c5e0c2446287bd10c6479c69d8b8c918b073453947d18582073453147b98a2204aa28bc4850cfe145a24ec4c7090a192424e46d7839a2992199c1cd14d1007e53180b9003e29c2195c57d090a130c4624309839a29e2169c68104e312142638cb8825704ac2db425f8656220a095ca75105e09c46178a310b46097c566858301ea0fac34c8309155a517c43a887b0f3221949188aa306662a4c16983010f7202ac56a83c727b2424c0e184850dae201c09587d086672ab41b68a7528be21e43db88770f9a1c141f182070ed6241c0e2839106660a52184c3cb14ea0f948f283f31546)) (q (ReplayFast.packedGroup 6 0xd1e0e682ca83db0b2c02a81cd03da0dc202ac2cb06f2015c009866905d2095c2c88a5300aa007c2d183e3039a2efc6238c4f090a03743428d3b0c8621e42618775187a1304045862b068d0de602b801f059607345f88c4718a61b840a38371015602f40bc92a10f36203c52d8c3d0116048c0d994b101e50dc602b801f039a2fc462981470dc20dd41df8c47002619a414081f105fe1f143fc8a5b16e630f2184c30910e905e60bc817501950b2e3a18b3880270b2c009805705a719bc062828120da0c9c1fd81248027015c16583d3003e30fc009943d07f2025c1d0838506e21022009c05707a60b2c00f8c3f002647d41c2920f073e0e841ea88e501e20de43cf91b905a60e4c5b18c8117c231dc242868501ba0db4321913b092244221c9c705118a1d3443b87730e0a0db431382bb283e4424393850917b90de61e986470cda1cec6d3831b04f203c4169837916c632045f08c77090a1a1406e836d0c863d24249910886f30aec1bc8b0885a730cc15d8bb68027015c1e982cb003e30fc00980c108320b4c12983e704fe080417ec5c3244a3352169c41900ae02ac1e98c3f05fa0b4c1c983dd118a1c143a688750f32168c313836d17461b543a48591090e2ec49508bdc890f168c1ee946b090d0b4e6148b2b176e30b41f182d2890f30041698c068833015c1e98c3f0e56191c139807708120f9c45f88d501ce0464065813392f204cc0d9440985fa0de4595839396ae2c6c584859f28d50de646291f30c4e21e442882bb0d5e2f442638bd685d3164464d401380ae0f4c165801f187e544c009805707a60ba4141824b00ae0f4c165801f187e0e4c5b18c3306f2303a1c9c2bb16122edc5d883798b463282174c2cb003e015c1e98c3f05d20bf65b18be11866238c60742e9918a015c1e98c3f05762f445848bd7176e2ec42d183e318863284069824b2686046a165c0572a2e0b2a16dc757012e0a565d98bd883db02ac0a4cc1b18a60da41bc8bf08027094c1f38985117e004c47482e9244e1fc2095c85d11ad015e02b812b02c6229c0a483d10256015c6f586e70dda1b543338163105e0b0459c83c3189e07b460d8705121621d443b887910f61dcc3db87a704be2efc0f486bb0c460db4391425f87c6093434280dd0ede097c14a41ed80ae04ac0b18149070205f40f682af177d07b61e88deb0dce1bb433381e9132e121c0f6412b82560b6c178c18501c10b6e095814900ae007c45382d98eae513a095c057025605243ab944f01ae4fd415789aa8257170416c8c1b167220bc38283db0b461d3c43b877310ea1e64623814902560f0c2c281c305b6062c62942db8272311c2c2812b0fea313c242832b0fa630f428085070116206c39242d98b822ce4aa18c47078605241e8801f05b22efc1c082dd006a05f437f8265121604e443a87990c490b6600f814907860f441c082dd188e05f4132813905fa1892132cc6303610526178805702922df41328757079a025c42493cf187e2bdc1ae83d516e22e0c10385a305ae1c1419787cd10ee376a132c8410293015c0a482650eae0f349e787ca84cb052458d8149039a2fc20a4c3930b220bc402b81490eae0f3404b816310924f3ca138c3f0e8a0d741ea86d504ca0b5c1de870508122f442c280b903e64f2c3df87c50f921ddc19881c302ca04e40d98607011602144394265855e2eda0a4c2d906d20e4c02b85c11672306c1ed82d704ca199c2d187050e9e21dc3e684f102920cbc3eb8205070e13bc2e481f3251641da132c2d90b82306c59c839306d20ef42c88419070e07cc16d85a309e224848398265151d0b6e1c382f10726311c05c8c1b06d216443958647156201dc78e870520ee13c416d80e501423df42b881c50a5e40aa20cc5c105b22ce45df8c1b07b6168c3828bb510ea359216cc2af0726164417880570b822efc1f482d90cce07cc25e84ef0bfa1c0420c88e7084e039c10782a705461a24345839900aa37aa380c0050cce12ac6798c4f187a18a479386b526ce3cac2598f208bfb001433380ab04da12ac6798c4f187a18a485386b526ce42bc259908c89df243ca5344bd8b221d0435e86eb0dca07a2177c6b5054d0b662e082af177e0e4c2c882f105b2243c9d5939724950b6659c837505b10b6ea808a1c85b3311c6278485017216141f48057077a16443d982d92a0228c43cb87f310ae189409c82db0dfe05f445681b30ffe14e40458c9524cd0b6e09c83e30b460ef42c8890b10ea1f4c27682db0daa0bbc295876f081e099424f42db8b221c8c31185250a4e17f4372886685b312140f980b90b0a168c4b483bd09f6061479486530c96099416c879710ae189409d82db0dfe1c043818769103a204c277817d0fa63c4c29c8f250ffa071421a854d098612f216dcf1d07c6242c797887506861dbc78d82ef045a1c8a16cc3e30b46479c404800b12160b6c16c84ef0e0620723d9cc47090a07cc1de864713c228c43cb87b30f7e1fcc312826f093e04e45c58a63881e1b542944a31aa02168c8f3880923e613b433e89e3143b033c0e98d3693c7039461d49e19e621adc7938629048a30f40458e7693bf0e5c5e248e785c614560a6944687270bc402b85150eae0f3404b8163279e30fc1ae83930f970abc5d843d98ede1f2c483439387262f445db8bdd01720de616b83788727) (q (ReplayFast.packedGroup 6 0x19541374625891e0b6405a44d1839e1342303c123024201fc0ff44d18a320f2429786ef070a1344303862505b22d4c8f283f3164a0e7c4ee887510ca424c9ec86d528422d32312c3850b4e2d44400887b102251dc2cd818b122e2e3ca5b85aa8c0f0e141e4862505b247941f98703073e0e8418194070c0e15ec39286948c0f055430347258e4a2bcc593883b16a91a563928b5a8c4b15ec34a83030c4a2d64392c5470dd118962cd86250a8e20b234ac3850e05134626881df13ed13463928163177a23441c284d109e2163c0aa89610d2a06d44c9817b012113460ef89f912721342392c8d10e491d060ef89fe8e4b077c4f582b513fd0cce04283328e0718ec0458b7302461c0600b81b88ddf14642978bf90a0e213c0b1857923ca15ec3774507909e5314283828e8ddf166c42783ff03b629c469d89d1078e21d4265886510320c0a1ffc1db07fe29ca2bcc1db14f113462cd85791a76274443a84d110ca27ac6f789fa8ddb2d64374c59909962742373c1db14ed1a06342868116b109be431886b00161ed416a8d0704dd13fe2bb84c5090a34ec4e8887510ca2dfc27f90928a33073c0f085191666213c29786e7167a1bb40aa8d4f16421ba40b38b35098a1bbc2a38b31011606cc6aa817b040e3fa40e08f3501960af2377cbcd16691bb65998b3727b221b440889088dd32344a5d89f28dcf2ccc427818b0b362cdc25c8b3484bf34ec43a887910f61edc3d3825e8a33073c28c46cd82aa353a321c0dd01aa295228cc6430a3214ba1efc0c516e60f7a28cc1e10a311b16092812100ca024a336c53f15e9146628c85a7167a20bc33684f102aa25843e783030daa151c2cd8b35099648f2336c519167a2cdc9ec8a2910c51966090941b024914660f083d11bd61b54333909b166e166c48c857507c219643a894d510ea21dc43d8bed101a1dcc408947b166a132c598808b0a320d741c0884d164114660b381bb037204e40a8817b120614640ff8489081e48ea32cc6851669190e29781e10576073c59d4625899e137c5a045cf9676133c59a452f8a5e073c57e452f96de14bc2e781cf070a0f2461f8aff241e0e7c1e3840113ba2c1c43a815510ca4eec18e460798c61a522fec5a72a3d17062c791ea8a5f2dbc2e7852f039e2c32297c2d9039e170429791a115fd14be2bd852f0fdd178616e817d04c9173e0e781e116011706586853f03162c1a2bec38102fa1c241ab86210a7114be58584cf1609141e2c7841d09e2389c612895b0dd204a4444450192aa2862277c5cf252512f62e4938f1b3d121e0698448885f0dbc42644198b1e33f420e8cf30ace231c29544098b32132c5e743df818a19aca76843687b30b7c0a781350f9d0ede26285aa87270f4437792010fb10de6062866b114610da08ec11d0df90bb62c383bd01720da4a2c886310da002c3bb82ec86ef0f7ca1f43718b1e221a1b4c655017238dca2c4351810a06bc45242aba8061b8c0a382aa868f08cc7bd432b82ea4d5a183c3071d6642a41199066852b0b4c14a4309872e4af2183c307044e08fc7624307a1d6089477c423d860e0c2411e822321cd0c26853823120c90c1e8989073044e4302169c2d310623262169c45d08d211ac76b42cb9dce535c22b8edc852b542c772429395ee07cc58d427180222db202bc087010200a200fd3fd228d004e02b801305a6007a056c0c11945015646c8350802702b402b83d30e56007c00982531cda0f9c4ce4013803e015c00982db00a9085639580150532039c25240f98f720b3c15b8be0815b004c0c289c101f2007c0568057237e004c1bb89d7119a0b5c1ee8705085e19645ab92230a2e21dc06987cd28a614ea07cc057015a094c00a80e7094a0f4c48d80cb04fa482c06dd33d024902b600f8013030a02b406d89c10eae015c14986cd002606143b8815d06ee004c02b813f13ae1c1414a8ffc81b7004c49880ad00ae004c1e9837713560f8409f83bf13ae23340e482d7052216145b187970f7e36ac0e192bb05f102b602b801f07ca02b43ab9350815b004c02ac9ab03920aec5b1401f815a004e02b83d3002619a400f80c520da10dca0381632416095c2f080551b0a036c21e862b26c6186407c808b08fd03e655c82b7152501560098057003e10dc33485e1009e12c4836401f80ae004c1e9891300ae007c00980551b0a0854362877d115e46e405582cb188e314c60d8b39189e1c140b380f904e230f41958de70fe50b2e02b801f042a004c3be80ab0d8a01546c291b9115e07345ab8b2b169e2d742cf870526c221d40b387f501f20cac5a2827180fe240210ac57d177e0f8410a8c1b0e0a081c627859f0d0a1d4c43b88790f9a1edc59c890701ba32b210ac057003e15f45df83e100260154623866907020b2c1838215017a313c242868501ba190c261816711e630f210ac0570026015400f866907020c1c1e9828313760e841c0817d02ce10e44c7821512c505260dc83110365015602b80130cd2015436281f103da0da40a4859104e22fc460d8b390e0a0efc1ee82d70612242a138c01300ae294c36a81cd16562d5c58d859f076e1c149e5887126c1052602b8055002607b43be80ab0292073458d8b2b04e22d720f6c01501ce03e4252891a80ab015c009866900aa24d40f682e904960d1c5df8bf118360efc38282d707b1) (ReplayFast.packedGroup 6 0x2162095c12b16c1038e58f8b191626038c36d88690ee6187a2efc3bd03e60dd49e982fb02720b54a4845cf87a2073c14785df078619440f991fd055624121e8c05b079a0f448df8c3f0b3a073c2cd85cf0dc2197e47c82af15fd1676157852e87a3073c2bd805b079a0a3c2ce83d10af60e0c0be92c70fa2197c5af8667160d197e32f866702562d1a333c59b106e0c0a32fcb030257051c09543d1851e016c2bd859d0cbe2d7c594870507a1197e37088fb165a051c32f8781164d197e41487c127a516761e68b1d0cbe1674587465f8b360e0c0be92c70a5e20dc3e88b128b3b1c142ce465196c223ec59745df963e2c6441d8b0e8b9f2c1ca358b288b53073c58c43d187a22d522cec3d1162d136e2fb86f482571b841ba862902564f4a24dc3bd03e651fa201c28f15d22bec19e8af2876f07cc58f412786ea0bea071d3db163d016e5f6805b01a607842bd828f0fb2073c093899f0b4e210405c8519076e13142cd84030b3a2c043dc80e501ce16440e9849b0606022c07181b302fa2c8224dc4c5090a1024413882910121fd4276849b081e14921dbc7df0f3220a448c83b6824f166c14781cf0a3216a409387b909b6073c0f08b01051e0afc3ec44db8f722fb43ec85e102ea17643b441278b52049c5f681cf0af6078426d83030996151c3f789d116420aa458045a9851e073c2ef87d917da1b840a385a71082197c265830316e602ac46492a08a5746548aa84971eb10aa62f0817582ea239a071c5fb0fde05941dd87ca80b72fb40e780e30b4e210414787d9077a016c4cf81e10b362c0405c824d19422c8428c8577178e34ec2a3887502fa0c0c3cc808b0669038e02d85a710820a3c3ec83bd03c2049c07181cf08920c0c4cf85770b362cd405c84850b3a1ee42c885470812141c413882907d220243cc87f509da070c0688139081e14ac37586e503d20a9c1548211075d167632a873d28b1136e045841d1926163c333888d1915101e2a38bc6857b2cfc2ce8b530f7e05c62a38406824f073c0938aed16760af40b8899f0a3202e441042bd824e15ec59d8aed0b360af44cf865109b602e42d588290fea200215ec1270b9d0756045841d1c9e11ec22181d282e316a43f9412783aa1f142d382c91081038e0e7805b051e1f642d388410f961ffa02dc28f0fb2169c420865f295207cc02d81cf0579016e2d48f8101ea061414486070892049c0bb8303205e132c0e280e300b61e340b848018cc214622e7c5cf0fe51e062cc87808fff267c2bd85df277e1e644148519076f16641db47fd8b36173c2d547f993ba21c49e547f3851e197a3efd2a10bbd197e3ec85a7108252a432f47d983c2073c5884421839e2c5a028c4210a524eac028455f8eae1f621b8c55f06e117ee1b282d70bf5122e24586850cfe288a3ecc3cd26fd1f5e1ba941e8b67364c43143d1899e19fc2d9428f8af60f4414794d48f7f13542658b4a87a30bac1e880b48ed3078459045df83c22cda28cc1e11669119e0e08f6c87a30f4423381670bc10f460e78467051e166c2d3884107a20d741c086cd0606177c2a385188d9b022c091812501ce039439080cf008e165675685a90fc9146631485ab10561dcc39382c10e0a2c82283cb2117a62cd21e8c1cf08ce169c14788410a0e0f44366817d0ec21f2c0dc912f06f6022c59e859b0ed1141e23385070606151c28c85948a0f059c04585070f7e23ca3e5c1e112311f160f08b3a8f7f0394091451982720a3c2ef85a7108214642cd80ab0b5620a43cc83c303851ee60f08b3c8f670ebc3224519851e119c0e7859502a214640dc811b01ca240a2cac467051e073c0dd8519811637dc2ef911a8a0f054404481ba8817102c2ca4467851e2fb21ffc0a90a310a3e0e787b305d602d41e492c723ca542414791bf109e141c1ff87ef14da119c265830287ff0ffc2bc428f85d61ecc05a83c9258e169c9e7875d06ba47940e786e72a12213c3da94c5113e0a3a3dac9dd10ee1dcc31387050e4d1ece17591f501691df690c93d88ee3077c4f5476f83be27ea3b4c99f0bbe1d1a3a4c7df27891786054860701ce07fc9fb802887a30f4439583810d2a17823a1cafb27b22bd218cc14b06310c6e18d80010d291c969ec8b36816302cc0588af08e431e2c9ad861508fd13463c584d126b51a5616e8c150c4a052a345d4e90c6918960df897e8c3f18a439045fd811206da1c9c163072502fe1088936815309640728489017e02a228cc0570246049407381fe89ff1e2c6ae84d18c3e14e2233ce270622393a22dc3e700a510eea788bb908ce116c21d44b988aa4602200c9c91b2d0ec6a7489c482532b0409483b111b5084e345821287c30f8434f86a323550f868da86a9235909be4ca85348317094c1e78efc82d313c471e40b58a3214bc2688169039e123c05a83850aee0f24297818b05b20fcc1cf859b04de055431d831d06061b5426a86950a8e48f2137c48f016a0b648d083850b3609bc2bb83e116aa13144e885470606022c6aa894a87c30f1c27f8401164d09be5b084b916b5062e24780b5070a15dc1e4852f11a218945de83e103be0f1c4f594bd049a02e4137886c82d3073c0b4818a84df1ddc450826e8317123c2fe80b482d3123c05a83850792062c1f983d51806166c340816910f62044a3d86ef85762d7a137d459078a)))) (q (q (ReplayFast.packedGroup 6 0x5c60b283ba81a3073c01380d100c6022c0918125017a03cc4bd80710116048c092847f0b5226642ca40d181a202d43ec40d1804e018c0458125018a048c0698027017a02ac0f0806301160b6c3bf81710f2e1e748f392450fee2eec068892a85b702ac0f0808b004e05e40b887970f3a479c92287f717761464068c95901a210d42de4171877e15ec19a40638606009c0b880630b4e0b6c1e583930bcd0f7e013909506ba1ed21c9c02704a609848fa951b0b3615ec2a381cf0726137c3f785ab164a2c3c414880d0c1a16645944393965a12245a842db8b3605c4031857b0a8e0b6c26f87ef0b5620a44328393004e07840e787b91642480c39290930fb2055436a88bc872715ec2cd85ab104e49143f7806300a31cc401381e1039e01445908015180a2cd216dc1cf0f8905c60b88063004e546c0e785470af615243768b0a82e3018c2a3857b03c2073c59d86671601018e181802700b215ec0f081cf07be018c21b81712a3647d45878489162905c659987d90a8e182c2834063804e0b6c0e7857b05d60de43df8393039e078459e859b00c605c21efc02707be10dc0e785470a5e009c3df84072a36132c5a58489164d132e2cd857b13a10f7e16d81cf004e15ec17583790f7e101c1c9d51b0996166c2bd85470b56209c41491e710ca480c49442db8b4e009c1c981cf03c215ec16d91bf03da2ccc2a3850687270f7c1c9837885b7009c16d84078b36073c0f0857b166a2c042038b328c1b051c20888c289ab112407384a5011604940608c5f04a60f2ca8d93cf07ce135435985d10aef04cc1d944d587ce094c3f88cd50f1618ac23f448989aa15dc244460b87020d9a174c66905d112262a387ee886f19ac1ef80c5086e3f0c0908125091231922cec5c525e910de335843707a20314791413b827617ea2ccc25307ce50f48fa951b0b220ba4323873b00ee22fc46a86d101ca039c0e985268b1f10d4a734575817a094c0c581670196240c03f84c59b921e7a213c3810d2910860e786e6878b163c21342ab877e0aaa1b4c3c506d110261f4879488071b9495143d186f252a20fbc1f711d10cfe4a08ac2831703040c542bd8a5e2ec205ac2eb0169077e1f488dc83ab0f4c9f54143867e25aa071c55512dd016e2cf860a80a3169c33a81cf03c22cf4a8c802780a2075402d80e30286022c22481250b520e0c36680268287050c1818051039e100a0eac1cf0ee1050e0e7805b079a038c028828f030a2ba42bd877115e22bcc26284850b320af418181d515f219fc0a1887710f221ec3e687750976077c57582d706ca17ec38283dd065e1834030812d100d050e4198d3b02850af6028805b15e616640718af1098a15ec2a389d10fde2b9c57591bf03bd050e575940f15cd038e02881cf051e016c071877102862bbc574857b15e60cf42048afb104e058c8f381df13ba2baa0efcaf9079a0e0c96382bb15cd07568df8026828711245b9809d03a901460e78050827705940dc405180a204ec39083bd01c615ec0a186dd246221a43e181df06ea07cc9e982fb02720e441b48e4f13ed050e0288bbd00a2016c071814302c652cc06687570e4216441e6828f28e60af209dc0510276151c14780510c760f442bd8bbd0dba48c443487730dc50f46028814300b60a3c1e6875702c6512c06694b3057b07cc798413b83be27d2028c28f01c604ec045805b089204942d48051070604ac2ca413b8606151c14780e30aea15ec27d84210b3a166c2a383c30f7e0af42d580b907a2209c414882b11ee2d6c8f392450f321fd43b9862906ea12140e186610e52182c404813b0c96194c36c8a1a8b3b166c58f83d116291086071857b051e108407185750af616740ba85e10ca20abc58246518a8e0cf43748b0c8b3b26c4265c547067a132c63044218842151c37484cb0a5e1fbc2f08175161d15d602d814301c60f343ab81630b2246fc61f87450daa15d42a38027060515d632f859c80a307ec985939700a1050e0a182c50dc9093650a800882870b140a1857500b62d9c2d3875d28de176459641438aea016c071828f079a16440a182c51616166c1268ca1165a0e0ca3981f306ea1944336c08b26d119465a386370c5241c22a4c59b09be20dc2a4414380b60f342ba92c7187e0d74162859b077a23c459681f305ae27743828ca107ba1fe443a8877049e094436f87c10f9a0be41978209028515d614782c51639038e0718575039e2bd22bac1cf01c60a3c57486e10cda15d41df81470ee219443a1886910da1dcc3bb81c30156049404583030dc70dd4a614651851e2ba402d83cd187e23e457540e381c619440e7876e8ca31c0414780e30dd61944a0188690f861b8c0a393d28e7b1a0454d4701839e077c071870100b6058c06687571d5e24e47b34721851e18ea380c1df039e038c147893913de27fc37081470f551bae0e78bbc8dcb073c3a044e789ce09b492344e789ce4282328c1cf0c77077c4f7461fa72e4e3c0dd45cf8e0206ea2d4c08b0e0218ea013c08b004e1122071c1cf0b52038c02d85cf0a8e2d0c04583bd0c3e1f440d9835d070604e459482d713ba07cc9c3461f82ca05f42fd8b288b9f14fc07145a981c60a3c29f85a887a32f543a3412b80de1c82071c3d100b6173c1f2817d07061f4461f83b5072e0d5437f81cf051e038c181812b06ea) (ReplayFast.packedGroup 6 0x1e00a8006902700545254811802a4ff2406c0151731202600a8da2900f00546d94801802a29d23ffc015150d1ff600a89c68ff7005451c47f9802a28823fac01516e11fce00a8b088fdf005454947df802a2f8a3ecc01514b91f2e00a8c888f8b005463c47bf802a31ba2a6c0150a9913ae00a84ea8f7300545db47b5802a2fa23d5c01518511e7600a8c1a8f2b005461a478d802a295a3c0c01518e51de600a8b5c8ee3005456d476f802a30c23b4c01518a51d1e00a8bdc8e8b00546424743802a2d3a3a0c01516551cf600a8b1a8e5b005459c4725802a2d8a390c01513f91c0600a8ab88ddb005462c46eb802a311a374c01518ad1b9e00a8b7c8dcb005460046e3802a28ba36cc01515451b5e00a8c0a8d9b00545f84695802a303a340c015182119be00a8aac8cd300545704667802a2b8a330c0151425197e00a8b828ca700545d64651802a2bda325c015174d190e00a8c828c77005463e4625802a30b2306c01514bd17ee00a8be08bcf00545eb45d9802a2efa2e5c01518ed16f600a8c328b73005456a45ab802a2d5a2d4c015180d169e00a8b648b3700546354599802a2fea2c9c015181e168c3ac8c130b4a07245528593261a30342ab93d910c6479c9e2890b28ca2faa2cac32b02c1164e00a930f181d03662c481d301b1163e80a8feb044e3f6a2bdd0eb2152088c89a4579a24e089c85e4549802a035c0ec81c9172a2ccc2638b3a891b19ec2464547813a04649b2454183b2121a26fc6470cca01dc26f453f890e072c5244487802a121c6208c590b4a2094625854718aa10442a085490a7d151e00a930f18b1121e00a8487261a3162243cb3d0a8e2cf4243890b0dfe1c1449f817d1839121e00a8c5901162cf4628858b189612142c48c550aaa155c43a879909822f040928449015602742e780e725422fd40a58486898321ec3d388790eea168406e868506ee163c26045758bde35f229fd1530a7e425c0e0900e8a93130c628454783922aea0b8c08b0892034c07380e502e2071a243c381183a151c620808b0366059438283dd0b3e1d3c43d87a7167a121c4414547891e315422384110a8218a426191530da6462229fd15323aa3d5a297c72d0e5e00b2135c39504d5146600a94928a0f00545848b2b163614f45b242f585ea09a41368f1c899f005471944a985260aaa24cc58b095112262e588e08843317c4f2807f02450eee0658124867b415c0e28fbc83a3250c51681d1066b0cd458c86db163d0cd636e89ac864f0c9c4e78923226a1c5c8e743278daa207c49191b10e3a44da16cc015137e314a169d28b0a710a5614a82d305b23264230915c85b311b4a7a401f802a19ec00f4293802a0a4a148c01506f60dd45f84215a1c208b48cc41e1822e03fc7db41db822203fc74641cfa8760c9a096c6b712e1046e37a86652491036693c87ce81a30d9414840b5802a07cc5c14027989e005600a81cf01a2085405a812d14da046c0f08379107e076c5338027078e1cc42bd85070dba0cf4434886d06061f0c3bb80d903824f4a10ac015042a20fc1628420842b034408d80270e62126208dc01529a9034600a81db01a2009c39881cf0af6299416c8506816b0054a714027802a538c09680270b4e20bc0b18334804f005401394e3066a04b410a883f0b4e20bc0f084890b260f340e7842128e607cc00284cf14d9009e00a94e3066a108401382c5107d009e0ed85a7105e03441df80b5025a0314836866f02360c9c36a91bb07760d740f887f8802b009c00a88d0851f02240dc41e1825a078414742d990c6479c69d8a6c84c31d5c0eac2d903a90956a24874e82370f941e680c50cde41b41f9826123760fec12a84b116da046a283d23114f1137e12983e9115607a4202c25307d222ac9148211080a07ac13f44d5a4d61aea265c3cf0702189421382dd268a305436b40d59402035458643df92fa0f7a244c1db11e903660e781c32542255c53940d581b203545ad44078712025a0ead351074207521efc64314490f4e0f989ea86c30d8444d43bb839e542219ac1cf0af10ba61cb950285b72a6409f89ec842b031433783d324150786062830081a3073c068413b80ce048a096c015109d034605a8a6680c706d40dc807f03a501864328799078e24940e1864701560c9a028c6810e7a2c2a00ac1cf004e018c04580d1002a47d426a82db212a0d741c983cb279e546c22381850b4e1d742cc8051161e2c7458c853f07bd01462cd857b00a20b5c19a89dd16be2d345aa887510ee21e438285fb07ba19fc24287d30f9a1dd4096832f0976082c030405196522c9c5928b2d0dc214fc47e88ec802b009c068801503c22c441e78051167a018c045813b1642277443a8865124a07b63238575241504ee1c085b906cd014601380d1002a078458882530af6169c1308215166620e448c8506802b078400a8b3d240621b43bb8063011601449a487de80a3078400a8b3d0bb22c84901886d0eee0efc0ba806301a2022c2bd817d036604e40a981c318be2f2a00ac1e1004e03442bd8015166e246437088f90ed207b459d87fd0ff6014200ac02701a207841e980630116169c2c882e90eca490c323807705d6005459083870275005612983e9002a22fc07280e703a621fa174c25305d10e4e0628b72866b51ec3bc849c85b7300c09280c5171d)) (q (ReplayFast.packedGroup 6 0x1294346418187d20d040c0817f054614ec12c89d317fd083e08e838323ca29fc073834c823b4b1c1f4839706aa0f3404b8503023a083c2d3817d05eb0724333420f8eb62d9c0be93a4823b140c17a811d258e0e649e680d307d20e5c1aa8165076a025c84a8409041e278c406875b0dba480c43188690f461f0c4418af903e60dd49e982ab05f604fc5c58b5f071e29dc17686f706560dc40f3480d823a4b1c1cc83e9072e0d549e680d305ea4254388c1650dba480c43188690f461f0c441865127a604fc0be88008a070bd408e92c707324f3406983e9072e0d540b283cd212a47942818711242a220a388c7110f4b0b1457947118cfe1a6431386dd06ea44cc95f91408a0712bc28186a9858a2bea257c2c517490bd608e92c707324f3406983e9072e0d540b283cd012e479417a875b0b2612bc58f8503181112be8f2809705ea1d6c2c99095095e0b1457444afa3ca025c17a875b0b2604749638399279a034c1f4839706aa059484a84af16f2140e28191f0895f479404b82f50eb6164c08e92c707324f3406983e9072e47fc43187a323ce4e5217ac11d258e0e649e680d307d20e5c1aa8165079a42544f191e50d021cf437388830f4a1e9c432887b21262494a2c890b0e22204432386e5095e0bd40618946823b025c1f492c7072e0d4c1aa829f023a02a4354478f83921cf2354c123024200f44a3411da3ca0fa4963839706a60a7c1e589d9079a1aa408e875b0f1e4cc4126478fa58e0e5c1e683cb07d204743ad8355101a1e3c03c480d81361e3e0e4817d01ad093642d82350486429a08ed1e507d24b1c1cb8353053e0f2c1e6811d101a1aa41aa888d0f1e0932446c9d9101a223208ed2c7079a0f2c35491e507d20e5c1a9829f13b20d5435a811d111b228442dd131047241ca08ed1e507d227641aa88a1023a41dc838871310b504768f283e906aa048c4508121007a223408e80d704d208e4373813f1fed22360458303064e514444648a182fa0df406b489f87d25112354c6b30ced0d361f4834c89d7124c7c2923f09d51a8609f85928d371aa434d869d0d42472244dc7611022504a28ec50b0a39225e46084950971007e3b0801e911b2234880910308d24412446c88d2236117c893488d88c6117488e48898c62324c31b4887a242221c89d86a72265221e89088870d4244c2443c69d2241064e81f8ec90326446a1a3c3471d163e3c1128f82868f0d1c74282271d050d1e11f834688a711b42298eee89730014744945d1d7911b6165811f08d21144770411f88da11ac25c407580ea047c1ad42cb8596535c237845922f121fe0e481d91665163e2ab92788af3163c0cd81990af241ba2c7c58f034a3f523c1c86706061e0c24a84911e7d21c60ec81c91675219e883911f09263d1a20bc64d082e5092411c01528e11aa68eb86a923991f661c094b88f9746a48e888ef22e515662ac924c899b133418145cb8b8653aa106c1c901ad079e0f393b501ad079e10681e70b261f2c3ec41e796a2172c1f581e68b97172c62483ab18f62d442d2930d0aae480c94783e30b46218c61591e702fa4a5c3a747d98b9630ac4118c750fb20eac63d4823a61e172a3ecd3d910c6479ca2f8b508f97479410645b180261f2a001c00313fd062637f8326800707244f387d9254e000c2d283ab14c24a3c9018a3b10c60f941c1817d03fa479c0dc88231215000e9528a470b62062443a88650fb2000c530859303924f644f38b9b14b106260c485928b63291c2c985b10313242c37f870514761f540be81888b631f642d286d510ea21942d8909314c121761678859858a52b23dfc75d0559133626684d70f7d215e63181ba90a716d497885ae8b6716cc8ff484f8d5a4692424c6ab234d101e1568406908b0124092483f8b3e502a411c6ff007e0cac93a431b85ba0c6ca34451582ee145239cc5a50c9f1d6c47046338dba1b6c5bd45bf83961d022cbc1cb0e790e6e0e58650864b109c9a241e38b0e1ce20cec545085d026e5628af10c9e2d4a03ccc7116a100ae01881bd07360f9c03c8c5f01ce16fc01583f3008a07fc06b928d1bc60dfc1a0806e80f301dc32383ad073601e413f809b00da01c44224079837e03ac01880770c8e0e6ca7e85b7123e18cc41180770c8e0674506406fa86a20fc007809a806321241c18079075a0f9c01882a519aa01bc3c58d430c2a00ac0248324806321241c1838500f249648c3830303c618dc01887672865078e03c884907ce0e6c1fc838324b2461c18183850d6a00c40f185968c671d6c9e745978c661d9c2cb41e380ca078a424c3e707360fca03cc39b07ce0fcc0de81bf09460e0c03c8c5f01ce00ac04d8049286a270c9ad4079870a06f40df84a300f200a4037883fa86a287c42988969077004c2d382eb0b0e141a289c6dd0a2520e62d4873d01ba0af241bc5f30bf21b02419c5a7039a1bb2418c725039a1ba2416c983228920aea63931890531764103879c8d4b24744c086a50d5a4712413c4f9292226841cb827e904311748b4428d851a26042fd4351835a0d4210dc07f0435207e36a86dd0db61cf462e8778902711dc02184308d2b1184409451d88c6147491b854c817f0fa438480be8b272c740e68bf30d2a164c2da4015802a35a207cc01501f1004e00a8012903b005467540d7802a035a40dc015149d) (q (ReplayFast.packedGroup 6 0x2a41c1811d07ce506437f91e501b2242c43a886503922a9c8ff94150b250366054838323ca0364129813a81b302a41c1811d07ce479406c88910277072453d40d9818602a41a183e7054600ac152861706760e0c8f283e7244a489c0e4852f13520f2c53d40a9823a0f9ca0c80c30dfe479484a83f310aa0ed41cc8593113e04ec0a981811702242c43a8865157e424c5bb86d50c6602a406c4181858a164a09dd1e5023a21542c983e7212a506406186ff0276054e58f8ae923fe218c8f39213162d04ee8f2811d10aa164c84a83e72832030c37f81c9154e054c53d411d823a030c37f91e503621cf4485887510ca04ec0ff951b0302035a09dc11d23ca030c37f873d121621d443289250c8e424c36a93d90dae21dc3b987990b0e0f1c09d84190b3218a4393854b05521b620d8c1b1027604748f283c103c60de410782930dba480c15588690ef21f0c17f813f05522002107c0c30dfe242c43a8865240604720f1c11d01861bfc0f1861b0e85078e08e8e67023a0f0409d80c30dfe218c43491e70f86078ca8d80d7121616ac36e813f0b3e09520f1c86323ce030c37f81e3121619420f1c13b023a030c37f91e510c6479c36e890b0caa0f0414981e307220da20ffc6e728b21b920d8c1b1071e04720d8c0130eba51bc16a413b86ba425408e80c30dfe479409d83750e7a1b9c485887510ca37bca2c86d705521b9209dd1e50275054e3f591fe82770dd41be86d8823b04748f280130d0204ec1e5865303e6030c0ff83430b4e0724333815300260dd48388629048a166c0458ea682a7004c1a785a706861a04445837520ea40ac40881c502ea3df462f808502a606c20ffc0130b4e0724333838302fa4e0208ec13b0796004c8f2868101864e2c9cb938f0b4e06c408e8d9e83630d3c1a181b10cce0dcc449413b802630fc0ff411d87060bd2061c13b023a004c061838303ff199c0cfc1c90b4d04ee09d819f07ce506408e838323ca07fc58f8a7916ce04fc448837115f60edc987867b02ba0cd47f041ff823a0e0c1f39419033e04ec2d281c915ca193c06b413b823a0f9ca0c819f070604ec986858b01ae0724354413b82761294986855b0d0624fa0efc67b02ba0cd480e419fa61e077a0bfc59303e62be209dc0e70276083a094c58d0025030e08e83ad0b0e0e0c8f283e90186034c0bf812907f250f41cb819f01ae1b643ff81ff07a21b7491881f306b621a485b8211053e1f0c35c85df0d7e0ffc31a419f818605fc094943d023a0e0c8f2840b030105fe07380d3023a077c2c383c7070647941f483a704a60a5c1ad819f02fe191c39b840b03ff1c4436c417f82fe0f120cfc0d709520606901878e825304741f880c30056077c1d6838323ca0fa4455812906820ce415283b30d661ad40f4856d000201642e88cfd083e0602094c11d07e2030c01583e91156039407383ad0b0e0f1c1c191e5025207fc1528211033e0164297862d0d76191c33184a90e6d07fe08e81df075a030c01580e701ca0fc4094838323ca0fa414f86b30d6a07a41ad837105c6317c1e28429030312a49dd860282530fa420284df053e196c1ad40c3823a0fa40c0820f01860bec9a840c3823a077c1d68181069a0cdc1078587078e0e0c8f283e9043a0fe41cc93cd0d12108c09081230156030c0ff809309ea04a409b933f02721b5468181c2884712a449290930c8e1b5499f895d02461b0431692e4843b04740ef8181069a0cdc107838307d2108c10e89e317fd12a606b840b878e161c4368777081621a43e1878f01c20704289440b8816070a10ec3f1024606fc10e85632641108e2c383c70242048c05580c303fe024c27a81370272070c3d0886f10310eb61c1838f05ab0b540e489a30e490e3e398937c85ab19a416287fe83bf0b540ef91e50e62047433d838302ba0e3c1d6813f20510eb6398867b20520504346438f85aa4794398833f83920cd216ac1df23ca04741c180d70fb61cc433d815d10221b649f6877083bf4794398811d0cf60e0c0ae835d07d20fc41c78811212621a43e181df0db21dc415581470bb607cc6a58d4d05aa4a1c3ff41df823a0e3c8f287311022424c434877307e219ec1c1815d06ba0fa419f81df07fe06f41718423076607243c7825309521de20efc1df037a0eb401581bf113e27920efc11d0e620e3c3ae91e50706057433d881108460fc41f481df04a625b444f83b305c6032a211cd4d081704fc3c741bf837e00ac5ff41dfa3ca04741c783710e621d741ae83830cf6204484988690ee60fc419f83e908161f9c0cf83b303be0a94171862d0d66108c62f440ba3ca04741c783710e620d741c1867b1022424c434877302ba0cfc1f483a704b2096c5ff829706b6140c205813500ae1822281c8ad128e14b402b8125009211ea19fc15d067e1ca480c86290add0e3e08e82678eb60fc48f287310cf60e0c0ae858706ba0fa41c785930dba48c4434886d0f861ddc9eb82ab0bb6051c95082d51a9a352c1d9823904ce094c4058a88871f4794398867b070605742c3835d071e140c8f287310cf60e0c0ae880d10d21dcc0e48b19066a04fc16288bb1a9a352c57a818f0d063f4a406d2030d1b072458c450394e62a8491888cb15a50e3e1c784099152035a1c7c6db10160504356901286e307ec985804102490d56277931885f7) (ReplayFast.packedGroup 6 0x4c1f783cb047201fc19981af195e06b42a3808b0a0e046c35b88268237209c139887305ce0c0c08d852910220cf410a8469104108e606d80bd02461dfca8d80ab0d32058c2c38013078e06cc09c81c30f2e1e848f3886f0e6a20440e9850700e2242c37f8538840f09e450f87bc81b70f2ca17828301b609f20a9c33309f2054a098c13100620f2c9bf8013279e025c1c28207057a1fcc3dc928f0fbd081e04b838500260f2c9bf8207043a1e52103c3cb07f20f5404b8385279e004c9bf82070b4e238c340420784721cf42c3820684734a3c41d42078e0a14f4a2f85a9107221dc43c82070d0a1f343db8cad120d08763da82bf0c4904c61e593cf01a30ae428c405f8e0a0f741b282d723ce1f24068800b0e9a0cbc3f9824b184100c639095450b6e08743fd83db0472183402f872b079a1a6440d890b10ea21dc3e087cd0ee609343fc83e7241e0fcc371835d283e0efc16b8973093a1b54197824b0f1a08142b58591054a0a8c293803102620eca126c239043a0aec02f4239878e161c10e87fb0b6e5514390927328be1b8c43a83c9070a21949ec8735122a1e3210ec5b72a8a1c841c183e523ca0fcc3718397079a18341f28bc8841f522c48541f38cca07e437893e4827f04fc2c941e38b0e105a0efc02703ab07342d541b182fa1c1c1729321091905c6382879c82c70054083805f02e206c406b816303ba1c020d8c17100be00540df8261036106fe161839a8363129c02f417180be072c2d3405f836220cc0d8805f10ee1e54382890b0b4d017e0d881070cce1e5430681bf0d0200540b886530b4e1ff43e187cd09361b7c16b836503e60ef417c83db0b461c14547832f0662093c128805e837f00540b8865323ea1f7c2d386430786097a0b8c3cb0c86167c3828171070a47d490787df0742169c342890b280e037443c887b0f8a1dd43d38485097e0ddc26181650fa2166a0b8c68106ca0b5c1bc870507ba190c2cf83cb037e1f7c1f382530b4e242c43a887710f61f043e687a7093a0cbc1988745040a05940b882a3125a243407280e703a604220dfc70507ba190c2cf86850ea621dc3e683608363041c00a8013259606c43ab81d50026198415791bf0ff106c6009877a820f07242d381c90026075c39040158362005420140538116111408340158b62005402985bd0e4a20c41c2928f0b250056418801508b617ea00ac289002a100c14480f1002606fc37487630d0d06fe009947680a706fc41883e500a506fe4188383036319a40e48724826f0e9c715411d804e4f1c3ce4093826e06c409281bf012604dc2da8125036206fc06b83e7283205cc3ad86770152010c020863707120fcc1cc84bd049a047470586730d4a0dcc3c181e6837f02a41f38db70732266a09bd30f07ce50642da81b10cf61d6c09280a916e6021c090838902ba317c1f983970732163c09b85a511720a949989227243a0c9a0d8d1f5079205cc1f394190b6a1d6c092930f015204840df80e501ce06c404385a50b1e16bc2ad89b50536077c29a92550a6618e470093752995077e23987af01ae19dc35281e7109607242a28b5e8363163c04993130b4a23aa0b9d09504a616d43ad83e7283202a417e81df071206c4180872f02e617420efc1df07ce02a412985b50eb60bf41e5930f23ea2dcc04583930182048c6d38c5f040204ac23d82e704fe0e7415241df84a602a41f38059036247d40ef81818302357a0efc5b500b206c48fa83e70152094c3ad82fd212a0f2c9878123005624b41d986d103be06cc1a5860483bf25e468b932904f906c61f380a904a616d43ad82fd212a4c3ca0c83891a26062c180815b18be03144218d5f1c36035c6be928d152d06060428119130905fea5787f082a701fc1a8411f859611b408f84531dbd04ee004869f10910476932926681b30f9c05484068187063474c40a987ce047409d909501b202a4a0c80c323ca0dc442a930f0cf604fc1ba907502fe08e411081f3039244d48618a8910c20d3c3e8413f8dba1b84643413b823a030c1f3834302760f2c44892290a764894015814282770e0c08e80d9027616d43ad93b3151104ee08e813b027e162ca0a80c306760d0c08e83e703c504fe054813b0dba0e0c06c80d7027e054c0f3413fa82a047209dc0a923ca047406c837101860d141c183e7283207cc09f93b10eb604ec81a815d030e3f8a09fc383023a0f9ca0c80d70e722b9206cc11d07ce5064061869901b204fc2c581df06860e0c19d8181005606c43f882c515f6072454541df823a036405483e72832030c37f9095095e484c43b8773058a1f5c370930f175104fe1f3811d2832036409f909501861bfc1f98399058a2bec5ce85a307c6242c2c2887510f21dd4257867f090a131c28b87d30976034c27684350546169496d413f81b20e0c06b80a9027e0724313869907ce0474a0c86a90706030c1a1811d07ce50648f2922926624c3c0ef41e3830200ac0d882a507320fe4987826683630f9c30b9225244e4f0429783f11351060615184ad054d036634c80c307ce03641e58253212a227c1a184a5054a48940a140d981520dd406186ff01b202a20a9c13f1131036606c890b24261e9206cc6dd10ee1dcca0f40a9a3ca036408e80a90706299c1ae83e728322c7c06186ff078e342c9878b1882774c3c08e40d98186))))) (q (q (q (ReplayFast.packedGroup 6 0x22c47a7410982120b9c4fd41098396042215fc02303ba0afa1ffd39b1e9d0fe60d680cb07bf163c2f143dd83960734a6743d187a20f748ac834b231d0f761a7878522c50f468c1914f04e645ea1e1d16904e646ba1dec1ad01160b6606582c38b4a163c3d691bc82e322a4065415383ba2cd2084c1dd166d032e08483830196022caa240cb82120e0caa28053802601fc07a810907060e040d681af06ba22b43b086c301960cc4366872d0dba480c2d183e310c621a48f387730e9e1ca437f82d9127e014c27884ef0a4d032e361801302a605c481082c11082032c233417186aa0f0a0a9c89b116207343bc4109818200c40a9838500c24e3c009807f011606b40d784d105860ef40b884ef07a2499c08443d189de4bdc4978538877b19ec40882f385e61a42161d38f00260d541e18811065e0ef416143c38a5213c43e78910877b4e3c009867b10220ef4139834b0f5e45ea1ded0a304424392161d083044243420b8c4f10a4e15544c54153870e059c0608031010a01fc0a9828d02e209260e681f1856e1fca0b8c0c1006201fc0a98013010a022c0d681af06620f1c1c383cf09a20b0c0f8872d02e2242c43a886527b624943b4864705be032c90541f183e2022c36180270f3a0d7403d88290492384c3d842c3879e004c14482df297e0b6441585e482a7054c16183b785821942161c1cd02a70e1c06080310326004c03f8085035a0cc4a5684d1058603944de815285871e7439683db054e009c33e85a10ea221d44328def28b21da437582df0c0d064e0c994ad055e1762060c2c301810ece03092030dcd0eb6223854c873b111c20d439b888e4cda181c46506050e5e2318302871f1364181437789860c0a1b9c4e106050dc6230830286d311ac181436188b20c0a1adc45706050d4622a8302869f1144181434d889a0c0a1a5c44b06050cf62378302867711a4181432587020c9219cc45f09d5030606084a6806700cc34a431b87020c6a19bc6b10ae90ccea2180128663121c524432f8be6204a18ccc9f00250bee12a94f685f314bc4d740d587be0352139c45d0605064e16082b70fe9056e138827302b506460c8819285eb150c18142e7839a290a171c1cd14650b560e68a408597072c59d42bf83962cca15cc8ff00610ace90783c902aa0e14155c39f10ad026e1e3858703921d0439e923100be218a03cc09b00f10aa635d86a500050a8e43e930c853f005c0d042398472461c35f429ba5ae076414ac1c913e50a4e0dd81a101ad073e0d981ce831b06340d1818f1d45063682a818d1de10a360658c5f02410a2606589b884ef11dc31b41a7934a308a0cac88904d506460ca81a7032104a60098129261901460e4805084e7008400d80f284d70a54240830284cf135c1814261892a34ba0cacee5032a3a72107c013041d0956094858d041d04b609687de84a31d2c3a6859f07ae2cd2087cf7f09a903663ad80d882070df41bd836d155103de07b8103021e3c0208fc47f023d093e41b8430849b219c79f84911e8108e623e843b0605083e018820f0e620b440b1420f841e47944ed420f8062551406083850566083a10cc4110605085e2a291e8842b13c40aa87ce841f39b428c42078a960c0a0fbc20723a207dc8ef4207840e1c3438c91c2840f474c38791b283ef1c4c8e040b1816231a44fb41cf98b6035a09ac43d2a0d01ce1a08073026a4d6a0c4c58f0a6504d609a90911cc6188408fc11f060504d61a08073035a09dc93b81351172158c2b285a51af61eec989925724aa13a421f83890716004c01085c307ce0f2468983b326ea0a5ca6594c7083a2ffa09ac34100e606b409a818283031514526417fa316068c774413382465512096c12d0fde04c60e487f2825b046c901886323ce04b43dc83e5070630fc1cb820f0fe504b69e385e6823717640e687f2818303d41cd80610b6d01be1e59333265a17bc0bf406180c200c4037859702620f2c1df81cb018200543ab8c3f0b4e16fc068c05f2609030603082d1006101be03091f501a200c2030c06f241e030403f806104d6059c0654061818201fc037920f073e0e141e58061017a09e418c4061826204cc35b864700de483c1d083cb2a361a640b191f507aa0e7c1c2827d0242046c09c831700c221d409680da80c3161c030412d8312242a08dc0d30b0e0c7436a873310c61e8c8f380db0b46071c0b281b481b716ac69d87f28183004c098875d00de0e148fa80c10236367a060c06f241e0e1409886b704d6173c091406faa3604c41e5806f24224b1c1d080c101b604cc09682191b3d04ce009875d0261046e0928123017a25ea06dc01302621d74037921107420f2c13f80c1258e546c09886b70246520c6cf40c180de48441d083cb258e546c009813100fe02140458217039e03142a380c104fe036c09685c881b720b42e440c18fda4cf410082071f3e0054266828c80df004c098875d02620fbca8d83cb01b6094c096811b00de09f413f80c10cca26cc932813308fe0162099c13107de036c12983cb023601bc13e80c104fe1acc32380770aee210a08dc2532a360602037c00101b604c41f7951b00de5254000825307964f3466a802b0b860ecc0fb820080df036c129813107de0f2c29d806f01ce0ecc09983ba81b7036c060820701b602f4060951b0d32058c1bc85870262) (ReplayFast.packedGroup 6 0x3eba128c33b06b63eaa0c4cfb11f5a25147dd417b82f63e9c7d6834d1f7505ee0bd8fa3072e3eba0bdc34b06b63ea208ac0ff022905ae1668954822b05ac08a8fb106060d8419e8fa51f564d9c7d9416b822e3a1a04bc13d007a346200dc01b022e042c07f8f03022203fc08b801b1d0e06fc09e803d01ea006ca0a8097270a35b40c4401b803634d408b810b01ea03bca4c92d107ce483c4c281fb1cf204f400282351e8102ee9028e78803703d40df801b017650540b580ef01d60f9c051825082d703d400d80bb25a2045c73c813d01de4254736861f006d02ee08b80ff02223a1c05d811701fe04f40b54097837e025c3ac80ff1f423e749878e0082d73e647d8871f1f6502ee0df80f5057a00fc05d816a8037045c07f8111037e006c00782f302f605841c28855012e1d6417c86371f4238047ce42f9803600642518e8682f7045c07f811102f601ac743417b837e05ec8ed42f3837e0194036807103720e148ed94b085cf18e419342d983960cd2165d4c7064d06fe2538061037d0b2601e8d1c857b045c07f81111d0d0a2607a81cb1b01054e0e5815284eb3d2c7b1871f1ed104b609682bc84a30bf499890b283bb077416882ca844f16944c8420f898e082e16a89f884131b1c10487c6831316940c44209841e1be20c5c18b084107e60e68af083db0b741e7951304a6062c79183e9004a09f20f2c837244906b634482f882e305b4084877902e250545af417182da0b444fd416d80022d7c0b88b3702da2d8418c82bb160d05b60b88b3702da2bd40008b5f056a2c1c0548b290b662d520b8c00116be05b41648af482db00043bc816d160e05cc0b88b3682db1bbc000c77902da2bd40009415166d05b63bc816d0eb60b0459b416d8b6a1de2000c3eb03b20424539812902da00040d682b7160d06b6594812916c22d549e3887510ca06b449241b18d861c9a0b6c3eb021204a45b085871632480c43191e702da2ca49e38b5482db04a40b68b60835b0f3c0f64171859e2d7a0b6cb1907ae0764539877902fa46f45aa86ff2462167c90d400187d604241e782b7160e094c44f818b094a31b400085d1051209f401080c509be07643c4831b14e5051600985a6827b032c0068145282a020c0448385035e06b41c1816d075604f4268813f0cf646f431c850504020bca0b6c1450116022400681ad01960e0c34c816b02da16d431c8759115202640d3870b0baa489c33886a482db06b48de80ca82d74e141ef4145835a0b6205bd3c10167155c49f93af0bc500361738089077a05c406581ad035e0afc00692d3019a4d9404f80b3016e04f62c4809918cd02de0ee81cb02a602dc5918b3c816f04240ee81cb035a132498693dd0aae156c49f8b210bc63aac977847504ea2732059c2e7019606b40d7809924fa032c1de82e702e2003406680b3027a06b42a38083016e0e042688144827b04f44f9414593e224ec4318d8123ce0a9c33e870504a102de1de8109019602cc00680ab13de4a8459187a110de24ea059c3bd019606b40598109261a46f42c686ff016102ce98780ca801b0b9c06581ad001a026623983de801b0ef406581af001a49f4084400d801a072c1de80cb01320e041718705164602c62d183e3039a28f429f4099801a0ef404c8171057e0b9c0658387039a072c51386e1028e13ec0d785a5016202e424b8a0916460512058c1cd0396289c0a383bf0b46161478681c309fa1e842a982d4801b026427d8171077a0afc2c280cb035e0d7405989f30772003405b89ef01623c340e185090f363c443e182ff07a604f433d40b1877a05c415f82e7019606bc24b80b113de27cc27d83870dc2169409e81458cf606c4811902912ce1d7a05bc00d077a02cc0b882bf0b0a0b9c04180cb035a06bc1ae838113e202dc05889f309f604f449d886323ce4f1c4fc413d8c5e0b3c00140b793e227cc1dc84fb1e1a3c140e185090f361e843b9886f0b4a134449d93071e12000c196941e801b0ef4059888102e20afc209813d028e070428589ef070200344f840b382e20ef415f841303ba02cc46980b7027a051c2858b1107022c84006c381035a3c641738083030a059c26884a3001a3cda05bc3bd035e05c415f80b305ce020c06581ad1e1a142478883fb0b4a3c1c05b838109a23c241138f0f08ea163c29a40b78b4a077427d867b260e0b4459d4099816e06bc1ff84fb02e20ef415f82e70106022406581ad0b4a026478580b3016205141fc89ee828b3f341c08167079e27c426889631fce0cb480393f11fae0c3c0fc90050e321b6c271900914021d549c14099877a02dc0d783ff05ce020c0d68185027a05140a381c10a1a3c5c7a983fb1e3e07940b581dd16220e040b384d101322c820b5c1ad1e2e020c0c289ef0702059c4f884d10133128c799800d8132082400640b7835e0ffc1de82e7010606b40e581cd016e051c0e0850d144e3d4c1c083fb09a23c7c1108f32816f0ef40d781ad05ce05c415f81cb039a223c0418fcd1e1602e405b80af1412100c1c082e309a205b40b58fe70eda082c3f4839b1ffe1ebc11684e28807032c2d284fb077a05c40d78a2707f31b8480283fb0cf6163498393c111660a02173c3bd02e206bc1fc806b0122010c01e82bf05ce0ef41fc806b0122032c2c484f113250b9e084821905ce22c480042e78382)) (q (ReplayFast.packedGroup 6 0x2cca58400d86d209cc76c4007800e169437b80070b4a003433d858d0b5d00360578007800e06fc009817d0ec246840548383270206e4277821a800f02dc01a83832a8a00d41c1800d070202dc009835509de001c35f81dd12ea22dc08f8f7f0b8e0b941f4932300e9001e00391b31df6208c17f836104a6461444f9266806b02dc06f8159002619ec02c81ad01be02dc0ac80130cf60b74a63817d041200d41ab82e904364c8c09a80f7859203da104c209148a17dc3604159857255141f282ad0abe19ea06fc0b701be4c8c0df817d2872158c2aa85390e121c1c278946f02b2055437881ad0fb21494016926f116d056600992f724ba0a441c740df816e05f41ab89df0e0e1c2406f94390aaa158c0ac8213002a06b492e86f509b6489434d4213816e05f44ef83570e0e1c2406f94390aaa05640ee82dd1f82078e345897483bb497426d86c0837f06fc01841598026490c0ac82b881bf05f410940b7a82202dc1c08baf0cf502de9b4817d016d02be0ee930c80bb02c4158403f803a016c1e38abf10c6479c32686990b0a00c402e848b07ce27e4485945f03921bfc51b80d70b4a0e0c195817d03fa06e401f927480bb195c4fc405b878e2afc43588510fee218c92291e70c9a161424291f1098e19fc2cf81e300b634ec5e18e610d5e12ec057834d00ba037c9c4839a803b27dc2d182d514a20e8c51a93c510ea219484993d90daa29341968a2b003a28fc4fb81c901ae0e140aa82e70a510e8e1968a2b003a479451f42d5803a0b5451f432d93ee0cb40e68a3e865b0cb406b81c913ed0cb6018832d261e2932196c031065a28d4a438a5107820e0c9ed886323ce0f9427d82eb13ee05f40fe81b9121600fc37f8594865b27dc16a946114a10a1e1438a09039a27aa143c287142e0e8c1e68b9300610a1e1968a1113d60e9450383e30b4615fc1de886323ce1d3c37f82870faa07240be89d4850f28444f583a5140e0f8c2d1857f077a218c8f3874f0dfe0e8c0e489d502fa0e0c1958286877b48c48f28a04874b1df4a2f43a3806216941d183a507aa0f9c1f28a0313d6281c2d18705077a1d643a78a1710ea21949ec8a110b1213c42b884830982283a1dec5b500610b561d5803081bb0b5406e81cd0a010ee632880b90e85098e1f18262871f44e4887834d223104460e488090e8216ac9e3870510ee1dcc088437f87c60f5c3964263890a098a1b9c0270d0a1762029c08b00a50d7636d8170867b2444a6d89ca85cf0cf4196835d0a42013421985f323ca0b9a1aec31f13120a4a19ed1b9065b4c3c018421f912a087a188c6db14010bfe42e801485fb0dcc1c781e685f3338c2a742db85b6456207bc0f722b501e60e4807885e722c40b842ef85de454c769836122910bbe1778303089e45da177cedd06963b9216dceeb0606463a0fcc1f9170d0b3e2a28250859b0734492848685930b243c283511db50b26771837122a1070e0e181cd0b0205c215ec73b273d0a862d2878b1172178a14ac3d104c314c4193424d85b605744a18ffa832f219c130824c8187030c0cb81871d41030e0618fd084ab09548b2919306e23bd212ac25522b60da476d425584e60c0c77641dd83ba162c05980d703b209540ee858b0166035c8f292d705290a7e6818802817f02fc079425583ba16242c5827b03ba162c05980d7040e07742c580b301ae479443f8b9506ee162412a42898c26325a13dd1d5124e049212ac87f22a60864128c1c902d9089e08c829e83c306640cd8187208102ce0ee817d070202cc0dc40b1816204220eec1dd02fa0e040f08213931a06e20f0c1dd02fa15542ab8534836315542ab81b083bb077412a8dfa83bb0fd441741ad87ea077400a8637000e44e440380f90c1606b442c41dd86fe0e0441741b1a5b214ca0d6c2cf002905d600986ed124a4f64a2c86470ed21bac0ba83c48323004c01841898d7a09ec092416b80c20aca088c2070361042e0c2810b028a16da085c731030a1a64417809b0eba0f249e782bb0fe503fe0e485b881ef3bb4227917e81db19ac3ad8488811b3d441a58f5e80db02ec1fe80ff017601b407a85a502160774a21808d01da040c07b8d8900ce26440358539022e09bc70089a5224502360ee810b0b4a01b407f80bb01ea040c088808d1fca010c6128d5d022e001411090ba82230194033821300d609ba085c0bb071503fe05d80ff07160af408b81910342005c73c40ff8b4a02ec41280d680db042c07f806d0716044408b8ec8822b0a840d6410b80da040a07fc0f500da025205dc10b00da06fc00d80f5022e07742da828901761b5407f813d0106448c968815f05dd03fe08b80ff022203d474388a9119d02ee00d811701fe044408580f501763a1c2e78eeb25a20e1c1888d34817703d400d81dd00da045c07f810b027a020c9688fb11f32078438f87171f6602ec7dc410b80da006c085811703ba39e47ab813d1e821c7438f87171eb63d647ae80bb8c561f72036c06d01ea02ec975406d81ea045446780f5022a526408a80f50592173c08a80f505924b4403880ef00364bec129811f00da18dc1c3866b098904560df801b01ea045409e803d012201ac033818902d6169464e418980d206247c682291f350626035818900d209447d5834b1f4a089c1974251869e3e241148f96831306241288fb3069e) (q (ReplayFast.packedGroup 6 0x17c39e40b58d3200840b18587004e21b43bb886323ce02e44018139015a21a43e183c707c6517c3da865f0dba0bb41c880b5024d02e624783b90172517c32f40ad8042007c1e4802710da1ddc43587f710d21dcc43191e7091e1a640b180ad0196035c1c282ab241d032e0e4874106ba06740b840ad891e1a640b18587003e0acc06b80e1039202e432a874110064f141b7819b0aa22134531849e804f123c010801f0d32058c901909327b2516436a802701c207fc32583c9070a50b2042d1e700ff4f1c2d54027818200c434c802102c6480c00f806101ae1e3c0e48027017a424c1ae89250c8e02b42e8807f02461d04382836f003e018406080310b5604449e3805710ee06f416f87cd0bae05943b587f280ff030401880ab039200843a0870506de1a640b18587003e16ac9e3887510ee1e643e68803030e1dac3f983e71a26317a013c6990042058c0608031003e249432383cb02420494791828300ca2fba010c02123ca009c0608191004200c4054807f0b4e018e031920280ff009c0608191004200c4054812d010a0e0c03f40858182064407f8d3b10ea072443292030ccd01fe3368006804f03040c88021006202a40968027055e1b9a010c82f004e0084a56807f010a03040c883310b0e1cb401880cb0156048c06980e702ea218c43687a30eee220c40181650d1d021606080850061032e0608031024a0216045800680ff064c013c07f004e055a03fc027018200c403f83790152021406587430e7a018c73340cb818200c41bc820c810b0304018837901ae06440cf407f804e0084380802103921cb2013c021018200c40c8951b06621cb43b080270d9a480c43191e7000e47cc04584490cfa0dcc07286bd0312137a013c0c10062546c013872d070210dc375807f0bb2098c336837680ff0f3c30581ed063622740bc811902910086010811c80c7486406d402187d603040c8876100620084360801f00c60494003817d0fa20e04101840080c70fac06081910ec200c4065808b0d860fb489c402187d603040c88761004220bc1f5811b003e0f5c003817d0c5618b429c86ff0e0e0754016859f0e9e21d443289250c8e1af4344824880430fac060801f023600c43d7811d000e05f42388587039a06cc092881f027202ac14f401f835a04540df80c1032220740db8031105e014c03f808503a600840b3817700c6007a0e9c0c100620a341db41b7822a03043a085ab037e00c408d882f076e048c07383bb02ce06da0dfc115035a07c20dbce170e7906b60e68114834f1d9c2e9826a8317022c4818145a38e112208ac11b0b0e0f1c013879d105e4f1c70b88750d9a21949ed87350ed21b5427881550f9e045208ec1cd03b2200208dc0c10322169c08d8030822b03040c88031022a051408dc1cd090d045633a837f022a0054a12886323ce133c0e691f1004d045608e882f02360304018858303221d843ce80270e5a12142cf93c710ea21943e982cd21264f6427686470daa1da436086bd02aa14a429381f31222183c2ae8125024606cc05e81150efd046e0608031056e046c0b3818a823b2104a2c886323ce0b0408e41a38346070479e822d1ed5068e80f822d1fe1056602188448267068c61c40f98bf2272a02ec4f90bc501562d2800702fa18b44d286b70d6a015429c856106ae14dc44a84f7075e24f202ac6b50d6e001c0be89a50c5a1d543838a45005a097402e85e30ace13e43228c8f09460e9c1d0839904b606dc1d894b100a901763d781b8809705f4003875500960a3c1ab87090e0e01740f586ba81ef5054058405d8d764d742e4404b82fa0d5c38483a9017e001ca0a870300ba012c21c83d50cfa1bfc34b85c50f8e03bc7ce912302021d3406e895110e901762d284f10b12190434b404b817e001ca0a804b0e0605f41ab87090dfe277c34b89b700b9012e05f800702fa03dc02585fc81ef1d9c0be8007034e307c50f859d040102fe05f80f701f21d7c0be81b9237a358c9c040f987061d7a07bc75d017f16d4a3780f88167099c17e8002815f46648ac8397231d01661b482731d52088475d400d801a0b6a009c4e7109607e2003c0350b6a02bc01a800702fa01640099545024a048c04e80b3002a02fc90481d301ce03e205fc1250246027409980f7192e01c430980bf10221f2a099c29d0092539421881e50d3502ce02c8035015e55140918125016604cc024824e826703dc7b8823881670494091809d02fa48240e9825500e220dc169811e802702bc0094059815e004c0be813d131a02bc01a800700b213c40fe94390a7205542aa8523052249bc361913880b302bcaa28035015e04cc0b382dd02fa04f402c800700fe021405981ad027215f40ac8395079e015462f85e1024202ac41988410cea161ca2c92211005056616e831b03c504ce09e8291003d02ce09e8b97063e06b41e7937929be1b02057d46f006b05f401a80af03720e0c0d8930d0165037e1b4834f04e63b4205bd115065e43fa057c17d006a14e405780b7027a06fc03f80a926824e0205bc0af01671d84009c0132a8902be0be82c280eb28b419a86db129100d60be8035027a263201ac17d264600d41ab8383061224fc8de81b3015e09ac3098074815f001c3b087651bd61a4a01ac70924ce05f401a8075864606e41c18132806b05f4986930f0366) (ReplayFast.packedGroup 6 0x22c070804503d604f40fe8135018e044401a80cb0fc64c9c45994c704f203fc6ae80bb01f202c438282e281f327c438281a2811707ac09e81b5026a031c02280f9019603840f2826108f2022a0f6c1eb027a06d409a80c7008a03e407080cb0cf607940f6811b130607c4222808b8116074c38e83d083db04d406580450cf607ac09e81b5018e03e4088803503da07c6130847883db032c33d81d1052907ae0708135018e01140d981bb02fa01cc0f591b9196612840ac81ed293207c41c281630d6639e4153834701bb03746c041f1826a031c06580e103e607c433b41f381fe0e1a0f8c5f9008a32cc8dc8163079625da0f6c1eb008a04d42fc80c729a603840bb811108e21adc9c1853283d7038409a80c7019609ac0f2c6b7130613920f1c04d0941077e1c08177037e06ac08885350886052c1868151070a011409a80cb280206bc0c8895f02ae18e40bc826b09ca051430481d51cf207761ee831102110756066809f0f3d047645881088117022c0ea40c1822200d2045c08b069e0302045d1010696444201ac08b006a047406d80cb029204f464b861d059504763d78034817346ac8b38273232900d601a8157027a022c0a480db04f6157406581d303aa047405c41d5a226446c3c29102817309ec07081d307da02e424341d383a6454c8a5894522b9074e0e99177069a46220e9c78511de460205cc85f017208d411481d3100a43543c2850e83a700143c290888173454c8a591610966313436d823504520f4483f90cd298e103201ac157027a022c05c8035069e0d6c1a5814904f6455408e83ed11620db40038c18838f16ec7aa400ba7c6002a02ac0550015012e025800a81ef03dc00541bf8542002a04cc099001506f6a0a800a836f178c00541ada636002a076c0ed0015036606c800a833f0b0c005419da5fe002a0b9c1730015064ea21800a8127024c0054191a37a002a0c4c3ab0015061e92d800a82f30a8c00541778b1e002a0bac559001505ae429800a82d3126400541659122002a0b1c5110015055e412800a82931bdc0054147aa42002a09ad30d001504c648f800a825b50440054127a602002a08ec8610015046e42a800a822b21f400541118b4a002a085c5890015041e3aa800a81ff1d6c00540e58eb2002a070c5b50015036e2d7800a81a316b400540cb8b1a002a063c58b001500d600580b9104a04f404586f70b5e1634063800b04e609ec2da871d0e2e0f448be80351c01031e005827b22920cec1f6914d10c2031c1bb88b11889031e4588c4c8173002c412813d011602e437b911104f6030613990fe8173002c412808b069e0d2c005813d01161bdc13d9100816b04a44c1405d8016251c02e40b39152002a031c4090015018600585891265016e302800a808b4c3c0054031801601149879282804f1424084402185fa02cc00e401f8f520e7200ac1332a69002e01380c10016007c010819126f9002e02d80610016018c39e400b804e002c010801523ca0724085401f803e030401880270152002c0e486510042005406081910b4e1d042d985aa803f007c098800a803f008400a82b5003d01860e4800a80b7041c005401f85e2002e01080150182064400586671002009c00f86d92406218c8f391f10b71009e005882e803f007c060819100421efa00fc00b004200541f382bb0fdd002e01080c10322007ca8f801f018200c4030819100b602a41f380b50ca61944931865f0dce0f1c1d986dd07b60b5c1b2886328aa002c3d1813904964984013816516d6386a05ac021058a005202dc0c1032204b401082bb0029007e00f80b50182046c0108015000e02e433a805b03bd02e60608393006102d601082fe815b330c091409b87920c82042c63f054901fe3c9824106d5017e09280c51995014e758822b20c9009e0608031036a014c0d940218d3200840b1801f004e017c03f81c9010a1eac06b945f00c221d4159886527b21e02042c07f00be008400f869902c602140b580c1006207241e3866f0b72517c43a879910ca424c49286d50c8e389c04d87ef04be038406280c70d89026e2788587018200c40b487cf07b204e462f86491005021603f81c90d3200840b180850ee20e943374085804201fc1f1801f00be0f2434c81630b0e0f1c0608031032201848fa944f070a483c0b38703073e181c09a80d30b4602149ec886310da1e8c3bb81c702ca099409c8803015612ac2e58df30fc6325c29c40858c961d1c3b7825f0c7501fe010805f004e1a640b18587078e1d043a180852126249436a835d0c8e01fc43a87990832424c1ae86d5042a0444400408580421d04042886280bf1a640108163078e007c02f874101a21cf202fc6990042058c00f809b00be02b4030865f251e1b9a056c0c10062035c1bc80e080bf1a640108163003e026c0568139016a017c947866e80bf1a640108163015a04e405a920310c6479c0a38027018200c40c8945f0f561dbc02f821d0bc204b205ac6990042058c01380c103221b943da945f10ea219484986d50b822042056c69902c6161c05687b528be21d43cc8865100609b449240ad8dba480c1b1886880bf13d428a87cf084a1b2a013c48f0042007c013886323ce017c03080d7039201fc3a0405f804e21b43bb886323ce1a6401081630b0e0f1c00f80b9100604e405680b50e82)))) (q (q (ReplayFast.packedGroup 6 0x212a024d1010e3e454a01cc84b0e3e065a019c71f1e9d009e361802180860084013914d0066420409e91050222036c065855b01c2011401c8531036a07cc8b4867b0122010411190ce808304f40da84ff084e358a01cd15d027a00e48824033a2ba04f488280330a6200e638b916a806704f488281b523ba07cc8b4402782ee044401380410f5e00cc29940278f5e04440bb8043027a14cc29a90ff20f6211c11190c88043044403380db0196010c0bb8045027a00d40108089004e11d42998535148a06a40be8033063e35b408d810903a2403428591828067287c2fa8053037a4e0a013c13d006600e408d811102ea022c0ce8035057e044401a813d008a036c0658027011601a40244027804e17fc3e38fbe80d304f40d491dd034500e601984790112044406d80cb0aba156c04580e1008a04f401a8039036a14c403483270bfe12c437d937523de47ea034c0ef00d203c4154406980d20b4433c4069822e3eca01cc03300720444045803500d203c4036801b055101b603682a880d300cc8ee808902ea022c0ce8045027a044401a806902c24e3c9c89095010602ec013d189004e4662041c003003a083c29540698222036c065855d0ab603840a58313060a09649aa40398112044406d80cb0ab604f40fe80bf02d61e1c0fd8313084d00ce044811101b6032c2ae855b0116011409e8035006600e40fe80bf02d61e1c05080830cf601a4891408385f20c54213406982ea06740b0867b256a4bac51681f1003900e60458069006611e40888175033a05dc09e8035030a06fc01c8531130e02640418509075a2054920839d082a00ec853408382ee06fc04140998172026411e906320621244194801d03ce134c61340b9a26244d424892ed110e079a04cc223047a15ec24892ed03ce1a74874403982ee06fc04580690222036c09e8185127e06a404180990a1600e204ccff701323f7201cc039073a1f8440b83ad0107449c84f822321c501a62f685e9214d00ce23c808902ea022c0ce8045027a046c01980691f7e044406d80cb006a14c470081eb01ed01a6070813d0222036c065855b02fa07f4005804b1ac6020c891403381c204f408d84790882022408880db0196156c0ba808b033a011401981a9032201a4383804b1ac600b4301808381220c9433d402d805a07a43d9404b93be012c19282c702c101a60d4813d0236044406d80cb008a38040d14033822200d401980498922406c02491aa8043019c0ba804301160674088813d006a001c00c948926ca01a43d780b909e60084248811b057d01a60bb81110a66147c0e340678086011409e806728da01ac0418069000e07b40ea817b209646040e282f283db07b40fc8397046243220fcc23121a907b687f8397222502de28e81c10e2a3d9204cc2231fd9024618a873e8087011402180910c0205e2048c111006a07b41978091211642240ab89890e32423a048c111006a07b4207813d0122444c05b815713121c6488b4091865e044401a81ed008607e404c809100d2080a04cc1f9065e044401a81ed013205dc0be88b90407088c86b41f98e3e044401a81ed065e46040ab89890e36460a0f6c04300d611cc04840c98d5a1aac8d540138502004a050c0c9019a02840ce41d58a721844088826e81bb037419d805481bb03741a782732299037606e91548033004400c809082cf059c1a583972015059e801835b1ffd054688e8397223503761a5917880ab074c1ad83972291014e088800102d501262858108806702ec00e400181c2044402c8157009211d4238844302ce011404586b50046052c0148d4f0f16015402380dd19561f9475680f50d32014c0a88001045600cc82e40019d263aa42858491000207346224151846e08841348ebb092207e2029c053046e088476140dd81d6037405d87e481bb0a9c06e879080ab0494a6880eb054e2da2011c0e10d6a01643168135019604440ab804908ea184c045814504ba00b402a838103be06cc2988885061e07541408e790046082c14394c1058214fc17185a10e910156024861300b218b404580e10d6a09740168475008a06ec0dc80550a621e2c442831700fd016602486130c6a01240888059027a01ac72d80352911016602480070be61e2c2fa87e500b23ab2024c1ed008a04440bb81350a6a14cc06580c7148a054419791b903fe056402488b91cf207743044151822205dc29981ed0c72011408881770a6604d40658a450c2205440f6870b0d9e18d423d813d063e0c741e7937482a307b4088815102ee14d429981a90c2207fc23d830a83ff17cc0bc41ed82fa07960bb81b681a322cc3c480cb01a102be05783c3067623bc8b1406189e2044403088b9048d078e33d8943001b0b6c0068ef306e2458a0d7c9a51cc5022e07081350196031c0f28135008a022c0f180e104d606bc0d481910fc607b40d141f38e3a1c6c8ae41f184ea124c8b491630e3e442a0f6c1770222022c0d48535032218740d78135018e032c08d8677212a02fc31c93990e15068e088826b006a04d406381a303d702ec89141a3822209ac01a80f7826a031c00e81910dfe032c022820b2246131c00180f7127627cc431859f227d03e605d8003041e007205dc2bf0992054a045c135018e032c07081e5011617dc0f681eb027a04d406380cb008a02ec5c893268177) (q (ReplayFast.packedGroup 6 0x1324775810501f63d6c9688fb6807b06f40c9804501c200cc09e81b303be012401e8124809302444a1404383221bfc0228193037a009c2cf80b113e654c449d403d81c204f401981b303be04e40c886ff026a15cc0598045032606f40559329272200f40b88043090e2c4468192a0808705c402183c71aa621b43bb81c280872d6c58f92a10b3e32a201ec573039a0a7c24340338166011409e817d007a09ac8dc8073032606f4019822f29fe062c25c830701760772019c13d024a02cc022817d007a09ac8dc811f0a6201cc04581bd0066225c15f4033816601140c8817d00e600f4024826b237200cc73e8f39044a3c9a01ec1bd00a60e1a019c057008600cc3898f671cf6041c33d830f007900ce02b80430c46047c7bb81070cf60e043c5803280af1c5438f8f6480933d1409e811f00923d8c73f8f690e263dcc02c878b00ad016609e8e7f0686015e1198f3a80933d140248f45027a047c7af870f1eda3dac0838f59027a39f40928113145a14c40ef81b2809304f438c82451cf500f611f8f2480673cf474082331ed5007607080f901ca00cc00e81e709a6072c5a5403381f200f402480330005012626e803f14a900f626384c9000500660098123003217d407087af01fe00c69c1802b82ee016a00cc0130246048406280bd007a04a41e5802b027a038407f86370032015c13f83a7009200c409187af03c901260bb8911035a012482f809a809304f43d7805d071100662f780ff003100ae1e5811b07e622d42f780188027012401580ef0026027408c80f300e206f49b74049805603bc0098271013a1dfc08c80f300e2012406285c30c1e016403581cf032a10cc0aa806300a20632035c0ff0d790166062806a809303141e5804900b225c4035c1bd0169016602483a102ca06bc31b4049818a01241d0816526dd01260248129079625c42f781bd0ce101261e5825712e2197498f402b80260f2c0b983e70056094c8968049265a4cca024c25307ce39b49968a9680270f2c009817304a6526413e8301143d004e1e580ef0cb2269c09280a501460a0c00981bd003302d4318401381da09dc0b4400d90e2018a005c00d001604440228018801b002c09281350216031c8ea400b8026002c02c826a8017019c1358049001a01ac7d891890232461c0708187231a002c351808280d709ac024800d011a0464070818700d502367dd88ef1f4d01ae00580c901050126046811100920814069801300ce1864153806b0516003409a8157008a032c05a94c707c202bc5ef86db17c902360098835088a019a041c84b03cd01ae069812300b30304041404981a6012402c806b011a09cc19d834f219e1ebc864408d80d6432c1cb834b21b61ebc869406b80d6432c1818ebc80d709cc1b48eba80b3048c06092dd25510126024894d00920164477806b2646438a035c0d300921ebc091405980924c8c866404980ce004e31b800d80d605d407086b7033a003406b820700260a24024400d81c203fc19980c100aa01140468059001a078c048c1cd066901ae09a80e104d6019c03580c70016043a009c175033a038407f8177030a1ebc0488013276e0482048c185007a0d640db408d8326011452285f102221bcc3648a0a8107081c03140698a821b6c128402190fe21c432685408017020c00580ff01ca260c31b8021088a09aa010c00b01fe18dc034400b804218dc045800b0106025413540698106019a010c00b01061adc0108067086a002404a400b8106002c01080c101ae01141288b9510fe0ddc034400b810602d40058c9700cd020e83e85f9053a254c0418021011a03941f889770ced02364a9802129a6042c09381770579008635b802081074e744a9829280db0664807402184d60114a69400b8d6e18da000c06700aa044406d81490196008407f8001001501a610c82f522a5019e06e81d280ab0bbc06f804985de012476a87851dbd012e14d88de80930bbc1a883712295010e7a187131e9901060de80350112002421a811102ee14d40be80398222036c0bb8479022a18e42994035801210d408881770a6a14cc0be8d6c8043002408880350042067c0d484350c6e025c361808d0382059c80a402782a6082a010c0b3124d00660ab892680170afc08482190cf604740e891628013044401a8185027a010c033808b02ea06740108623004e002400c88ef29120e5c9b2805502a206d48078531016d0026004862308f2044406d80cb0ab60384022813d1f7e448c298867b0f8e06d42ff80910082261a004c62308f2110404480e10222036c065855d0ab605d4045819d02ee011409e8035030a189c024811b00d2007424881dd00724d9404f800902fa07f400580f723ba02441a4804a801306fc0369129236e1c543ee800880db188c28e871f1ff244f48ee823c80d3044401a80ba8093044401a800303ce1324019c1cb16b1009e01080670086009c09e80490c4611e42208089022204f401a806902020434036803325a21c7c7d3406d9e7e4b447ca40698c46044406d80cb0aba156c0ba808b033a0384022813d006a007403481972206441c05086a70006046c0ee8713221644343e3867b0fba14c42ff92b7009607f2034c0690e3e08b486640698222036c2ad8175011606740bb8045027a00d46ae821f03fa01a49c8932909960282034c01d0e3e) (ReplayFast.packedGroup 6 0x48c092809d001602cc11780ce802305cc054804501c2001c09180190026003c07f806301ca001c0928011016601e45fe80c28023003c0084019815202b2008c0b30079001e005800708ea05dc008861100b50046005800708ee004400e800f00c600640ba80e101ca17340ce8079010e42740128121012654540288020804b002c0038477002200740078063003205d407080e50b9a067403c8087213a0464067809f279a0144a928021a1e20884857401d8022001c017800f0022002c0038475000a05d423b819d0a910046005800702ea05dc23a847701c2003c02986b7020e03fc00e819d0b42035c1be83e3008a016c12880690dfe085a003c00b000e003c0598135008a110406b80cb0042013400891e5004a1a940e48b5916ce05c441f8b2c804b47941e4800b01c2032c2ae8111010e02040078abd01a21c2c49f80e30306495c67f94bf07de0092010c00f0166035c024800f0166035c00381350042152443886a5267a00dc01589cc8043003c022815d026a032c05980d7067e19ec01886a100424064298818f1fa500c600780d70d4a19dc0b98051109e472a010c6a1203a40643899026800f002c0708087001e02cc022817708f2035c19e81b700b646e40108007108e15e2017d31f016602d2009c5ef001e038406c831900260f9c9178085096d006e092800b04d608bc2fc8178802f048c092809d0efe005c07080b3026a011414980cb196601cc13586b7066e006c33b402b80e63aac49f40278246089c092402182ee002c09a805b036235b401c400583ca0014070804d006a009c00380211fe6446a003c12f0016021c0078d7b0dfa47940034027804e0014027803480430694036400580560014005896508f205dc0bc8639068a06da008c0e1009a001e094875e800b013400380050bea00c2003c2210042004401a90d9008600bc0038004805f00bc01d4043831e40e2003c00b08ee432c86c8087009a001c308802a8077066c7f440078076002c0079191263e438486e850904d2001c17582f70dfa3fa2010c04d00160044070808102be1854a4f931f0152010c3af4011806a009c7728011031e3a72008c01100e600843f2404f9dca0694764404d806a01260e4801c8083002c043800f22363fcc0248045250500d60078062804f01ec08f8011004717cc0ac8178804317cc0278178803f04a4010401d866604440ab81bd003a121c2c3800114d62ccc00f886910da203c3b98777008a05b436d85450282374c21788031132125c2498b2101562bb403b900f1c4a008c090829902b5007e0de801d0222121c9ec8149166d007608881d9003d006e8f79228802311ec02a400f801200040b140098002002431b80450012000401a8189001e1c0c5b9812301160e141c1899902564cc46b6835f0c123ab409f870f0275003e0048001006a00741c283830022003c50f835f0312182400d8a2c80231854848935b296206ca007c001001200741c28383006a0624007801127165264013909109a1009e1af802726620a9a008c00f00220004004801d070a0d7c01a818900de20f40749331008228b424590f504563bfa020c00100120e141af803503120b640ed40278f22182403a80d4803b00040048035037205f405981bb003a05dc01386130c6206fc2fa823a801301340228057009a002421a804100cd015e0598041124d013602b804d070a09ac3b38383031204440a481770cf606fc02c8a2d060d016608f826b0166002c0a28b730246056422180cf02e603ca02bc0b3009a0e140c4811101ea015c0a48e790cf62e7c96881da80af1b54059863d009a0e0c1c2826b031201641f883ef05b2015c0888147029a146c0d580a70ad1016609682d8809b09ac05981b902fa06ec290804d064e01640aa806080b3013431c843280af156c09a405381c203fc0008b948093063c81f8133214a063c0298049020204347bc8f1500ca4b42024c177031e07847e58053008a02cc09981850302044429a80490bba124c78a4053808a02cc09990a5040e061407a808102ee044409a85350f5e156c2ae844108e607840c78fcb207e40f4821815d0d5a0ce478a8bfd256e08b481b4049a14a023c0c7903c808704c4060919105f60e3201ed50126264d640c14033a256063c8224023800201140c9867b0222007c0118c9103b20932011c0010719007e000815701ad001e2f6801f03e90006088815700460004022842b07ee1b4c003863903ee0c9c07f8033050a0e1a019c023000e0004022842b0c720004011804507ee1b4c216800f0022534c8ea892720fa07dc07f800b01d6047407e84e7050d00060118033000201548128023000e147c0c84001804600cc00581110f5e03840ab8000806709ac01e8066804701140598033004606ec0dc80270a62010c135804d29fe0c9a021c023006606ec0dc817d02ee04440de8053034e22e403f4027823e11ec02681fe804705dc01980e1016601140c9808b022206f40448009018210d40db853302fa211c48186ff1c0218e401c80231396080431186b5004e0afc0cb836d06ea0dec5f340278a8e033404f82a704fe24d41da8049004e04242cf84b50e9e21d443b88650ee64f6c39180d504463e1a01ec435001100ce0c98045027a00cc0d9940101c2077c0bb81110a6a110c05981bd009200f401382bf0086))) (q (ReplayFast.packedGroup 4 0x4142006c00701e202a4913921d02e6003c0bb8111016600f429b4007800e048c092809d001a03cc00880b32a0100460038125018a01140038123024a027400680f300e209c44a7800a801b007400983e90022001c092800f01c205d400b8019054a0054108800d00fa0d9c66585eb00363f1401080630166007a010c00b0c5a1c1c016401b800e0074007802700c5006600e801307d2001c091800f074e0a5c09b8353004e14c406b8019023d005600e8011000e003c648801500c5005e070801d00260fa40038123002e04dc152801b0c2a139200ec011001e0e34070801d0022001c09180e7024a0274010800d00460044003812301ce049404e801d01c2004c010800d02ea05dc005800f033a044409a8045039e05ac29b855d02de2ff431681428043002c010826b19261392010c1ef1965007600780630022001c09280130682005c0068175001e0d149e4800b003a18ac316802d071a332c17082cf1d59003600786bb0d4a003200ec01102c5005601380148027004c00880070246039c0078cc30716040c007801901ae049403f8047143e04a40918125013a011c01481a1004e0c5c0a780690065006602f807e8027001c009801b0d75004e0088007024a002c0078063016604d4022826b045e1524250898110e1004600381730022) (q (ReplayFast.packedGroup 2 0x3940048007000a000400580b3007e000a005c00102c5001e0028a01039227a2000c0e101fe00040258005801e018c0248007001e002c00280f10166024a005c00d000b02cc0058007001e152400f800524be05fa005c0070016003c0598549003e001423a861924be46548c5822d0486063c86e804124ee) (ReplayFast.packedGroup 0 0x2c000800900c500060eb800b01c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35781 : (runProg 6 (evenMask 217) (s35781,get4 s35781 0) p35781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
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
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h108 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7250 u108 108),(R u1 Z3 1)⟩,⟨(R Z933 u84 84),(R Z4782 u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5620,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6562,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,(R Z3981 u79 79),Z7525,Z174⟩,⟨(R Z1144 u88 88),Z4957,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5828 u103 103),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2796 63),Z6729,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u16 Z362 16),Z4318,(R Z7689 u104 104),(R u16 Z362 16)⟩,⟨Z1335,(R Z5224 u79 79),Z1335,Z1335⟩,⟨Z2140,Z6114,Z2140,Z2140⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6890,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u107 Z558 107),Z4571,(R Z7776 u108 108),(R u107 Z558 107)⟩,⟨Z1442,Z5441,Z1442,Z1442⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6374 u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3359,(R Z7088 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7282 u64 64),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4821,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1753,Z5667,Z1753,Z1753⟩,⟨(R u113 Z2617 113),(R Z6598 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4042,(R Z7547 u108 108),(R u65 Z227 65)⟩,⟨Z1194,Z4984,Z1194,Z1194⟩,⟨Z1967,Z5988,Z1967,Z1967⟩,⟨Z2846,Z6774,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4386,(R Z7708 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1358,(R Z5247 u79 79),Z1358,Z1358⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨(R (R u60 Z3073 60) u64 64),Z6950,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4631 u103 103),(R Z7810 u104 104),(R u16 Z582 16)⟩,⟨(R u93 Z1490 93),(R Z5483 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z6412,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3458,Z7126,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R Z7346 u108 108),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z4851 u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u107 Z1799 107),Z5715,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2719 113),(R Z6634 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4114,Z7583,Z285⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5014,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2003,Z6024,Z2003,Z2003⟩,⟨(R (R Z2892 u88 88) u104 104),Z6812,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z472 14),Z4450,Z7727,(R u14 Z472 14)⟩,⟨Z1394,(R (R Z5269 u79 79) u103 103),Z1394,Z1394⟩,⟨(R u60 Z2256 60),Z6212,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3205,(R Z6984 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4694,(R (R Z7831 u64 64) u108 108),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1507 29),Z5540,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),(R Z6446 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7160,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R Z7494 u108 108),(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),Z4899,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1831,(R Z5764 u103 103),Z1831,Z1831⟩,⟨Z2771,Z6682,Z2771,Z2771⟩⟩,⟨⟨Z323,(R (R Z4222 u79 79) u103 103),(R Z7609 u104 104),Z323⟩,⟨(R u93 Z1287 93),Z5047,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,Z6066,Z2049,Z2049⟩,⟨(R u60 Z2962 60),Z6850,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4523 u103 103),(R Z7750 u108 108),(R Z510 u78 78)⟩,⟨(R u20 Z1415 20),(R Z5296 u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2319 109),Z6272,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7017 u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4743 u103 103),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5577,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,Z6528,Z2522,Z2522⟩,⟨Z3637,Z7212,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R Z7256 u64 64),(R u1 Z12 1)⟩,⟨(R u20 Z944 20),Z4802,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5630 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6572 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z182,Z3990,(R Z7532 u108 108),Z182⟩,⟨Z1148,Z4962,Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5864,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,(R Z6741 u108 108),Z2817,Z2817⟩⟩,⟨⟨Z366,Z4333,Z7693,Z366⟩,⟨Z1344,(R Z5230 u79 79),Z1344,Z1344⟩,⟨Z2150,Z6128,Z2150,Z2150⟩,⟨(R u107 Z3045 107),Z6904,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z567,(R Z4590 u103 103),(R (R Z7797 u104 104) u108 108),Z567⟩,⟨(R (R Z1463 u84 84) u124 124),Z5459,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2356 109),Z6382,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3384,Z7098,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7291 u64 64),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4828,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1758,Z5675,Z1758,Z1758⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6608 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z244,Z4062,Z7554,Z244⟩,⟨(R Z1198 u88 88),Z4991,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1972 u104 104),Z5996,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u24 Z2853 24),Z6796,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4394,(R Z7713 u108 108),(R u1 Z408 1)⟩,⟨Z1368,(R Z5251 u79 79),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6164,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6954,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z593,(R Z4636 u103 103),(R (R Z7816 u64 64) u104 104),Z593⟩,⟨(R u93 Z1494 93),Z5492,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2453 16),(R Z6420 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3495,Z7131,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7363 u108 108),(R u65 Z68 65)⟩,⟨(R u20 Z1013 20),Z4857,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1819,Z5721,Z1819,Z1819⟩,⟨Z2742,(R (R Z6652 u64 64) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R Z294 u78 78),(R Z4199 u79 79),Z7588,(R Z294 u78 78)⟩,⟨(R u24 Z1216 24),(R Z5021 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2034,Z6032,Z2034,Z2034⟩,⟨(R u113 Z2927 113),(R Z6831 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z483,Z4462,(R Z7733 u104 104),Z483⟩,⟨Z1401,(R Z5275 u79 79),Z1401,Z1401⟩,⟨(R u60 Z2261 60),Z6220,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3209,Z6988,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4702,(R Z7836 u64 64),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1527 93),Z5546,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z6498,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,(R Z7171 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7499,(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),(R Z4925 u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1835,Z5779,Z1835,Z1835⟩,⟨Z2775,Z6692,Z2775,Z2775⟩⟩,⟨⟨(R Z347 u79 79),(R Z4227 u79 79),Z7619,(R Z347 u79 79)⟩,⟨Z1304,(R Z5209 u79 79),Z1304,Z1304⟩,⟨Z2055,(R Z6076 u108 108),Z2055,Z2055⟩,⟨Z2982,(R Z6858 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z518,Z4533,Z7756,Z518⟩,⟨(R u60 Z1420 60),Z5420,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),Z6282,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4749,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,(R Z7219 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7266 u104 104),(R u65 Z20 65)⟩,⟨Z980,Z4806,Z980,Z980⟩,⟨Z1723,Z5645,Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4006,(R (R Z7539 u104 104) u108 108),(R Z190 u84 84)⟩,⟨Z1161,(R Z4971 u103 103),Z1161,Z1161⟩,⟨Z1936,Z5960,Z1936,Z1936⟩,⟨(R Z2836 u103 103),Z6748,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4340 u103 103),(R Z7697 u104 104),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1349,(R Z5236 u79 79),Z1349,Z1349⟩,⟨Z2157,Z6136,Z2157,Z2157⟩,⟨(R u60 Z3056 60),Z6914,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z573,Z4603,(R (R Z7801 u104 104) u108 108),Z573⟩,⟨(R u29 Z1477 29),Z5469,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z6392,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3422,Z7103,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z7314,(R u1 Z38 1)⟩,⟨(R u20 Z998 20),Z4836,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6616 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z261 14),Z4078,Z7558,(R u14 Z261 14)⟩,⟨(R u24 Z1203 24),Z5002,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1976 u104 104),(R Z6004 u108 108),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,Z6801,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),Z4406,Z7718,(R u65 Z440 65)⟩,⟨Z1383,(R Z5258 u79 79),Z1383,Z1383⟩,⟨(R u107 Z2235 107),Z6182,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3158,(R Z6958 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z612 u80 80),Z4654,(R Z7821 u108 108),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),Z5516,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6428,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3508,(R (R Z7145 u104 104) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z87,Z3829,(R Z7372 u104 104),Z87⟩,⟨(R u29 Z1051 29),Z4874,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1823,(R Z5730 u103 103),Z1823,Z1823⟩,⟨Z2750,Z6660,Z2750,Z2750⟩⟩,⟨⟨(R Z299 u78 78),(R Z4207 u79 79),Z7594,(R Z299 u78 78)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z5027,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2039,Z6046,Z2039,Z2039⟩,⟨(R u113 Z2939 113),Z6839,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,Z4495,(R Z7740 u64 64),Z499⟩,⟨Z1407,(R Z5281 u79 79),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6242,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6995,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z785 16),Z4715,(R Z7841 u64 64),(R u16 Z785 16)⟩,⟨(R u93 Z1533 93),Z5554,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2513 113),(R Z6508 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7183,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,Z7516,(R u65 Z127 65)⟩,⟨Z1128,(R (R Z4929 u79 79) u103 103),Z1128,Z1128⟩,⟨Z1847,(R Z5792 u103 103),Z1847,Z1847⟩,⟨Z2781,Z6704,Z2781,Z2781⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4237 u79 79),Z7623,(R (R Z351 u79 79) u103 103)⟩,⟨Z1321,(R Z5213 u79 79),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6084,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2992,(R Z6865 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z534 u43 43),Z4538,(R Z7762 u64 64),(R Z534 u43 43)⟩,⟨(R u60 Z1426 60),Z5426,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),Z6358,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3327,Z7029,Z3327,Z3327⟩⟩,⟨⟨Z883,(R Z4772 u79 79),Z883,Z883⟩,⟨Z1645,Z5603,Z1645,Z1645⟩,⟨(R u113 Z2550 113),(R Z6544 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,Z7225,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7275 u108 108),(R u65 Z24 65)⟩,⟨(R Z984 u84 84),Z4815,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,Z5656,Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,(R Z4018 u103 103),(R Z7543 u104 104),Z194⟩,⟨Z1187,Z4980,Z1187,Z1187⟩,⟨Z1945,Z5976,Z1945,Z1945⟩,⟨Z2840,Z6759,Z2840,Z2840⟩⟩,⟨⟨Z380,Z4370,(R Z7704 u64 64),Z380⟩,⟨Z1354,(R Z5240 u79 79),Z1354,Z1354⟩,⟨Z2162,Z6146,Z2162,Z2162⟩,⟨(R u60 Z3066 60),(R Z6925 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4615,(R Z7805 u104 104),(R u16 Z577 16)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R Z6400 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3452,(R Z7120 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R Z7324 u104 104),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4844,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1787 u43 43),(R Z5709 u103 103),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6624 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z4102,(R Z7566 u64 64),(R u14 Z267 14)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5007,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨(R Z2887 u104 104),Z6807,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z459,Z4430,(R Z7722 u64 64),Z459⟩,⟨Z1389,(R Z5263 u79 79),Z1389,Z1389⟩,⟨(R (R u107 Z2239 107) u108 108),Z6200,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3183 u61 61),Z6965,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4666,(R Z7825 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5532,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3548,(R Z7150 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,Z7390,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4885,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5745,Z1827,Z1827⟩,⟨Z2762,(R Z6672 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z310,(R Z4212 u79 79),(R (R Z7605 u104 104) u108 108),Z310⟩,⟨(R u29 Z1260 29),(R Z5034 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2043,Z6058,Z2043,Z2043⟩,⟨(R u60 Z2950 60),Z6845,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4518,(R Z7745 u104 104),(R Z506 u78 78)⟩,⟨Z1411,(R (R Z5288 u79 79) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3306,(R Z7010 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4739,Z7846,(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1564 29),(R Z5562 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6516,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R Z7207 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3884,(R Z7521 u64 64),Z139⟩,⟨Z1140,(R Z4935 u79 79),Z1140,Z1140⟩,⟨(R (R Z1865 u104 104) u108 108),Z5809,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2785,(R Z6723 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z357,(R Z4246 u79 79),Z7630,Z357⟩,⟨Z1328,(R Z5218 u79 79),Z1328,Z1328⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6096,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R Z2996 u124 124),Z6871,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z546,Z4553,(R Z7770 u104 104),Z546⟩,⟨(R u20 Z1430 20),(R Z5435 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z7057,Z3339,Z3339⟩⟩,⟨⟨Z927,(R (R Z4776 u79 79) u103 103),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),Z5610,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3677,Z7243,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z7251,(R u1 Z4 1)⟩,⟨Z934,Z4799,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5621,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩⟩,⟨⟨Z176,(R Z3982 u79 79),Z7528,Z176⟩,⟨(R Z1145 u88 88),(R Z4958 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,(R Z5830 u103 103),Z1871,Z1871⟩,⟨(R u63 Z2804 63),Z6734,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u24 Z363 24),Z4322,(R Z7690 u108 108),(R u24 Z363 24)⟩,⟨Z1336,(R Z5225 u79 79),Z1336,Z1336⟩,⟨Z2144,Z6118,Z2144,Z2144⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6893 u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z559 u79 79),Z4572,(R Z7779 u108 108),(R Z559 u79 79)⟩,⟨Z1445,Z5449,Z1445,Z1445⟩,⟨(R u45 Z2337 45),(R Z6376 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,Z7089,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7284,(R u65 Z29 65)⟩,⟨(R u20 Z991 20),Z4822,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1754,Z5668,Z1754,Z1754⟩,⟨Z2628,(R Z6600 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),(R Z4054 u79 79),(R Z7549 u108 108),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z4986,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,Z5990,Z1968,Z1968⟩,⟨(R u24 Z2847 24),Z6775,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4388,(R Z7709 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1359,(R Z5248 u79 79),Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z6156,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6951 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4632 u103 103),(R (R Z7811 u64 64) u104 104),(R u16 Z583 16)⟩,⟨(R u93 Z1491 93),(R Z5484 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6414,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3460,Z7128,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,Z7347,(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4852,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u107 Z1800 107),(R Z5717 u103 103),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2726 113),(R Z6636 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,(R Z4194 u79 79),Z7585,Z286⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5016,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2031,(R Z6026 u64 64),Z2031,Z2031⟩,⟨Z2893,Z6813,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z476 14),Z4451,(R Z7729 u64 64),(R u14 Z476 14)⟩,⟨Z1395,(R Z5270 u79 79),Z1395,Z1395⟩,⟨Z2257,Z6214,Z2257,Z2257⟩,⟨Z3206,(R Z6985 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4695,(R (R Z7832 u64 64) u108 108),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5542,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2506 113),(R Z6448 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7161,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,Z7495,(R u1 Z104 1)⟩,⟨(R u24 Z1098 24),(R Z4922 u79 79),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1832,Z5769,Z1832,Z1832⟩,⟨Z2772,Z6684,Z2772,Z2772⟩⟩,⟨⟨Z325,(R (R Z4223 u79 79) u103 103),(R Z7612 u108 108),Z325⟩,⟨(R u93 Z1292 93),Z5049,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2051,(R Z6070 u104 104),Z2051,Z2051⟩,⟨Z2965,(R Z6855 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z511 u78 78),(R Z4524 u103 103),(R Z7751 u108 108),(R Z511 u78 78)⟩,⟨Z1416,(R Z5303 u79 79),Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6274,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3314 u127 127),(R Z7019 u108 108),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u16 Z797 16),Z4744,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5579,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),(R Z6530 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3639,(R Z7214 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,Z7259,(R u1 Z15 1)⟩,⟨(R u20 Z945 20),Z4803,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5633,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6574 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z185,Z3994,Z7533,Z185⟩,⟨(R u24 Z1154 24),Z4964,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1917 109),Z5954,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2820,Z6742,Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4334,Z7694,(R u24 (R u16 Z367 16) 24)⟩,⟨Z1345,(R Z5231 u79 79),Z1345,Z1345⟩,⟨Z2151,Z6130,Z2151,Z2151⟩,⟨(R (R Z3047 u124 124) u127 127),Z6907,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z569,(R Z4591 u103 103),(R (R Z7798 u104 104) u108 108),Z569⟩,⟨(R (R Z1464 u84 84) u124 124),Z5464,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z6384,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R Z7099 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7309,Z35⟩,⟨(R u24 (R u20 Z995 20) 24),Z4829,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1759,Z5676,Z1759,Z1759⟩,⟨Z2660,(R Z6610 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z247,Z4066,Z7555,Z247⟩,⟨(R Z1199 u88 88),(R Z4994 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5998 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u24 Z2856 24),(R Z6798 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u1 Z415 1),Z4402,(R Z7715 u108 108),(R u1 Z415 1)⟩,⟨Z1374,(R Z5253 u79 79),Z1374,Z1374⟩,⟨Z2187,(R Z6168 u64 64),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6955,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z594,(R Z4642 u103 103),(R Z7818 u108 108),Z594⟩,⟨(R u93 Z1495 93),Z5499,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2456 u64 64),(R Z6422 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3503,(R Z7137 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,Z7364,(R u65 Z69 65)⟩,⟨Z1042,(R Z4868 u103 103),Z1042,Z1042⟩,⟨Z1820,Z5723,Z1820,Z1820⟩,⟨Z2744,Z6654,Z2744,Z2744⟩⟩,⟨⟨(R Z295 u78 78),(R Z4202 u79 79),(R Z7589 u104 104),(R Z295 u78 78)⟩,⟨(R u24 Z1217 24),Z5022,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2035,Z6034,Z2035,Z2035⟩,⟨(R u113 Z2928 113),(R Z6832 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,Z4470,(R Z7734 u108 108),Z488⟩,⟨Z1402,(R (R Z5277 u79 79) u103 103),Z1402,Z1402⟩,⟨(R u60 Z2262 60),Z6222,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6989,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4703,Z7837,(R u16 (R u14 Z779 14) 16)⟩,⟨(R u93 Z1528 93),Z5547,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z6500,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3574,Z7177,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R Z7500 u64 64),(R u65 Z118 65)⟩,⟨(R u24 Z1109 24),(R Z4926 u79 79),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1836,Z5781,Z1836,Z1836⟩,⟨Z2776,Z6696,Z2776,Z2776⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4234 u79 79),Z7620,(R (R Z348 u79 79) u103 103)⟩,⟨Z1307,(R Z5210 u79 79),Z1307,Z1307⟩,⟨Z2056,Z6078,Z2056,Z2056⟩,⟨Z2989,(R Z6860 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z524,Z4534,Z7757,Z524⟩,⟨(R u20 Z1421 20),Z5421,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2324 109),Z6284,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,Z7025,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4769 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5594,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6538 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,(R Z7220 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R Z7269 u104 104),(R u65 Z21 65)⟩,⟨Z981,Z4808,Z981,Z981⟩,⟨Z1730,Z5648,Z1730,Z1730⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4008,(R Z7540 u104 104),(R Z191 u84 84)⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R (R Z2837 u103 103) u127 127),Z6750,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z371 16),Z4350,(R Z7698 u108 108),(R u16 Z371 16)⟩,⟨Z1350,(R Z5237 u79 79),Z1350,Z1350⟩,⟨Z2158,(R Z6138 u104 104),Z2158,Z2158⟩,⟨(R u60 Z3060 60),Z6918,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z574,Z4607,(R (R (R Z7802 u64 64) u104 104) u108 108),Z574⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5471,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2363 109),Z6394,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3424,(R Z7106 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z7318,(R u1 Z39 1)⟩,⟨(R u20 Z999 20),Z4838,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1763,Z5698,Z1763,Z1763⟩,⟨(R Z2677 u84 84),(R Z6618 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u14 Z262 14),Z4080,Z7559,(R u14 Z262 14)⟩,⟨(R u24 Z1204 24),Z5003,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1983,Z6006,Z1983,Z1983⟩,⟨Z2868,Z6803,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z4414,Z7719,(R u65 Z446 65)⟩,⟨Z1384,(R Z5259 u79 79),Z1384,Z1384⟩,⟨(R (R u107 Z2236 107) u108 108),Z6184,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6961,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4655,(R (R Z7822 u64 64) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5521,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6430,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3527,(R Z7146 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7377 u108 108),Z88⟩,⟨(R u93 Z1070 93),(R Z4879 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5733,Z1824,Z1824⟩,⟨Z2753,Z6664,Z2753,Z2753⟩⟩,⟨⟨Z300,(R Z4209 u79 79),(R Z7597 u104 104),Z300⟩,⟨(R u24 Z1225 24),(R Z5029 u103 103),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2040,Z6048,Z2040,Z2040⟩,⟨Z2942,(R Z6840 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z500,Z4496,(R (R Z7741 u104 104) u108 108),Z500⟩,⟨Z1408,(R Z5283 u79 79),Z1408,Z1408⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6250,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6998,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4734 u79 79),(R Z7842 u64 64),(R u16 Z786 16)⟩,⟨(R u93 Z1535 93),Z5555,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3593,Z7185,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,Z7517,(R u65 Z128 65)⟩,⟨Z1131,(R Z4930 u79 79),Z1131,Z1131⟩,⟨Z1848,Z5797,Z1848,Z1848⟩,⟨Z2782,(R Z6708 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4238 u79 79),Z7625,(R (R Z352 u79 79) u103 103)⟩,⟨Z1322,(R (R Z5214 u79 79) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6086,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),(R Z6866 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z536 u43 43),Z4539,(R Z7767 u64 64),(R Z536 u43 43)⟩,⟨(R u20 Z1427 20),Z5427,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2329,Z6360,Z2329,Z2329⟩,⟨Z3333,Z7034,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z894 20),(R Z4773 u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5604,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3671,(R Z7240 u104 104),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7278,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),Z4816,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,Z5658,Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z6590,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4020 u103 103),(R Z7544 u104 104),(R u1 Z195 1)⟩,⟨Z1190,Z4981,Z1190,Z1190⟩,⟨Z1946,Z5978,Z1946,Z1946⟩,⟨Z2841,Z6768,Z2841,Z2841⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4374,(R (R Z7705 u104 104) u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,(R Z5242 u79 79),Z1355,Z1355⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨(R u60 Z3067 60),Z6946,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4623 u103 103),(R Z7806 u104 104),(R u16 Z578 16)⟩,⟨(R u93 Z1487 93),Z5477,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6406,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3454,(R Z7121 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,Z7330,(R u1 Z45 1)⟩,⟨(R u20 Z1003 20),Z4845,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1788,Z5710,Z1788,Z1788⟩,⟨(R u49 Z2682 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z4103,(R Z7580 u104 104),Z270⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5010,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z1998,Z6014,Z1998,Z1998⟩,⟨(R (R Z2889 u88 88) u104 104),Z6808,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z465 14),Z4434,Z7723,(R u14 Z465 14)⟩,⟨Z1390,(R Z5264 u79 79),Z1390,Z1390⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6202 u104 104),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3195,Z6968,Z3195,Z3195⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4667,(R (R Z7826 u64 64) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),Z5533,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z6438,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3550,(R Z7152 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,Z7490,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4887,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,(R Z5753 u103 103),Z1828,Z1828⟩,⟨Z2763,Z6674,Z2763,Z2763⟩⟩,⟨⟨Z315,(R Z4218 u79 79),(R Z7606 u104 104),Z315⟩,⟨(R u29 Z1261 29),Z5037,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2044,Z6060,Z2044,Z2044⟩,⟨(R u60 Z2958 60),(R Z6847 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4519,(R (R Z7747 u64 64) u104 104),(R Z507 u78 78)⟩,⟨Z1412,(R (R Z5290 u79 79) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z6262 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3310,(R Z7013 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4740,(R Z7847 u64 64),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1565 29),(R Z5564 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,(R Z7208 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z7522,Z141⟩,⟨Z1141,Z4953,Z1141,Z1141⟩,⟨(R (R Z1866 u104 104) u108 108),Z5812,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2786,(R Z6724 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u16 Z358 16),(R Z4247 u79 79),(R Z7631 u64 64),(R u16 Z358 16)⟩,⟨Z1329,(R Z5220 u79 79),Z1329,Z1329⟩,⟨Z2136,(R Z6100 u64 64),Z2136,Z2136⟩,⟨Z2997,(R Z6873 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z547 107),Z4556,(R Z7773 u104 104),(R u107 Z547 107)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5436,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6368,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3351,Z7082,Z3351,Z3351⟩⟩,⟨⟨(R Z930 u84 84),(R Z4777 u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5612,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6554,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,Z7245,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z7254,(R u1 Z5 1)⟩,⟨Z936,Z4800,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5623,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z6568 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z178,(R Z3983 u79 79),(R Z7530 u64 64),Z178⟩,⟨Z1146,Z4959,Z1146,Z1146⟩,⟨(R u45 Z1873 45),Z5845,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2807 63),Z6735,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u16 Z364 16),Z4326,Z7691,(R u16 Z364 16)⟩,⟨Z1341,(R (R Z5227 u79 79) u103 103),Z1341,Z1341⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6901,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z565,Z4575,(R Z7786 u64 64),Z565⟩,⟨Z1451,Z5454,Z1451,Z1451⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6378,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7285,(R u65 Z31 65)⟩,⟨(R u20 Z992 20),Z4824,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1755,Z5670,Z1755,Z1755⟩,⟨(R u60 Z2645 60),(R (R Z6604 u104 104) u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4055 u79 79),(R (R Z7551 u64 64) u108 108),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),Z4987,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z5992,Z1969,Z1969⟩,⟨(R u24 Z2850 24),Z6793,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4390 u103 103),(R Z7710 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1360,(R Z5249 u79 79),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6158,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6952 u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4634 u103 103),(R Z7812 u104 104),(R u16 Z584 16)⟩,⟨(R u93 Z1492 93),(R Z5486 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6416,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,(R Z7129 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,Z7350,(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4854,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z1814 u103 103),Z5718,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2731,(R Z6644 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z289,(R Z4195 u79 79),Z7586,Z289⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5017,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2032,(R Z6028 u64 64),Z2032,Z2032⟩,⟨(R u49 Z2895 49),Z6815,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z477 14),Z4452,Z7730,(R u14 Z477 14)⟩,⟨Z1396,(R Z5272 u79 79),Z1396,Z1396⟩,⟨(R u60 Z2258 60),Z6216,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3207,Z6986,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z729 16),Z4696,Z7833,(R u16 Z729 16)⟩,⟨(R u29 Z1509 29),(R Z5543 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),Z6494,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3569,Z7165,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7496,(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),(R Z4923 u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1833,Z5770,Z1833,Z1833⟩,⟨Z2773,(R Z6688 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z329,(R (R Z4224 u79 79) u103 103),(R Z7615 u108 108),Z329⟩,⟨(R u93 Z1293 93),Z5052,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2052,(R Z6072 u104 104),Z2052,Z2052⟩,⟨Z2978,(R (R Z6856 u104 104) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4526,(R (R Z7753 u64 64) u108 108),Z512⟩,⟨(R u60 Z1417 60),(R Z5305 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),Z6278,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7020 u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4746,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5582,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z6532 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,Z7216,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7262,(R u1 Z18 1)⟩,⟨Z962,Z4804,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5634,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6576 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3998,Z7534,(R Z188 u84 84)⟩,⟨(R u24 Z1155 24),Z4968,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1920 u103 103),Z5956,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6745,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z368 16),Z4336,Z7695,(R u16 Z368 16)⟩,⟨Z1347,(R Z5233 u79 79),Z1347,Z1347⟩,⟨Z2152,Z6132,Z2152,Z2152⟩,⟨(R u60 Z3054 60),(R Z6910 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4592 u103 103),(R (R Z7799 u104 104) u108 108),(R u16 Z570 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5465 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z6386,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3386,(R Z7100 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7312 u104 104),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4831,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1760,(R Z5682 u103 103),Z1760,Z1760⟩,⟨Z2666,(R Z6612 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z255 14),Z4070,(R Z7556 u64 64),(R u14 Z255 14)⟩,⟨Z1200,Z4997,Z1200,Z1200⟩,⟨(R Z1974 u104 104),(R Z6000 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u24 Z2859 24),(R Z6799 u108 108),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u1 Z421 1),Z4403,(R Z7716 u108 108),(R u1 Z421 1)⟩,⟨Z1380,(R Z5254 u79 79),Z1380,Z1380⟩,⟨(R u107 Z2233 107),Z6170,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6956,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,(R Z4643 u103 103),(R Z7819 u108 108),Z599⟩,⟨(R u93 Z1496 93),Z5501,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6424 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3505,(R Z7138 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R (R Z7370 u104 104) u108 108),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4869,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R Z5725 u103 103),Z1821,Z1821⟩,⟨Z2748,Z6656,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u78 78),(R Z4203 u79 79),(R Z7590 u108 108),(R Z297 u78 78)⟩,⟨(R u24 (R u20 Z1218 20) 24),Z5024,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2036,Z6036,Z2036,Z2036⟩,⟨(R u113 Z2933 113),Z6833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z489,Z4486,Z7735,Z489⟩,⟨Z1404,(R Z5278 u79 79),Z1404,Z1404⟩,⟨(R Z2264 u43 43),Z6224,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6990,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4704,(R Z7839 u64 64),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1530 93),Z5549,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),(R Z6502 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,Z7178,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R Z7514 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R Z4927 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1837,Z5784,Z1837,Z1837⟩,⟨Z2778,(R Z6698 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z349 u103 103),(R Z4235 u79 79),Z7621,(R Z349 u103 103)⟩,⟨Z1315,(R Z5211 u79 79),Z1315,Z1315⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2990,(R (R Z6862 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z529,Z4535,(R Z7758 u64 64),Z529⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5422,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2325 109),Z6350,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,(R Z7026 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4770 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5598,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2532 49),(R Z6540 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3647,Z7221,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R Z7272 u108 108),(R u65 Z22 65)⟩,⟨Z982,Z4809,Z982,Z982⟩,⟨Z1733,Z5653,Z1733,Z1733⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4013,(R Z7541 u104 104),(R Z192 u84 84)⟩,⟨Z1174,Z4975,Z1174,Z1174⟩,⟨Z1940,Z5966,Z1940,Z1940⟩,⟨(R (R Z2838 u103 103) u127 127),Z6753,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4352,Z7699,(R u24 Z372 24)⟩,⟨Z1352,(R Z5238 u79 79),Z1352,Z1352⟩,⟨Z2160,(R Z6140 u104 104),Z2160,Z2160⟩,⟨(R u60 Z3061 60),Z6921,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z575,Z4608,(R Z7803 u104 104),Z575⟩,⟨(R u93 Z1484 93),(R Z5473 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2381 u78 78),Z6396,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3427,Z7118,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R Z7319 u64 64),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4840,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6620 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z263,Z4088,Z7564,Z263⟩,⟨(R u24 Z1205 24),(R Z5004 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1984,Z6008,Z1984,Z1984⟩,⟨Z2871,Z6804,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z4422,Z7720,(R u65 Z447 65)⟩,⟨Z1385,(R (R Z5260 u79 79) u103 103),Z1385,Z1385⟩,⟨(R (R u107 Z2237 107) u108 108),Z6194,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6963 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4656,(R Z7823 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,(R Z5524 u103 103),Z1500,Z1500⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6432,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3531,(R Z7148 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R Z7379 u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R Z4881 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5736,Z1825,Z1825⟩,⟨Z2754,Z6666,Z2754,Z2754⟩⟩,⟨⟨Z308,(R Z4210 u79 79),(R Z7598 u108 108),Z308⟩,⟨Z1254,(R Z5031 u103 103),Z1254,Z1254⟩,⟨Z2041,Z6050,Z2041,Z2041⟩,⟨Z2946,(R Z6841 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4498,(R Z7742 u104 104),Z501⟩,⟨Z1409,(R (R Z5285 u79 79) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6254,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3304,Z7003,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z787 16),Z4736,Z7844,(R u16 Z787 16)⟩,⟨Z1553,(R Z5559 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,Z7204,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,Z7519,(R u65 Z129 65)⟩,⟨Z1138,(R Z4932 u79 79),Z1138,Z1138⟩,⟨Z1854,Z5798,Z1854,Z1854⟩,⟨Z2783,(R Z6712 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z353,(R Z4239 u79 79),Z7627,Z353⟩,⟨Z1323,(R Z5215 u79 79),Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z6088,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),(R (R Z6868 u64 64) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z541,Z4546,(R Z7768 u64 64),Z541⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5433,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7035 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z908,(R Z4774 u79 79),Z908,Z908⟩,⟨(R Z1654 u88 88),Z5606,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),Z6548,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,(R Z7241 u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7280,(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R Z4818 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4030,(R (R Z7545 u64 64) u104 104),(R u65 Z221 65)⟩,⟨Z1192,Z4982,Z1192,Z1192⟩,⟨Z1948,Z5980,Z1948,Z1948⟩,⟨Z2843,(R Z6771 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4378,(R Z7706 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1356,(R Z5243 u79 79),Z1356,Z1356⟩,⟨Z2180,Z6150,Z2180,Z2180⟩,⟨(R u60 Z3068 60),Z6948,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z579,(R Z4624 u103 103),(R (R Z7807 u64 64) u104 104),Z579⟩,⟨(R u93 Z1488 93),Z5479,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,Z7122,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,Z7343,(R u65 Z62 65)⟩,⟨(R u20 Z1004 20),Z4849,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1789 u43 43),Z5712,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2708 113),(R Z6630 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4104,(R Z7581 u108 108),Z276⟩,⟨(R u24 Z1209 24),Z5012,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1999,Z6016,Z1999,Z1999⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6810 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4438 u103 103),Z7724,(R u14 Z466 14)⟩,⟨Z1391,(R Z5266 u79 79),Z1391,Z1391⟩,⟨(R u107 Z2241 107),(R Z6204 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3196,Z6969,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4668,(R Z7827 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5534 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6440,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3551,(R Z7155 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,Z7491,(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),Z4894,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1829,Z5754,Z1829,Z1829⟩,⟨Z2764,Z6676,Z2764,Z2764⟩⟩,⟨⟨Z320,(R Z4219 u79 79),(R Z7607 u104 104),Z320⟩,⟨(R u93 Z1281 93),Z5038,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z6062,Z2046,Z2046⟩,⟨(R u60 Z2959 60),(R Z6848 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4520,(R Z7748 u108 108),(R Z508 u78 78)⟩,⟨Z1413,(R Z5293 u79 79),Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R Z6266 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7014 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4741,(R Z7848 u64 64),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5567,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,Z7209,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z163,Z3886,(R Z7523 u104 104),Z163⟩,⟨(R Z1142 u88 88),Z4955,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1867 u104 104),(R Z5818 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2787,Z6725,Z2787,Z2787⟩⟩,⟨⟨(R u24 Z359 24),Z4314,(R Z7632 u64 64),(R u24 Z359 24)⟩,⟨Z1330,(R Z5222 u79 79),Z1330,Z1330⟩,⟨Z2138,Z6102,Z2138,Z2138⟩,⟨(R Z2998 u124 124),Z6876,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4559 u103 103),(R Z7774 u104 104),(R u107 Z548 107)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5438,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2334 45),(R Z6370 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩,⟨⟨(R Z931 u84 84),(R Z4779 u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5613,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6556,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3682,Z7246,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,Z7255,(R u1 Z8 1)⟩,⟨(R u20 Z941 20),Z4801,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6570 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,(R Z3984 u79 79),(R Z7531 u104 104),Z180⟩,⟨(R Z1147 u88 88),Z4961,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z5848,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2810,(R Z6740 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R u24 Z365 24),Z4330,Z7692,(R u24 Z365 24)⟩,⟨Z1342,(R Z5228 u79 79),Z1342,Z1342⟩,⟨Z2146,Z6126,Z2146,Z2146⟩,⟨(R u107 Z3041 107),Z6903,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z566 16),Z4583,Z7789,(R u16 Z566 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5455,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6380,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3382,Z7092,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7290,(R u65 Z32 65)⟩,⟨(R u20 Z993 20),Z4827,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1756,(R Z5672 u103 103),Z1756,Z1756⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6606 u104 104),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4056 u79 79),Z7552,(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),Z4989,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u104 104),Z5994,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2852,Z6795,Z2852,Z2852⟩⟩,⟨⟨Z406,(R Z4392 u103 103),(R Z7712 u108 108),Z406⟩,⟨Z1363,(R (R Z5250 u79 79) u103 103),Z1363,Z1363⟩,⟨(R Z2185 u108 108),Z6160,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6953,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4635 u103 103),(R Z7813 u104 104),Z585⟩,⟨(R u93 Z1493 93),Z5489,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6418 u104 104),Z2435,Z2435⟩,⟨Z3465,(R Z7130 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R Z7362 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z1009 20),Z4855,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨Z2734,(R Z6648 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z292,(R Z4198 u79 79),(R Z7587 u64 64),Z292⟩,⟨(R u24 Z1215 24),Z5019,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2033,Z6030,Z2033,Z2033⟩,⟨(R u113 Z2921 113),(R Z6817 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4454,(R Z7731 u64 64),(R u14 Z478 14)⟩,⟨Z1400,(R Z5273 u79 79),Z1400,Z1400⟩,⟨(R u60 Z2259 60),Z6218,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3208,Z6987,Z3208,Z3208⟩⟩,⟨⟨(R Z750 u13 13),Z4701,Z7835,(R Z750 u13 13)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5544,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2508 113),Z6496,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3570,(R Z7169 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7498,(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R Z4924 u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1834,Z5772,Z1834,Z1834⟩,⟨Z2774,Z6690,Z2774,Z2774⟩⟩,⟨⟨Z332,(R Z4226 u79 79),Z7618,Z332⟩,⟨(R u93 Z1299 93),(R Z5208 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2053,(R Z6074 u108 108),Z2053,Z2053⟩,⟨Z2979,(R Z6857 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z513,Z4527,Z7754,Z513⟩,⟨(R u20 Z1418 20),(R Z5308 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2322 109),Z6280,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R (R Z7021 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4747,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6534,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,Z7217,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R (R Z7265 u104 104) u108 108),(R u65 Z19 65)⟩,⟨Z979,(R Z4805 u103 103),Z979,Z979⟩,⟨Z1712,Z5643,Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z4005,Z7536,Z189⟩,⟨(R u24 Z1158 24),Z4969,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R Z2835 u127 127),(R Z6747 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4338 u103 103),(R Z7696 u64 64),(R u24 Z369 24)⟩,⟨Z1348,(R Z5235 u79 79),Z1348,Z1348⟩,⟨Z2156,Z6134,Z2156,Z2156⟩,⟨(R u60 Z3055 60),Z6911,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4595,(R (R Z7800 u104 104) u108 108),(R u16 Z572 16)⟩,⟨(R u29 Z1473 29),Z5468,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z6388,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7313 u108 108),(R u1 Z37 1)⟩,⟨(R u20 Z997 20),Z4833,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1761,(R Z5685 u103 103),Z1761,Z1761⟩,⟨(R Z2675 u124 124),(R Z6614 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4074,Z7557,(R u14 Z256 14)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4998,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1975,(R Z6002 u108 108),Z1975,Z1975⟩,⟨(R Z2861 u64 64),Z6800,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4404,(R (R Z7717 u64 64) u108 108),(R u65 Z434 65)⟩,⟨Z1382,(R Z5256 u79 79),Z1382,Z1382⟩,⟨(R u107 Z2234 107),Z6178,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6957,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R Z4644 u103 103),(R Z7820 u108 108),Z605⟩,⟨(R u93 Z1497 93),Z5511,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6426,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R Z7371 u104 104),(R u65 Z71 65)⟩,⟨(R u29 Z1050 29),Z4872,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,(R Z5727 u103 103),Z1822,Z1822⟩,⟨Z2749,Z6658,Z2749,Z2749⟩⟩,⟨⟨(R Z298 u78 78),(R Z4206 u79 79),Z7591,(R Z298 u78 78)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5025,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2038,Z6038,Z2038,Z2038⟩,⟨(R u113 Z2934 113),Z6834,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,Z4494,Z7738,Z495⟩,⟨Z1406,(R Z5280 u79 79),Z1406,Z1406⟩,⟨(R u45 Z2298 45),Z6238,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6994 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4714,Z7840,(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1531 93),Z5552,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R Z6504 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7181 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R Z7515 u108 108),(R u65 Z126 65)⟩,⟨Z1120,(R Z4928 u79 79),Z1120,Z1120⟩,⟨Z1838,(R Z5791 u103 103),Z1838,Z1838⟩,⟨Z2780,(R Z6700 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4236 u79 79),(R Z7622 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨Z1317,(R Z5212 u79 79),Z1317,Z1317⟩,⟨(R Z2107 u43 43),Z6082,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2991,(R Z6863 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z533,Z4536,Z7761,Z533⟩,⟨(R u60 Z1423 60),(R Z5423 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2326 109),Z6352,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z7028,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4771 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,Z5601,Z1639,Z1639⟩,⟨(R u113 Z2549 113),(R Z6542 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7273 u108 108),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),Z4811,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1734,(R Z5655 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2612 113),Z6586,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4016,(R Z7542 u104 104),(R Z193 u84 84)⟩,⟨Z1186,Z4977,Z1186,Z1186⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6757 u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4362,Z7702,(R u24 (R u16 Z373 16) 24)⟩,⟨Z1353,(R (R Z5239 u79 79) u103 103),Z1353,Z1353⟩,⟨Z2161,(R Z6144 u108 108),Z2161,Z2161⟩,⟨(R u60 Z3062 60),Z6922,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4614,(R Z7804 u104 104),(R u16 Z576 16)⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R Z6398 u64 64),Z2382,Z2382⟩,⟨Z3451,Z7119,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,Z7321,(R u1 Z42 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z4841 u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1786 u43 43),Z5708,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6622 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z265 14),Z4094,(R Z7565 u64 64),(R u14 Z265 14)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5005,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1987,Z6010,Z1987,Z1987⟩,⟨Z2877,(R Z6805 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z455,Z4426,Z7721,Z455⟩,⟨Z1388,(R Z5261 u79 79),Z1388,Z1388⟩,⟨(R (R u107 Z2238 107) u108 108),Z6198,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6964 u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4659,(R Z7824 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6434,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3540,(R Z7149 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R Z7380 u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4884,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5743,Z1826,Z1826⟩,⟨Z2757,Z6668,Z2757,Z2757⟩⟩,⟨⟨Z309,(R Z4211 u79 79),Z7599,Z309⟩,⟨(R u29 Z1255 29),(R Z5032 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z6052,Z2042,Z2042⟩,⟨(R u60 Z2947 60),Z6842,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z505,Z4506,(R Z7744 u104 104),Z505⟩,⟨Z1410,(R (R Z5287 u79 79) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3305,(R (R Z7009 u104 104) u108 108),Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4737,(R Z7845 u64 64),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5561 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),Z6514,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,Z7205,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,Z7520,(R u65 Z130 65)⟩,⟨Z1139,(R Z4933 u79 79),Z1139,Z1139⟩,⟨Z1860,Z5807,Z1860,Z1860⟩,⟨Z2784,Z6717,Z2784,Z2784⟩⟩,⟨⟨(R u24 Z356 24),(R Z4245 u79 79),(R Z7629 u64 64),(R u24 Z356 24)⟩,⟨Z1327,(R Z5217 u79 79),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6092,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R Z2995 u124 124),Z6869,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4547,(R (R Z7769 u104 104) u108 108),(R u107 Z542 107)⟩,⟨(R u60 Z1429 60),Z5434,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6364,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z7036 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z926,(R Z4775 u79 79),Z926,Z926⟩,⟨(R Z1655 u80 80),Z5608,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),Z6550,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,Z7242,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z7281,(R u65 Z27 65)⟩,⟨Z988,Z4819,Z988,Z988⟩,⟨Z1752,(R Z5664 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4032,(R Z7546 u108 108),(R u65 Z226 65)⟩,⟨Z1193,(R Z4983 u103 103),Z1193,Z1193⟩,⟨Z1949,Z5986,Z1949,Z1949⟩,⟨(R u24 Z2844 24),(R Z6772 u108 108),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4382,(R Z7707 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1357,(R Z5245 u79 79),Z1357,Z1357⟩,⟨Z2181,Z6152,Z2181,Z2181⟩,⟨(R u60 Z3072 60),Z6949,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z580,(R Z4630 u103 103),(R Z7808 u104 104),Z580⟩,⟨(R u93 Z1489 93),(R Z5481 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6410,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3456,Z7125,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R Z7345 u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z1005 20),Z4850,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1791 u43 43),Z5713,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2714 113),(R Z6632 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z4106,Z7582,Z277⟩,⟨(R u24 Z1211 24),(R Z5013 u103 103),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2001,Z6020,Z2001,Z2001⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6811 u108 108),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z471 14),Z4442,Z7725,(R u14 Z471 14)⟩,⟨Z1393,(R Z5268 u79 79),Z1393,Z1393⟩,⟨(R u60 Z2254 60),Z6210,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3197,Z6982,Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4693,(R Z7830 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5537,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2498 49),Z6444,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3563,(R Z7156 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R Z7493 u104 104),(R u1 Z102 1)⟩,⟨Z1095,Z4896,Z1095,Z1095⟩,⟨Z1830,Z5757,Z1830,Z1830⟩,⟨Z2768,Z6680,Z2768,Z2768⟩⟩,⟨⟨Z321,(R Z4220 u79 79),(R Z7608 u104 104),Z321⟩,⟨(R u93 Z1286 93),Z5040,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z6064,Z2047,Z2047⟩,⟨(R u60 Z2961 60),(R Z6849 u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z509,(R Z4522 u103 103),(R Z7749 u108 108),Z509⟩,⟨Z1414,(R Z5294 u79 79),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7016 u108 108),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4742,(R Z7852 u64 64),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1567 29),Z5568,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6524,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,Z7210,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z172,Z3946,(R Z7524 u108 108),Z172⟩,⟨(R Z1143 u88 88),Z4956,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5819 u103 103),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2795 63),Z6728,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4316,Z7688,(R u24 (R u16 Z361 16) 24)⟩,⟨Z1333,(R Z5223 u79 79),Z1333,Z1333⟩,⟨Z2139,Z6106,Z2139,Z2139⟩,⟨Z2999,Z6878,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R Z4560 u103 103),(R (R Z7775 u64 64) u104 104),(R u107 Z554 107)⟩,⟨Z1440,Z5439,Z1440,Z1440⟩,⟨(R u45 Z2335 45),(R Z6372 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3353,(R Z7087 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z932 u84 84),(R Z4780 u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5615,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,Z7248,Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35781 ok35781)
