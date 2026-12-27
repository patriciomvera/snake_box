import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s33320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 1098987168514834502) (lf 57349)) (node (lf 1351843) (lf 864777995511398430) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1044913185855504398) (lf 16577781959) (lf 16577781959))) (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 810743595673223214) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 891820483057057819) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856913489) (lf 9002893895968383074326) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911371) (lf 963877534855512118) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 7231799291609604079624) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652350) (lf 130849266335776) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6715326495144419672198) (lf 7084333434206809341976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 1080987063388209236) (lf 1548349) (lf 1548349)) (node (lf 140752589668568) (lf 8781713103371979554824) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391789) (lf 140748629082150) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3178857) (lf 9076897071433748742214) (lf 1335431)) (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 108856349032475) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 81369229426708) (lf 7449976939) (lf 7449976939))) (node (node (lf 1253513) (lf 963877533244899358) (lf 1253513) (lf 1253513)) (node (lf 131403384938639) (lf 8265006131814288850990) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 1130534361642156102) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 9003074039953478221846) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 109962102161480) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 7527172407557188288576) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1044909887320227848) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 140753461166112) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188937) (lf 98966247473176) (lf 31338296188937) (lf 31338296188937)) (node (lf 516151) (lf 74772159619080) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 7305649320498383061004) (lf 1990887) (lf 1990887)) (node (lf 3473723) (lf 972886383511781432) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 1099009158747635792) (lf 4630683653)) (node (lf 15637733541) (lf 7084369473998944649260) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906181) (lf 1130511269615927332) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 1044916484390387732) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217674757) (lf 13087637548) (lf 42334217674757) (lf 42334217674757)) (node (lf 167133284139052) (lf 1080959575597367342) (lf 167133284139052) (lf 167133284139052)) (node (lf 7718215763) (lf 135254426697755) (lf 7718215763) (lf 7718215763)) (node (lf 16443654324) (lf 118758396182560) (lf 16443654324) (lf 16443654324))) (node (node (lf 12147925125) (lf 13086916686) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542169) (lf 12885590080) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 972878683709046792) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8707755005684329529380) (lf 3195149) (lf 3195149))) (node (node (lf 972878684850667668) (lf 10201186328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197728441) (lf 1130531059214909452) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 1098955282677628940) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 891820483728162884) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 734173610880778264) (lf 9003074085033454960744) (lf 4764803079)) (node (lf 11745468587) (lf 8855337969871575646252) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 1130531060959739942) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 1153011674626949142) (lf 7449960527) (lf 7449960527))) (node (node (lf 11610988677) (lf 878301994975412276) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 900818886755680308) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1130538762775740532) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 1044942872669356064) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301523) (lf 16107462768) (lf 87421443301523) (lf 87421443301523)) (node (lf 499739) (lf 1008918473160114252) (lf 499739) (lf 499739)) (node (lf 6375989279) (lf 8781541966586139164680) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 1153055656032239652) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798350) (lf 7895990176750040891422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 1130538755930636302) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 8781388847497343172622) (lf 7986815079) (lf 7986815079)) (node (lf 3539279) (lf 1062968272469459012) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 1062968272603676742) (lf 548871)) (node (lf 1351717) (lf 7527172388865490616350) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 137998776270870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258185) (lf 1044953870336065550) (lf 7047258185) (lf 7047258185))) (node (node (lf 1188963496369373188) (lf 878300893987373086) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877763625100) (lf 7379517380278345973806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 138003206406212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194665) (lf 8707754997987748134934) (lf 7584194665) (lf 7584194665))) (node (node (lf 9530605704) (lf 900827140743299136) (lf 9530605704) (lf 9530605704)) (node (lf 65424767508503) (lf 109963377180726) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 8707538817509052563464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419248833) (lf 127557845188640) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7896026205551489900678) (lf 783709903683698712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559221) (lf 131955757547606) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 9076870015751124008968) (lf 942181) (lf 942181)) (node (lf 3309873) (lf 8707908129171172032550) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3342697) (lf 130856380121168) (lf 1335443)) (node (lf 10847144912192639614982) (lf 7084333445201925619756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 14495776795) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1107966880112705556) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 1071952929991475342) (lf 900815588220796974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434569) (lf 16846094416) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 9076897045045469675542) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074117) (lf 963880284506996808) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 109964048269376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 140746615422984) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 7231871364596804927524) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 7379562404179991855128) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575607) (lf 1130531058946473992) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 828739302619283468) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 118759604486200) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 140753998102608) (lf 11074084997)) (node (lf 12416491657) (lf 100067101294636) (lf 12416491657) (lf 12416491657)) (node (lf 1044953874296258756) (lf 138003206144036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057627309) (lf 9003074038853966594068) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1207006484530044932) (lf 878301994572759086) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12282405043) (lf 11677630510) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771729391762) (lf 1130534363923857512) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974963) (lf 882806686598234144) (lf 974963) (lf 974963))) (node (node (lf 17044108140551) (lf 1597518) (lf 17044108140551) (lf 17044108140551)) (node (lf 11511056563710617616408) (lf 123158187999296) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101305037) (lf 882780299124572168) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 1044925280483409956) (lf 3260687) (lf 3260687))) (node (node (lf 221195) (lf 123155503644696) (lf 221195) (lf 221195)) (node (lf 140750441922748) (lf 1130538755796418572) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 9003056020057410568204) (lf 16443580645) (lf 16443580645)) (node (lf 3293511) (lf 8781541999571487998020) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617434119) (lf 864780748853870616) (lf 1153052362060709992) (lf 2617434119)) (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130538757541249062) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 7231952421693516349462) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603750411) (lf 918833290969448500) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740181) (lf 7896125296833490157620) (lf 101716973740181) (lf 101716973740181)) (node (lf 12617996332616565440534) (lf 8707493781512778776584) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913337) (lf 1107993268392067104) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985504407) (lf 6641539518842936737816) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455200006170) (lf 117661435084876) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14967038111) (lf 118756383260680) (lf 14967038111) (lf 14967038111)) (node (lf 3277089) (lf 7305793449980110340134) (lf 3277089) (lf 3277089))) (node (node (lf 122056462221454) (lf 7527082316872943042590) (lf 122056462221454) (lf 122056462221454)) (node (lf 46734412128261) (lf 1130494775867523092) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 7231952417295469838350) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 140751985475652) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 8707908146763358076998) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 8855355976573503766558) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575462789314) (lf 1130534358420930582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175145191) (lf 675621313334919188) (lf 16175145191) (lf 16175145191))) (node (node (lf 1188989885655097350) (lf 878307491057238046) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 7449468967) (lf 7896026214343152943150) (lf 7449468967) (lf 7449468967)) (node (lf 44535523106831) (lf 1130537660042870852) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107241) (lf 1062931982679932950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1163400) (lf 963877535526600768) (lf 1163400) (lf 1163400)) (node (lf 93694038668630720082395158) (lf 1080963973643878454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622395033) (lf 1153003977105915912) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303352131776) (lf 17181638688) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 13745439023113) (lf 6715425574329711493144) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548469) (lf 1130485978969063432) (lf 1548469) (lf 1548469)) (node (lf 876611) (lf 738667307118886924) (lf 876611) (lf 876611)) (node (lf 3408183) (lf 1153055656166457382) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3309933) (lf 1062977062656868432) (lf 872488965)) (node (lf 15503581351) (lf 8264925065921484406828) (lf 15503581351) (lf 15503581351)) (node (lf 12101532526851584983048) (lf 138004682096672) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943787) (lf 972878684514353172) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 819749701120606252) (lf 9597722763) (lf 9597722763)) (node (lf 4362461229) (lf 109962840309806) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192781) (lf 138004682096720) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 90165322481696) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 112163272900684) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 8855355995265201438784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 8707601867903835865096) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 8707691955289546227748) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 8855301930079440338968) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292319) (lf 1130538755527983112) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 9002893890470824935436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 1098979471933440056) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 1108015265201700972) (lf 13221601413)) (node (lf 101166211170440) (lf 7896071249239915102252) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874296242312) (lf 1130537657895387172) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080994218401956012) (lf 891795194289324054) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11610988683) (lf 900827139535339566) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 123156980039726) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1130534364192292972) (lf 64327135043605) (lf 64327135043605)) (node (lf 974935) (lf 1062950674377408544) (lf 974935) (lf 974935))) (node (node (lf 47830836371475) (lf 131948912214083) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526455) (lf 112163608428616) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 8781532959386884407304) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 1107975676206120996) (lf 3211543) (lf 3211543))) (node (node (lf 12617678988) (lf 7379472335485979164702) (lf 12617678988) (lf 12617678988)) (node (lf 581699) (lf 1130493675953225742) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 891790796242812942) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 118760409792580) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134560903) (lf 107212584894488) (lf 9076897092324469669996) (lf 10134560903)) (node (lf 7315234853) (lf 1080958476085739564) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 138001057972280) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796782) (lf 8707691947592964833302) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961593105863866925062) (lf 107214463991860) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 117659824472116) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 666607517010395144) (lf 135804250415315) (lf 135804250415315)) (node (lf 1693418338862825528) (lf 1044943972181000224) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782161559) (lf 711652309242986520) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056381) (lf 688206) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348640) (lf 1098953083654373384) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861))) (node (node (lf 53328528793625) (lf 7084369466302363254814) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681115943859833552900) (lf 137998642053140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 882783597659455502) (lf 6912794663) (lf 6912794663)) (node (lf 3490133) (lf 9076861041537218084932) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 9003074066341757288518) (lf 1335429)) (node (lf 12148056197) (lf 10603839518) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 137999715434528) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241481) (lf 9002686729286012026900) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004103) (lf 89620801552414) (lf 13490004103) (lf 13490004103)) (node (lf 96218744414351) (lf 7527136368864564609070) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 118760543928347) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124990184) (lf 140751985098774) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8855401025763917086774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311374549144) (lf 882780298318970888) (lf 119311374549144) (lf 119311374549144)) (node (lf 3187075) (lf 1099008059235991584) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 810731501447970840) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 882780298318929928) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1098955282677235724) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 8560172056890246201400) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1071986461069115472) (lf 1409392645)) (node (lf 127005875364007) (lf 7379508371979579588652) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 17180131355) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 8560172037099036901396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 963864889196724268) (lf 13624270987) (lf 13624270987)) (node (lf 167130062766124) (lf 112161863598126) (lf 167130062766124) (lf 167130062766124)) (node (lf 12396716465226540220488) (lf 138004280311912) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 64329148440629) (lf 1107975676205760544) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12147925139) (lf 1080976073842098252) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 1080969471202017344) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 8707610875103090622472) (lf 1728715) (lf 1728715)) (node (lf 3440907) (lf 8707745998485074772004) (lf 3440907) (lf 3440907))) (node (node (lf 119309428007061) (lf 918817892505059352) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575905) (lf 1130494775330652172) (lf 4362575905) (lf 4362575905)) (node (lf 7047258181) (lf 118756651696140) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 9003056044246666379320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1108019663248212084) (lf 1105927)) (node (lf 127555698196616) (lf 7527172396562072010796) (lf 127555698196616) (lf 127555698196616)) (node (lf 5167996939) (lf 1130511269750145062) (lf 5167996939) (lf 5167996939)) (node (lf 7584211051) (lf 1071939182068498454) (lf 7584211051) (lf 7584211051))) (node (node (lf 13758472325) (lf 11677319203) (lf 13758472325) (lf 13758472325)) (node (lf 64324987412517) (lf 7527091336166825705524) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308434414017740820) (lf 140754334613612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 140749836845088) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 14362001475) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288703129) (lf 8265105225299742343240) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054863) (lf 891787498379329544) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 8707908128071660404772) (lf 3490073) (lf 3490073))) (node (node (lf 120958896734348) (lf 6715398556030482104350) (lf 120958896734348) (lf 120958896734348)) (node (lf 1630403) (lf 137998239399950) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1107963581577822222) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 1098986069003206724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 1008895936929988632) (lf 1153055660998295662) (lf 11208351879)) (node (lf 130303739125925) (lf 8855401020266358947884) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 1130534360702631992) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 7305793441184017317910) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 13087703092) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 7527136373262611120182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1153002877594271752) (lf 135804250415303) (lf 135804250415303)) (node (lf 206715971502136) (lf 140750776483872) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 100615985488007) (lf 7527046284777389129752) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 15033172046) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 1062968268442927112) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 118758396526630) (lf 3227943) (lf 3227943))) (node (node (lf 1297089471455674392) (lf 8855256897381701435422) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 918844288368394372) (lf 1130537656821645332) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 9002893891570336563214) (lf 15638257831) (lf 15638257831)) (node (lf 3473751) (lf 118760544010310) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 1107994367903793222) (lf 90117)) (node (lf 1368227) (lf 7896071241543333707806) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 1130504671606538262) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1062927584633421838) (lf 16577781927) (lf 16577781927))) (node (node (lf 7305658333200028598407) (lf 783715955963707422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 7896017207143898185774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 1130512371275055172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 1153029266813255702) (lf 7584211049) (lf 7584211049))) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796951) (lf 7896107283534492270646) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 7305586267904576503816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 134148203872288) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7895918115861830975622) (lf 7379481339386699038744) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 15033172052) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 9003074032256896827400) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178801) (lf 1044953871946678310) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3211625) (lf 1153056757825585222) (lf 1597575)) (node (lf 10846928735012479320070) (lf 123155906297886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 138001997414432) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742795) (lf 118757188173844) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490135177) (lf 1008895937332641822) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 8855301942174068244526) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 1130537660177088582) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986913395) (lf 9076861016248450646038) (lf 7986913395) (lf 7986913395))) (node (node (lf 945853788350218387) (lf 109964249645128) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802102669463) (lf 900825483825446976) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 1062924286098145288) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 1108019656671526944) (lf 3449251) (lf 3449251))) (node (node (lf 10330428900450345598996) (lf 7084369463003828371480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228243487) (lf 137997836746760) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 738667310071709708) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 8560181064089500958776) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 1108016358136594512) (lf 4630814725)) (node (lf 12416508041) (lf 7379517379178834346028) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 1130512369127571492) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 1062930883168305172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206988890263601156) (lf 878300895061114926) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466419) (lf 11677581358) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 138005219836022) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 1062940778772611104) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810731505810817156) (lf 117660831105102) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 8855401031261475225664) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 8707691939896383438856) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 8781541981979301953572) (lf 3244301) (lf 3244301))) (node (node (lf 972878684850667656) (lf 10201235480) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115624304824) (lf 1130533258238197772) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 1062968268711362572) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 972886384317087812) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 878288798956634136) (lf 9076861061328427384936) (lf 1543626759)) (node (lf 11611234443) (lf 109962706092076) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1130533259983028262) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 7305658333195195957270) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13758472325) (lf 900818892459933748) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593337380) (lf 8855337974269622157364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 140754334679156) (lf 52232641372183) (lf 52232641372183)) (node (lf 135805122822326) (lf 1062957271447273504) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615582834835) (lf 16107044931) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 13690847308) (lf 516147) (lf 516147)) (node (lf 778271) (lf 9002902895471056437256) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 7231952430489609371686) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572064459407374) (lf 8855220868584682405918) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 42336097181701) (lf 140754333843470) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274567) (lf 7231871352502177021966) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 1071975471724216388) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 1071975471858434118) (lf 155659)) (node (lf 10773132750418740527108) (lf 8265042151815214858270) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 138003206029334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161865) (lf 1071975468100337678) (lf 7584161865) (lf 7584161865))) (node (node (lf 9740205143286557491204) (lf 819744752982736926) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 7527091332868290822190) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 1130531062973005892) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194641) (lf 1153030366324899862) (lf 7584194641) (lf 7584194641))) (node (node (lf 9530605704) (lf 918841539252813888) (lf 9530605704) (lf 9530605704)) (node (lf 30239992635415) (lf 7896125297933001785398) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509769) (lf 8781325793804024987656) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944352) (lf 129756868476960) (lf 17248944352) (lf 17248944352))) (node (node (lf 7896026205551422750854) (lf 7895990173451506008088) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 131956428636256) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 1153052355618258952) (lf 827459) (lf 827459)) (node (lf 3195187) (lf 9076861025044543668262) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3391851) (lf 134154915053648) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 7379481350381815316524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 138004279394336) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 738671708118220820) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 900815588623450158) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 138004279394384) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 1153055655092715542) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 1080973874818842696) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 918839882334961728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 7231862342004387381256) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 747687703466000420) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 7527136356769936703512) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575599) (lf 1130533257969762312) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 8707691942095406694412) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 1044936275599687736) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 1062977069904658536) (lf 13221568645)) (node (lf 15637880997) (lf 7379562415175108132908) (lf 15637880997) (lf 15637880997)) (node (lf 972888033719779464) (lf 1130531060825522212) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080994218402152652) (lf 9076861015148939018260) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1155211) (lf 864786796906020910) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 8855401021365870575662) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 1130537662458789992) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896983) (lf 891813885987192864) (lf 7986896983) (lf 7986896983))) (node (node (lf 30238650343447) (lf 117653516222531) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 972885280778911752) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 1062939679261327396) (lf 3195157) (lf 3195157))) (node (node (lf 12684796045) (lf 131951596797976) (lf 12684796045) (lf 12684796045)) (node (lf 140750441922744) (lf 140754333827084) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 9076861010750892507148) (lf 15638241477) (lf 15638241477)) (node (lf 3342663) (lf 9002902928456405270596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 878307490654584856) (lf 9003083094431732973676) (lf 4764917767)) (node (lf 3020251173) (lf 112161729380396) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162573) (lf 140754334040102) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 7305739397988488773654) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43432789794827) (lf 98966985883700) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025331) (lf 112162266251316) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248672278) (lf 666607513789169672) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986815033) (lf 140750642249760) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171548823) (lf 7084261376612771282968) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 123158993305676) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1044909887320621064) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 882796791798988838) (lf 3178789) (lf 3178789))) (node (node (lf 122058542669974) (lf 810734799982854174) (lf 122058542669974) (lf 122058542669974)) (node (lf 97926681115943860034904130) (lf 1130504671472320532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 7305739393590442262542) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 8707908145663846449220) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 9003056051943247773766) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 112160789856286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 1130537656955863062) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257865) (lf 972859992816402452) (lf 15638257865) (lf 15638257865))) (node (node (lf 1188989885655097348) (lf 900827138461597726) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 7449468943) (lf 8855256906177794457646) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806735) (lf 1130538759554515012) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363565) (lf 1071939182068891670) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1147016) (lf 1008911880586788928) (lf 1147016) (lf 1147016)) (node (lf 93696104730989123407855654) (lf 12214452278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 738665108095631368) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 1062977062656868384) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31337759301653) (lf 7084360455804573614104) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548461) (lf 1130493675550572552) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 882782497342226444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 7305793459875714990136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1071984262045827152) (lf 1409359877)) (node (lf 12282290311) (lf 8855220876281263800364) (lf 12282290311) (lf 12282290311)) (node (lf 12101532530700077006856) (lf 138005084799008) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1941613) (lf 8707691946493453205524) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 864785697394393132) (lf 11476770955) (lf 11476770955)) (node (lf 7583686701) (lf 918829986730311726) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192777) (lf 138005084799056) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 118758261948448) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 112155823800387) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 112163071557696) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 7231871349203642138632) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 7305793448880598712356) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 105563317338136) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 140754333794312) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 891789697402585100) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 140749837041720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 140753327816812) (lf 11074183301)) (node (lf 127555698213028) (lf 8265006130714777223212) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663051) (lf 1130538757407031332) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 82468741054486) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472331) (lf 963877534318641198) (lf 13758472331) (lf 13758472331)) (node (lf 16308920467) (lf 131953073193006) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879364) (lf 1130537662727225452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974903) (lf 1071957873766367264) (lf 974903) (lf 974903))) (node (node (lf 47832446984211) (lf 1335380) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 1080973869248528456) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338127) (lf 9002893888271801679880) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 140748494864420) (lf 3277079) (lf 3277079))) (node (node (lf 14765162636) (lf 7527046288075924013086) (lf 14765162636) (lf 14765162636)) (node (lf 614467) (lf 1130494775464869902) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 78070694543374) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 1044942872669454404) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 83568521404440) (lf 1153055660864077932) (lf 11208302727)) (node (lf 7315234829) (lf 11543363628) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 138003206307896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436268718) (lf 8781478923887937257494) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9961593105864873598986) (lf 963877534721294388) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 972858892499451912) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716105818168) (lf 1062958370958917664) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615985488019) (lf 711652309645639704) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 1080981565829988430) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600452128) (lf 1107960283043332104) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326245) (lf 891803991053746214) (lf 3326245) (lf 3326245))) (node (node (lf 53330676293663) (lf 7527091324072197799966) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840344261) (lf 1130531059751780372) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 972885281181564942) (lf 16040927463) (lf 16040927463)) (node (lf 3359063) (lf 1153051260133146692) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 9076861042636729712710) (lf 1597573)) (node (lf 15369412773) (lf 1080950779504394270) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 137999849668640) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 1153003977911222292) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268778631) (lf 86867056287774) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971407) (lf 864786791201767470) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 138003206422598) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663541484) (lf 8707908120375079010326) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 891787497707929608) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 1108015258624950304) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 7896017195049270280216) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 1130511267736879112) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1107962482066194444) (lf 1876163) (lf 1876163)) (node (lf 3309881) (lf 8707746009480191049784) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 1099008059235991632) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 7527082324569524437036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 17181925408) (lf 128107668906183) (lf 128107668906183)) (node (lf 59930162339885) (lf 8707745989688981749780) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 909820592747806859) (lf 1080958479508570156) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1369155863667130412) (lf 95663149400110) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12396716473473078771784) (lf 138004548747372) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852433461) (lf 882796790993436704) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876933) (lf 13691543628) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 12885540928) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 7231952413996934955016) (lf 2056403) (lf 2056403)) (node (lf 3457291) (lf 1153029267752779812) (lf 3457291) (lf 3457291))) (node (node (lf 119309428007049) (lf 112160387203096) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543137) (lf 1130511268005314572) (lf 4362543137) (lf 4362543137)) (node (lf 7047258149) (lf 1044912086343876620) (lf 7047258149) (lf 7047258149)) (node (lf 3260741) (lf 8781713129760258621496) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 140753864687732) (lf 1006706695)) (node (lf 1400875) (lf 900814488709169196) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 1130512369261789222) (lf 5302214667) (lf 5302214667)) (node (lf 7584211047) (lf 1107967979624333334) (lf 7584211047) (lf 7584211047))) (node (node (lf 1417357) (lf 11678277678) (lf 1417357) (lf 1417357)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509764628) (lf 1130537662861443182) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928259798) (lf 891820483057057824) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84023517438318590189256710) (lf 14362894422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622745) (lf 117661166649416) (lf 12416622745) (lf 12416622745)) (node (lf 778327) (lf 972886380290555912) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 9003056033251550101540) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 7084333437505344225310) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1130531059349127182) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 7305649321597894688782) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359055) (lf 1107993268392165444) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 1080971123154092056) (lf 1153056760509939822) (lf 13355835527)) (node (lf 130303739125901) (lf 117659287601196) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1130537659237564472) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 882787995705966614) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480967) (lf 900827140072210486) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 864791189248278582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 675614713043927048) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056435) (lf 14496170016) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532423) (lf 94568200896536) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 16107044942) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 1098997065461956616) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260711) (lf 1044926379995037734) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225560) (lf 100066161770526) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412634141899923931268) (lf 1130538756333289492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 972886380693209102) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 1044943972181082182) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 140750776565830) (lf 548869)) (node (lf 1400995) (lf 8855301933377975222302) (lf 1400995) (lf 1400995)) (node (lf 43435608825863) (lf 1130511268676403222) (lf 43435608825863) (lf 43435608825863)) (node (lf 15503777959) (lf 1071934784022380558) (lf 15503777959) (lf 15503777959))) (node (node (lf 1122313) (lf 878297595452440606) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 98967723868206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 138001863278660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211025) (lf 891795194960723990) (lf 7584211025) (lf 7584211025))) (node (node (lf 783713206178758790) (lf 12214362166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 8265042165009354391606) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 675614716265152520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 135247849717792) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7896026205551489900690) (lf 7527055291976643887128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 16107044948) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 9076861008551869251592) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 1071975469710950438) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3228009) (lf 127557845188688) (lf 1204363)) (node (lf 10847144912193109418018) (lf 131951999451166) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453641) (lf 5368971291) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 1062930883167911956) (lf 7315742763) (lf 7315742763))) (node (node (lf 1646729) (lf 10603487262) (lf 1646729) (lf 1646729)) (node (lf 855780147877691534) (lf 105564793733166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434573) (lf 1130538759688732742) (lf 62127843434573) (lf 62127843434573)) (node (lf 13651122103080490516530) (lf 1153051257046138902) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1220629) (lf 109956800512067) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 8265042170506912530496) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 1071931485487104008) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 140753863868448) (lf 3482023) (lf 3482023))) (node (node (lf 10330428896601853558792) (lf 7379517368183718068248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516143) (lf 118756382826504) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 972867688861040652) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 8707755016679445807160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 140753461166160) (lf 9463472261)) (node (lf 15637880999) (lf 7527091331768779194412) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 90165322481691) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 1071938082557263892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270128132100) (lf 819750800632234030) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 963865983540953134) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 17181925592) (lf 14430134419) (lf 14430134419)) (node (lf 16443539636) (lf 1071947978161569824) (lf 16443539636) (lf 16443539636))) (node (node (lf 1237015) (lf 131954482479182) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 117660629778496) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 8781478916191355863048) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 9002902910864219226148) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850651272) (lf 8855401009271242670104) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 1130534357749841932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1108004264985149452) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 8560181070686570725444) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 783709901133471768) (lf 1153051262549065832) (lf 2617368583)) (node (lf 15772016811) (lf 918828887621337132) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 1130534359494672422) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 747680006884605974) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758734477) (lf 900818886352986164) (lf 13758734477) (lf 13758734477)) (node (lf 93091568007182266614972436) (lf 109963242962996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65426780905495) (lf 140754334695542) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1071964470836232224) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879251) (lf 16107724912) (lf 118207768879251) (lf 118207768879251)) (node (lf 516123) (lf 963882476215369804) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 9076689871766028861448) (lf 15101321431) (lf 15101321431)) (node (lf 3178785) (lf 828753596270444582) (lf 3178785) (lf 3178785))) (node (node (lf 105014031999119) (lf 95668115193886) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734143692805) (lf 1130485979774369812) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 747675608838094862) (lf 7047274535) (lf 7047274535)) (node (lf 3211601) (lf 1098997069488488516) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 1108004268877463622) (lf 286731)) (node (lf 10773348927599370608674) (lf 109961766567966) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 1130531059885998102) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 9076861011850404134926) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1188989884648439812) (lf 878301993499017246) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154468903) (lf 819750794927980590) (lf 3154468903) (lf 3154468903)) (node (lf 44535523139655) (lf 1130533261996294212) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584161873) (lf 118757322784790) (lf 7584161873) (lf 7584161873))) (node (node (lf 9530605704) (lf 107215269249088) (lf 9530605704) (lf 9530605704)) (node (lf 34638307581975) (lf 112162400469046) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 9002686722688942260232) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248944320) (lf 134154915053600) (lf 17248944320) (lf 17248944320))) (node (node (lf 1253401) (lf 8855220865286147522584) (lf 1253401) (lf 1253401)) (node (lf 1581245) (lf 1130480481410842632) (lf 1581245) (lf 1581245)) (node (lf 827427) (lf 1153055654153191432) (lf 827427) (lf 827427)) (node (lf 3391797) (lf 1153051258119880742) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 135254426697808) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 783720898799976492) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 138004547862560) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 747678907372978196) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 783720904101576748) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 8265042160611307880494) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 138004547862608) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1153056754604359702) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 13422362691) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 918839882737614912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 7305649318299359805448) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 972868789983297572) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 864774696573861912) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575583) (lf 1130534357481406472) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 972885281047347212) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 1062950674377605176) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 1071984269159415912) (lf 10000375941)) (node (lf 15637717129) (lf 7527136367765052981292) (lf 15637717129) (lf 15637717129)) (node (lf 1044945627757707400) (lf 1130533259848810532) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152620) (lf 1153051256911921172) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11610988683) (lf 878307492130979886) (lf 11610988683) (lf 11610988683)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 1130538761970434152) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 101160438923296) (lf 7986896951) (lf 7986896951))) (node (node (lf 47830836387863) (lf 117660831105108) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 8265060189303468556360) (lf 12416639157) (lf 12416639157)) (node (lf 1810637) (lf 8560172030501967134728) (lf 1810637) (lf 1810637)) (node (lf 3277077) (lf 1071946878650286116) (lf 3277077) (lf 3277077))) (node (node (lf 14832279693) (lf 6715389548831227346974) (lf 14832279693) (lf 14832279693)) (node (lf 140750441906360) (lf 1130485979371716622) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 1153003977508569102) (lf 15638241445) (lf 15638241445)) (node (lf 3375433) (lf 9076689904751377694788) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4765048839) (lf 900827138058944536) (lf 9076870070726705397868) (lf 4765048839)) (node (lf 4094009381) (lf 94563637772332) (lf 4094009381) (lf 4094009381)) (node (lf 59928551661581) (lf 1130511270958104632) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436268774) (lf 828744800177422358) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 43433863667727) (lf 107214463942708) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973625493) (lf 12080234548) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 7231790284410349322248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852597305) (lf 108857020432416) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615582834823) (lf 7379409281792660979736) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 131955086458956) (lf 1548467) (lf 1548467)) (node (lf 53332555735073) (lf 1062924286098538504) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195173) (lf 972885282792177702) (lf 3195173) (lf 3195173))) (node (node (lf 122058542669966) (lf 7896017198347805163550) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681079912863791333380) (lf 1130511268542185492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 828740402130911246) (lf 7986798663) (lf 7986798663)) (node (lf 3424597) (lf 9003056050843736145988) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1153049061244076102) (lf 1138821)) (node (lf 12148121765) (lf 86867056377886) (lf 12148121765) (lf 12148121765)) (node (lf 1035937878814244998) (lf 1130538756467507222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 8707538824106122330132) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268778631) (lf 918841536971112478) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 140754334285892) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303419363561) (lf 140747555340310) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 1080969474624847936) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 12214501430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 747672307484590088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141303352131776) (lf 1108013059601661984) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 18143619768329) (lf 7379508360984463310872) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592311) (lf 1130494775062216712) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 76971182915596) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 882806687403638840) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 1099005860212703312) (lf 2483101701)) (node (lf 15503515783) (lf 95669054717996) (lf 15503515783) (lf 15503515783)) (node (lf 119310502125765) (lf 135247849324571) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722712141) (lf 7305793440084505690132) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624254603) (lf 900814494413422636) (lf 13624254603) (lf 13624254603)) (node (lf 7583834159) (lf 918829987132964910) (lf 7583834159) (lf 7583834159)) (node (lf 101553901350691461298487368) (lf 138005219033168) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7852679253) (lf 1062939679260966944) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268876947) (lf 112163272949836) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558581) (lf 105558754050112) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 7305658325498614562824) (lf 1827019) (lf 1827019)) (node (lf 3358987) (lf 882795692287361060) (lf 3358987) (lf 3358987))) (node (node (lf 101715094446217) (lf 8265042148516679974936) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 137998104789004) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 8707754992490189996044) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 1098997068683182136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 1108016364713328750) (lf 13221666949)) (node (lf 127554490237064) (lf 8855301941074556616748) (lf 127554490237064) (lf 127554490237064)) (node (lf 5302231115) (lf 140754334023716) (lf 5302231115) (lf 5302231115)) (node (lf 1080994217999302828) (lf 118757322391574) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155205) (lf 1080959579020197934) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 1108015258624950299) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 1098979471933243424) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371463) (lf 688195) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416639129) (lf 13422411848) (lf 12416639129) (lf 12416639129)) (node (lf 794719) (lf 9076680864566774104072) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 1062968270321975332) (lf 3375385) (lf 3375385))) (node (node (lf 14765490324) (lf 7895981169550786134046) (lf 14765490324) (lf 14765490324)) (node (lf 680003) (lf 1130511268139532302) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1062927584633028622) (lf 16443547845) (lf 16443547845)) (node (lf 3440973) (lf 1062957271447371844) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355786375) (lf 963853888912908312) (lf 1153056760375722092) (lf 13355786375)) (node (lf 59926403915789) (lf 1080958476085788716) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1130531062167699512) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436235950) (lf 9076626829067826954262) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9961593105864873598982) (lf 12080930868) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 6936804533563976614036) (lf 131953475846196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 8707529810309797806088) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825528) (lf 1071965570347876384) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118208171532435) (lf 7895918115857467949080) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 14362001486) (lf 1564843) (lf 1564843)) (node (lf 1585320401457250336) (lf 140746615816200) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162407) (lf 972886382303821862) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293657) (lf 819741998834958366) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 1130533258775068692) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 8707745986390446866446) (lf 16577798375) (lf 16577798375)) (node (lf 3408215) (lf 9076870048736472842308) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1153051260267364422) (lf 1138823)) (node (lf 15369281669) (lf 10603888670) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 107756703186971) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 882786895388737556) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1122437) (lf 107212987596830) (lf 1122437) (lf 1122437)) (node (lf 105015105872015) (lf 864786791604420654) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 1130531063107223622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 1153049058022850582) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 918844286085726280) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866572952) (lf 74772159660040) (lf 123159866572952) (lf 123159866572952)) (node (lf 3219847) (lf 140753326932000) (lf 3219847) (lf 3219847))) (node (node (lf 31338296188949) (lf 8264952076524132401176) (lf 31338296188949) (lf 31338296188949)) (node (lf 4228309039) (lf 891787497707888648) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 6789140486433576091660) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 9002893914660080746552) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 1108015258624950352) (lf 4630618117)) (node (lf 12416508069) (lf 7896017206044386557996) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125705) (lf 1130494776941264932) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429734148749317144652) (lf 891794095449096212) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 167133283991596) (lf 963865983540903982) (lf 167133283991596) (lf 167133283991596)) (node (lf 12396716473473078755400) (lf 138004682965102) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443654372) (lf 891803990382395424) (lf 16443654372) (lf 16443654372))) (node (node (lf 12147957909) (lf 13690830915) (lf 12147957909) (lf 12147957909)) (node (lf 4362543159) (lf 963875879145603136) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 7305739390291907379208) (lf 2056395) (lf 2056395)) (node (lf 3490059) (lf 891802891542118436) (lf 3490059) (lf 3490059))) (node (node (lf 828746454143238280) (lf 83568521494552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568160) (lf 1130512367516958732) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1062926485121794060) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 9076861034940148318264) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 140753998905462) (lf 1543577607)) (node (lf 3154485291) (lf 7896107278036934131756) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 137999850012710) (lf 15772262603) (lf 15772262603)) (node (lf 7584211023) (lf 140747554947094) (lf 7584211023) (lf 7584211023))) (node (node (lf 1679501) (lf 11677491246) (lf 1679501) (lf 1679501)) (node (lf 64325255864357) (lf 7379562419573154644020) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1130538762373087342) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 107757508788256) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84023517546404981246148614) (lf 15033172035) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526425) (lf 123158724870216) (lf 12953526425) (lf 12953526425)) (node (lf 6376054815) (lf 8560181037701221892104) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 9076861023945032040484) (lf 3408159) (lf 3408159))) (node (node (lf 18144022421519) (lf 783713201815928862) (lf 18144022421519) (lf 18144022421519)) (node (lf 1728707) (lf 1130533258372415502) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 738668409583337486) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 140750642348100) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 123156845821996) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 1130538758749208632) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 8560172038198548529174) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222791) (lf 107214598209590) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 864791189650931766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 6124994647185017716744) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056427) (lf 127550328799264) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 6641611576436974796824) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 1080981565829988436) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 8707908112678497615880) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 1062940778772955174) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 7527136360068471586846) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 137998775877654) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 8707754993589701623822) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 1062958370958999622) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 1044953874094161990) (lf 90119)) (node (lf 1466531) (lf 105563719991326) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1130512368188047382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 140747018469390) (lf 1908841) (lf 1908841))) (node (node (lf 40133852209159) (lf 810737553727979550) (lf 40133852209159) (lf 40133852209159)) (node (lf 1062952877763674252) (lf 7084369475098456277038) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 118760409694235) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 8560181045397803286550) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722761) (lf 13087719478) (lf 9597722761) (lf 9597722761)) (node (lf 65424767508519) (lf 8855337975369133785142) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 972859992011096072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 17180524576) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7896026202252887867526) (lf 783709903281045528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 123159664394326) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 1153051256106614792) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 1108004266729979942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3309929) (lf 129756868477008) (lf 1597579)) (node (lf 10847144907794593103878) (lf 6715398563727063498796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 16844980256) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535279146) (lf 1071938082556870676) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 13490135177) (lf 10940039198) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176664260774) (lf 7527172397661583638574) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 140754334302278) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 1153052356557783062) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122323) (lf 109964249694280) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 8855337980866691924032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 1107960283042938888) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 140753998102560) (lf 3547567) (lf 3547567))) (node (node (lf 10330428900450345582600) (lf 100065759117336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516127) (lf 138003205914632) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 7231952416195958210572) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 8781541992974418231352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 140753863868496) (lf 10000343173)) (node (lf 15637733513) (lf 819749695416352812) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906121) (lf 137999715794980) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823917) (lf 8707908119275567382548) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1207006484530044938) (lf 819750794189783086) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 92487031301390908245950482) (lf 1080959575597416494) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 1130533264412213352) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1107976775717404704) (lf 2023543) (lf 2023543))) (node (node (lf 17044108140563) (lf 639043) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543129) (lf 8855446067257749012544) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 7305793433487435923464) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 118758262308900) (lf 3244303) (lf 3244303))) (node (node (lf 253979) (lf 117657945423896) (lf 253979) (lf 253979)) (node (lf 1153027620231151800) (lf 1130537656284774412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 8707908114877520871436) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 8707755023276515573828) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764852231) (lf 878297595049787416) (lf 9076870068527682142312) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 7896125292435443646508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 1130537658029604902) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 1153012774138593302) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 900827139937992756) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 918833285667848244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672326) (lf 630578719991365640) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913385) (lf 1098986069003108384) (lf 7986913385) (lf 7986913385))) (node (node (lf 87421443301511) (lf 6420178589958019465240) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 13690896460) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 1153030365385375752) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 972878685722312742) (lf 3244321) (lf 3244321))) (node (node (lf 104464276177038) (lf 7084360459103108497438) (lf 104464276177038) (lf 104464276177038)) (node (lf 55531042086981) (lf 1130493676355878932) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 972868788506902542) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 1108004268743245892) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 140751985492038) (lf 548883)) (node (lf 10773348923200854310916) (lf 918821190637289502) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 1130533258909286422) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 7305586274501646270484) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9740205143286557491204) (lf 864780749256523806) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154436111) (lf 819750795330633774) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806791) (lf 1130534361507938372) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488510992464) (lf 1044917583902015510) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1163404) (lf 105558753960000) (lf 1163404) (lf 1163404)) (node (lf 65424633159703) (lf 963870381587415094) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 9076473698983914684424) (lf 119311441666201) (lf 119311441666201)) (node (lf 17248813248) (lf 135254426697760) (lf 17248813248) (lf 17248813248))) (node (node (lf 18143619768341) (lf 95667712540696) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685058221) (lf 1130481580922486792) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 1153003977374351372) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 9076897053841562697766) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3244397) (lf 17181638736) (lf 1089541)) (node (lf 11745419399) (lf 7895990184446622285868) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 130849265942555) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 828743700665794580) (lf 16040943819) (lf 16040943819))) (node (node (lf 80396297311661228071944203) (lf 810742501865848876) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 8855337970971087274030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 130849266335771) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880243) (lf 882795691481792544) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836929063844724740) (lf 13423370312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 738665111048454152) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 828752496758816804) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 8265006119719660945432) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 1130537656016338952) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 8707745985290935238668) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 1071957873766563896) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1071986468182671468) (lf 11074117765)) (node (lf 15637880969) (lf 864785692092792876) (lf 15637880969) (lf 15637880969)) (node (lf 1044953874296258696) (lf 1130534359360454692) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8855504637150434525356) (lf 882787994900365334) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 900815593925050414) (lf 13758472331) (lf 13758472331)) (node (lf 12282388627) (lf 8855446057362144362542) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 140754334580840) (lf 51132995510293) (lf 51132995510293)) (node (lf 974951) (lf 118759604289568) (lf 974951) (lf 974951))) (node (node (lf 47832447000599) (lf 123151745450051) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 8855355999663247949896) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 1098968476817162276) (lf 3162391) (lf 3162391))) (node (node (lf 14832607373) (lf 7084324430306089467934) (lf 14832607373) (lf 14832607373)) (node (lf 565315) (lf 137998239006734) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 882783596853854222) (lf 16443613413) (lf 16443613413)) (node (lf 3408201) (lf 1153030369411907652) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597689991) (lf 918841536568459288) (lf 1153052362329145452) (lf 9597689991)) (node (lf 3020201997) (lf 963864884029276204) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 1130512370469748792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080995317913796782) (lf 972878684648570902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961448981879698046982) (lf 98961684193332) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 12080283700) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 7305577260705321746440) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716105818216) (lf 118760543928352) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118207768879239) (lf 7526983234382605828120) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 131948912214094) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1071931485487497224) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227941) (lf 8707745999584586399782) (lf 3227941) (lf 3227941))) (node (node (lf 35736342749209) (lf 98966650126366) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115941660810297348) (lf 1130512368053829652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 8781478919489890746382) (lf 7986798631) (lf 7986798631)) (node (lf 3473749) (lf 9003074065242245660740) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 8781713137456840015942) (lf 1204357)) (node (lf 11611185285) (lf 1080950779504345118) (lf 11611185285) (lf 11611185285)) (node (lf 8486466154191170060422) (lf 140754333909014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145189) (lf 8781325800401094754324) (lf 16175145189) (lf 16175145189))) (node (node (lf 1122439) (lf 107212987547678) (lf 1122439) (lf 1122439)) (node (lf 61026049777679) (lf 7379562416274619760686) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 138001997496390) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419347177) (lf 1108004265656238102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 8265105215404137693238) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687640) (lf 828737101985218568) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162371) (lf 1071986461069115424) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188951) (lf 810731501045317656) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362592303) (lf 1130504670667014152) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1062926485121400844) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 972885284000137272) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 140753058463824) (lf 4630585349)) (node (lf 100617059360903) (lf 7084360466799689891884) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 138005219033120) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 882786896194338836) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11476787339) (lf 918828892922937388) (lf 11476787339) (lf 11476787339)) (node (lf 7583834157) (lf 7896125293534955274286) (lf 7583834157) (lf 7583834157)) (node (lf 12396644407632502292552) (lf 17181925456) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852679221) (lf 1098968476816801824) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190675) (lf 963882483530252364) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 963875879145553984) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 747672310303211528) (lf 2056415) (lf 2056415)) (node (lf 3391755) (lf 972885282657959972) (lf 3391755) (lf 3391755))) (node (node (lf 119307280490633) (lf 109961363914776) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592313) (lf 1130493675819008012) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 9002902897670079692812) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 8707908139066776682552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 140753462034542) (lf 13221798021)) (node (lf 127555698213000) (lf 105564659515436) (lf 127555698213000) (lf 127555698213000)) (node (lf 7181279307) (lf 1130504672680280102) (lf 7181279307) (lf 7181279307)) (node (lf 1957999) (lf 1062931982679539734) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 1080971124630487086) (lf 11610988677) (lf 11610988677)) (node (lf 31339638579237) (lf 7379517383576880857140) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879316) (lf 1130538762238869612) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 65428660084791) (lf 1107986671322202144) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47832447049751) (lf 1597524) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 13422461000) (lf 12953526453) (lf 12953526453)) (node (lf 6510338079) (lf 1153029265873731592) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 1071975469576732708) (lf 3424537) (lf 3424537))) (node (node (lf 14765490316) (lf 94568603549726) (lf 14765490316) (lf 14765490316)) (node (lf 1614019) (lf 1130512367651176462) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1071934784021987342) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 1071964470836330564) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 963877532842246168) (lf 9076897093423981297774) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 11543412780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1130533261190987832) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1153022669743390742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671480971) (lf 12080144436) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 7379562420672666271798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 8781316786604770230280) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716105719864) (lf 1107994367903711264) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 118209782145171) (lf 86871619387416) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 1080987063388209230) (lf 2056383) (lf 2056383)) (node (lf 1585320401323032608) (lf 1044953869933412360) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211559) (lf 8707755006783841157158) (lf 3211559) (lf 3211559))) (node (node (lf 1297071879269629976) (lf 7896026205547059920926) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1026932878649893058) (lf 1130534358286712852) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 8781532962685419290638) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 1153055658179723332) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 9076870049835984470086) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8855401012569777553438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 138001863180320) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 891794094777696276) (lf 1925227) (lf 1925227))) (node (node (lf 10268778629) (lf 963857187447791646) (lf 10268778629) (lf 10268778629)) (node (lf 131404458746023) (lf 7896071250339426730030) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 1130533262130511942) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663525096) (lf 8781713111068560949270) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 118756382867464) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 1108016358136594464) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 8855247886883911794712) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 1130512367248523272) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 7231862344203410636812) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 891813886658396216) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 140753326932048) (lf 2483200005)) (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147913) (lf 1130504672546062372) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 8560181044298291658772) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217674763) (lf 11543273516) (lf 42334217674763) (lf 42334217674763)) (node (lf 167133284139054) (lf 1008901980485697582) (lf 167133284139054) (lf 167133284139054)) (node (lf 5839167571) (lf 138005085618292) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615604) (lf 91264834125856) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190661) (lf 13691805772) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 1080969471202066496) (lf 3825655833) (lf 3825655833)) (node (lf 1126021967398977738) (lf 828737103596027912) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3522827) (lf 972886382169604132) (lf 3522827) (lf 3522827))) (node (node (lf 972861642219094152) (lf 963853888912998424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197744825) (lf 137998105182220) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 1071933684510752780) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 1153055657374416952) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 13086916643) (lf 8781713156148537688168) (lf 2617319431)) (node (lf 3154468875) (lf 8265042159511796252716) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 138003206160422) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 738672807629848598) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758734477) (lf 819754099167117364) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 140754334629998) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928128694) (lf 118760409694240) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864792845495992472) (lf 131954818023496) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778319) (lf 8707754990291166740488) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 1153051257985663012) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550798358) (lf 783713202218582046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1130534357884059662) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 972867688995258382) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 1044953873959944260) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 7084360467899201519662) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 140754334187576) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211053) (lf 8707745990788493377558) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745353871) (lf 963870381587324982) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 7896071254737473241142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 6789077433839769534472) (lf 122609976533143) (lf 122609976533143)) (node (lf 210014640652382) (lf 129749620490272) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782145159) (lf 6715398552731947221016) (lf 118209782145159) (lf 118209782145159)) (node (lf 1126004373065187498) (lf 14362001492) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 140752589668572) (lf 1153049057083326472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 1071947978161913894) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 864777995108745246) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 1130493676490096662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 118756785913870) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 1071965570347958342) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fc20f83cf0c1a19e433d8f4d240a1ddc3bf884d0f4e20643db87cb07da10248f4863509ba3d442c985fb0d421b6a902c1ff045247b411383011ea20a2c2fd90c90b4e19ba901c5fb0dca13de2d3867689e713dc279853ea403455441051ff8522089a8fec2bf057219fc1348f4b23f719348fcc5a70d7947de2208f46a2bb0f6421c915ca1f3020487c51f5832e3ac28f9c5d522bd47c61eb909ea3df065475851ed861e47528f5c0350062368a3e3c3d10812056c8e887c6a3d317b42728408a3cf209c04791e590121cc2197c60100ea105a196c32d06e60cba8eac1ff23a9478e0ff828f044e03bc8f0c77923bf21043a351dd89f6105a8edc017002606028ecc0130305475e0ff822722fa023a8eac5e500d208a2208c3d90821474e0ff811703260c14114815d0ef6474641b875285ff01ec20a42fb85fe0db417d51cf8aca15f28e6c16b0ad2141a8e5c4f90821472656f86c587060e1451f46c19d9e06260cf8e22830b062400f81848cab1b142cc86c081a7009406990a68ca319542cb8650a38f1aec5a051c583a6046485351c38e1a16028e0c5d9043d46fe192832304a546f6314866ea37719dc34c51b986d646de2b381eca36b152c8cb51b387620ecc11d51b1875e0c9a8d7c119030546b62ca85970cdd46ae3d38828841f07f401d8275041d46a608c81428dc70464058802c8dbf1b7c2d086e2a16f42dc29f51a78a9615f28d2c3750505160e1eb854907fd16062c1852d0b011e9642e83690f661e928d1c3152343215c3c9c8490f25467e2ca866ea33b0f5c2ec83fea3371b7436d83250a0946661d5866ea32f159c2be4263840a098c016516b80c245aa8cac5f30cd9464e1838228a3230eac1e1518f804216c28c6c5f12311462e2ff8670a3130f4420351878bfa19b28c2c3d100da10228c1c2030bfe16c28c0c1ff032a0c3c044917f845245f633a8728a2f7048427984c8a2f310948b2515b8bfe456a8bbc08d0edb1db48bac84d0e551e1e4208786a2e7183411391718cea20828b7c84b0f0545968a59165011945b68aa87e2a2d70f442039169811a459e3e0916590961ca2428c85110a61fa28b1c6e7196945862178423173d2fe663d82db17f11fb642487eca2bf0f5c221915d80960ff28adc6930cd91ab62d886fb0d5a14fa8a5c3d103fe1dd43e082290daa1022175c5cf0d26192c175847f229619328acc4410c39211e19f834715ed1c8e3918846a2af0f3c1f6515590961f028a9c007018945460fe820ea18b0a9433850958be61872175d1510d26173c326864b0d261c2c2bd85790e1a0e2c2e79153090614f433990cf212a431413082eaa2a7173c23c86a90d79454634985cf0c9a192c386870b071615248a5857d04f614dc33990cf212a4314175c6bf05d60dfa8a7c3cf0b7210a41f6514d8e861dba8a5c70d071619cc8679095218a098435f82ef0501452622a854508e1428e1d890a2a28f071c1cf814b03bd45160e383a301da07828a1c81110261eba8a0c5430add0f36871875e87970f341b583caa27f01541fc471d80221c7438d513d8c5e118289ac07f226944ee2b991398e0a44de845880a8eaf21243ab513587b214043008418a267172c1fb51318b76083a897c4f9082d44b6168837ea2571bac7c3512985920ca2893c055028544967d490250dd640b2891c0250305448608c81868f3320dc3cc511f87ae080402b802ca23b10dc887511b84c20a0288cc84d0e9520d64258834a22f2f7c29f51158bb2015c1fd47bd90121ef2889c84d0ed9444635386e0a21f17dc883510d82360dfa885c1190ee7014c17981428e431c843b9510987b2104a883c3d90829440e2fe8605054d43e61ec91028eb743e43ad509b8cae0aaa3efd09b0fbd4416314866ca207181420a5101840608ea87fc11f030143f608c8180a1f7152c83f50f990a6202a87bc5a70d7d43d613082aaa1e71804878c3d9083143be1ec8605083143b61018605047543ae1c683c88e8721043a147db90a61f6a874c7bb0e9b20dc3a6482f908220ba873c6a70d79439642687b68fe7214c3f947258e4a1f7a3c0c84f0f011fee40987faa1c71c8c3fb50e18a9a437e1c681d6a1bb1ef44048770a103153484050db8f6e213441150d9871a0f0a86bc6290c991aa637d86a90a7d435613082a6a1a717d430e50d18b2a1b72867c5a10b4e19b2866c5950b2e19b2865c55f212d43262fd86dc90771c9441d50c78abe197437f50c587160f0a842c35921090abe1988379055d430e102820706fd43061a1855f07361974841d083077942fe1308286a107420c38250bd88be14fa85dc215071e0a0285cc38514c542de09081ea8f1b213c3c650b587b60f7429f50b3897e13aa858c07f082942be1648261071e0dfa856c125034542ae1c890a9827a0752853c1d703a60e440a150a5858a0c52851c16903d542862e4861ca13f17541fe47b18ed619d642587748ce719cc2cf86748e4f1c9c3d8509d8cbe1b4c38048178cba157c36986fe8e331c6440b8592a13720f442c50998ac61c1284bc65d0e0942561d5870ca127046401650918f52423e429875aa11b216c3b0c8130ec1422e4298850a1130f0c1b68328a10f0d5c842c3890785420e42888530f514206072907f8726075a6dfcdbd0cfe36fa83ec4ab0aa615ca2bbc45d090115d62bb851f0ae9) (ReplayFast.packedGroup 6 0x49961398f4aa4c7074c2a5851ca49b0f5c1fe47659e7a49343b252618d223d2a926c2471e564934797806d031a47d472f8eb1033a38ac7a3811924c21e6e312809306021e6c7a852618be201b41e8877f0f4e1f2c92dc40924a3137428c47659e7a1d94928925b1cbd497e3748f4ea4b7091c795924d24b6368a92ec38d03a1496e79780a124b6377475883bb135249741b9836b03ca0ea44d290fd06720bd44ca525d9e5e3ac41dd90d91351496e2f8806d03fe0f4414780ab044e478c3bb877f03b621343d3871b0f96102426e91af030638ac08a8039002149668d883af06f20a9292bd155081149460a28f2f048e3cac1828f47088e3cbc05089a51d6249441dd89a88ecb1d9479e524f8dd23d423b2c2470eca493c72f5255844e0afc8b7d16f0ee9493e926924ea4a743247a6524fa49e06c47a3524f9e5e3ac41dd8f2b1352041c6ee828f13060eac1e1836f05491d9679585f100da3cbc1e883050c4a1dfc3ba87a710961f2c3b2840909ba3d1c75884471e5e0eec927525187520c9c1b683c2a49f0284083851b1bba15ac0ee81faa49b111c7a3524b90961d3a2c6c58d0b0a49261828228a3fb0f5c02891fca48f13f41918184812707fc04952438c4218fa91dc11702b947762fb83d908764772911c3d1061e47a43129209a4121f228fec47f07f5459623e84770a7d44be2e5923a8f3713f40c3462387b217d421d912e8b173d242c586228daf459c048458b8dae161479e806122ca3cf47a380610b164894046879b24863caa3cdc58b0b66488c0309225011a091479782030e6220243c4858b0b6617047a7879b04760a2c916923323fa49168828f4c8f370184912808d0e6220243cd82451e5e488418085c11e9e195491982d50691490e2c685850e6220243be822705160a447a691bd8d2246f2911cf35245a45622c5cf4b0b7a3cd41eb858b0bee488a2c5c58b1e7945962fc85f51e563d447a3922522c9162e7a585bd1e6a16cc2c585851e8e01841eb922508821f7404683fd22661ccc02887a70f96102426e85130a92074a920c84d1032164a91fce2b247b066c75846239e921b5c311519383fe017c049c5ef232502460488001012548ee21b861ca4730f3c01b83eea46f06ac890521b8d2217cc338485f8d224412311cf4910be188a3eec3d70fb9217e79e885f1e5e0914795921b0be207fc0309237044e0a2c1e8808d22d61cac3998729109a1e9c42588190f96452c7a885f52432169c35085930cc63d343488670a46f018491ac77510961ca4046921ba44a3d1a42fc06107a23d1c912808d0e561ccc3988729109a1e9c404884b10321f2c3be885f1e5607fc2f8918d0c4a089c8a583011ea217d490c86a10b26198c7a68691242d217e0308f47244a023439888090f121e6c39987a70f961cac42687b707a2171c10185f910be0c0419e823b05160ae415f82690cf2456479a83ed08c6193c2d386291e9a17a420486d524363d4242fc5f9244a0f442e3922d22b23cd41f6846310be3d443748f4f245f47e4325485f8bf248b491283d1245e217c0c68199033e397c71584fd2241217e1e885c722b23cd442f83eea45f48942e385f922b23cd41f783251cbe066442fd0e71e9e1aec42f522d8d2e3d4a311cf490c461b5e36b8f46a44710dc20a5175a2ea1eda39bc1ff0bde0c3c11446d78bee0f6421d84148d6f077475846239e963d2479e83d100c23d1c912808d0e661cc43d388090f961df431183010c4a3cac35b8f2f06420c7c7a891e91cbd1ade7a48061244a023439888090efa188c18086251e561adc2f48f4d1ea61a5411686728d6f01847a49225011a1ccc3d387cb07a21cdc72f91e903321cc4404877d0c460c043128f2b0f361cac42687b71032102426e8f511e9217e418083d1045a3d4c36b86b71e9e47de35386da8d6f1adc42fd23306911ade35d82df0d6e0fbc71585931e6a217c2e587dd80aa488a39bc061244a023439888090efa188c18086251e561ccc3d387cb07a248ac7a885ed0da2102236bc61f0c423d3434a86708c4b07fc2f882288c470184912808d0e661e9c3e583d1010a188c72f91e91ea248bc79585f12459188e39888090f121cac42687b70e52212c8fb8f2f0366188c36b82451e55188e39888090efa1ccc3d387cb0e56213438d881907a231142fa922b09fa3cac370818703fe17c48c686a1022a164c20482270022188431186250ab20a3c24e87dd0226213c05e8737015d47de1e892291ea217b48a586e91e563d3c2e492330bf2080c11d828b057e0ae433c86390c3a47dc1f68f34a4670eec758523182b200440ed80a901d604146ee522f8bf23d4c90d922f0bd23d3434a90cea45f0f44916d213081148ae192922989fa1b7a36bcf510be207fc1e8872b0e661cc442687a7101220643e5877d081208a411386d70516164c30f86211e9a17cc33b5227811a489601780371e6a0f5c2e5922388820ff28bfc1ff03320c148bf8090a4430684758521f90121df411382911e9a1a547a9521d851e089a90dc3d10dc2432426e8f4d0bd2102290cc3d103fe17c411484090602137437052178be207fc1e890c90dbe169c26e866f08120a2c3e49209044d48567a8921389ba1b7a84fc0130046427a908c7c10332212c394808ea41f43943e1520d8026007c905c2f102854826404877ca40f)) (q (ReplayFast.packedGroup 6 0x57c047835b06aa1cac3998ad7109a1e9c3a587cb23d210247a884dd0c06444409886bb1e9d3d260dc815f082b43e479e415f80ba020c1e88427134a0c847a886d723d1020e7a4815f0bee0f64041841b1ea610546974f539e92057c2fb83d90106106c7a990b0a43f45f40444f539ea6487c18792271ea1483620d91069ea7057c7a48f471ea6397c8eec07f23b93d4e7a48f530b963cd401b921f00be07fc0af920d00f6377414782230eea212c39491ef011148367a48f47243e017c0ff815f0c463d442f7923504513d4e7a98f46a16342c472f4f53a43e07fc02f92271ea217bc114877510961ca43bb884d1032020c20d8f4902be17dc30e9221244a491c03f8e5f011206340c88e2b241a08ec7a78f350d4617041e78f52a48f487c0ff805f244e3d442f782291e92057c8ee8e5f246b47bc7a492250eea212c394921f00be0222919c3d900fe140420b521f9e92057c2fb83d90106106c90f8f2aa3a701a48e9522d8bee48ae1ec8414a443057c7a485f70106106c1ec9221082b01d420a522781063d247a3815f0bee0f6420d91caa44309447a4815f0bee0f64041841b243f020420a521982ae03d20afc15f243e025c6974f538b263d4c34a86972431487e0af80831e7a108479a8f490836172c1fec02300260ff23eec84d1059057e79e815f0fba3d1a3a2c84b0e891f767a4824f0fb9487613985bd08da490a3eec0831e9234bc0308421244a3cd411d8e2b0fba17742fc85f31e563d340ff8291044e1dd442587291d62066c04447dd9a5e3d24041841b08423cd42e582451e5617c40ff861d047638ac91280611d62066c3ee51e3a2de0af2897c1b3248d20e601281048fbb022490f873082bf057c7a3479b83fe49520afc15f1e791e5e33386b78efe1e9c41c423b8b961f720afcf490f2e17247a7815f047648746978f2f0106106c35b924e8f2f08ec90e8d2f02be06c47958f2f0be201b40ff83d10106106c7a487971bba0a3c113877f0eea1de43d3884b10821f2c3c18747225e18742f985f51e9a125c20580f509ba076c0c28183023e0ca475883a9075e0eec4c091af033a38aa3cbc23b243a34bc0af81b11e563cbc041841b1e92311c3cb8119008e1e6c3ba884b0f06488430e85a30b4a00b405c80f7235e13cc7a9857b0a391e6e036879a8f2f08ec90e8d2f02be3cac797806d0106106c7a48e2b0d6e3d4418380930eea212c3c1879724423ac430e83bb033a16841a486e905aa1afc7a746b7836213f428c415f847648746978f2b1e5e17c403683d101063d2472f830524e61ddc3ba87790ef621344258841106e1edc3cb87470ea6489c2d985cb0b92171c79a8f4f1e9648ac6ee828f0d6e478c07a800b0806057a915c1071d62368c0cb83bb007a11b41a486bb07e1489e11d8f2b00da3cbc72f92730ef620dc3a9877510961e0c3bf87a70f96487469785f107a2020c20d8f49244e3d4419684e523a6102c71581b7008e48ac6ee828f092e44bc84a8f4ca4570c14041841b1e92488430e8eb10b4616942f981971e9a0574148811524e225fa913c23b1e5601b47978e5f24e61dd442587830106106c7a485f50c3a489c6ee828f225f19e489752278106106c7a485f50c3a08ec795806d1e5e397c939877510961e0c90e8d2f244319e40838eb11b460eec15f82c1052209cc9308f4ca43b0214128512fa4660afa11dcf491e8e08ec03082471a5d08ee7a48f2f047648ac7a8912f0b92497a897cf491e5e020c1238d2f08423cd4897819f0fba38aa897c3d71e92020c20d85f9048e34bc912861d07fa44cc02884631b460224395884d0e823d4c34b8f4b04e603223cec8530f3a0da23c4c15d0112162e3a988370e5d08ee7a482471cbe3d242fc82031e5e020c20d8d2f084248940cc8f3507ae172c8ac867901121cc4394880910961e243a783fd0fba01446d1858b060208ec145922d24ca0af22c5ce5f1c56045c7978d2f0332020c20d815d09ba06f428c40839e92162c041807b1bba01d469780811e5601640118f47087617dc913873110121df48fa85ef23963d42045c5f7225d020e2c58f490116093c0414983a2be3cd2041cf490b1634bc4c18f2b1e7a17c404180771bba016491a91f4a4333d343108f4aa3eb07fc90e40839a5e397c8f78f471a5e489402c808f0e661cc43d388090f961df402c8e5f1e7a0f448f48f510bea260c79585f10812020c8fa81ff0c4a089c90c81570516169c1488f4d0ce2186c07d896ca3eb022c8fa81b31e8d47d679e89831e5634bc04580591e8e0634912808f1cbe0f4439987a70f9647a47a885f1081213741aa86de93070914045409b86421b7a045c08b1e8e026c039806f00e2397c797844723ea3cac7978e5f060a37744d2828f24b2260a045cf3d1a5e3d1c7978059011601f403b8f2b1bba489491085f124f5022e9128f2f00b2397c93a808b1e5549d60cc927481173cbc72f8199244a016403c8ddd1d620774045872d10821d9c93b52818b8e18a4348864ea4ff0b7c2688132a4fb17a424b9188a4f70a3c8eb5279875a079a93bc3bb03ed49d6047917d24e70c1431247658d4e1b722c5c58b1a5e3d243b2843f87b217dc21f8414a4e303e401649959c563cbc7a782fb05be2652937ce2b24db063c75847659e92162c697824f0ec949ae2b49269875a07b2933c6df1ea1) (ReplayFast.packedGroup 6 0xf5c8f9915f227e3d3c28c851d0b3a16542cb85d108c608ac2a486ed0dce13742b28f4b1cbe3cbc7a8866389e214fc23b8da304863cac04185e307a209cc3a587770efe1dd442687a7109620b43e587830c7e102c15e8663051619dc7a6474b81064754180874e899b00e40748f3d099a3cac1148f2f0e8e397c9118f510e96212c41087b78106178c31a860d1e9a19e42fd92050d961e263d3877e8e97020c1148f2f0e8e397c9118f510bc60f443ba87c1081213748d580828e8f026c0db8047010601c408c920b1e9e1b9c7a8832309fa48da114c0e90106178c1e886ed0dd63d3c7a886a7249e3d2c1148e5f24921dfc3d387cb1052102430684dd0cf61c6c7a6422981d2026c0db80830bc601c408c84fd04521c6c4258f4d10424992266c09b099a13de1218f2e899b03a40418f3d0bc61bb43758f4f1ea213cc3e48809104e493c0af8f4a845307fc1e887750f8208a4204830109ba061a115c04700e2046401680dd0a9a117c24340e98136020c2d985b9130500e67588f2b099a3cf40418f4701d2106c20f8f350c16020c04d91f31e9e1b9c7a881bb1c5647ac72f811700720c048ea877b106e1d4c928815c807338ac08b80830bc608ac3a787770efe1dd43bc884d0f4e212c420874b0f961e0c3a384f71c56045c04d81bb0106178c15f83b506be0b543c48f4d0f6e37740838da3007204ba3dbc3d1092e48642054789a19216648af474f83fe089c27bc28b05223d342fd84f7219108ae8ea877b106e1d4c909815c81d313347a38eb11e5638ac79e822b01d2397a38dc5fb0db503a604185e307a2488c7a880e91e9e16dc31a8f4d0bf61b2c3d3877f23aa481418086790dbe183426e925710411b2e04185e310521e22074d2231ea2045c04185e3013647cc3538f350b720104074830124a618d60ff863481d3020c2dc92231ea2178c0749206845738ac0a28f47010608ac8f746a1a3d63d4231ac2910d0645ca203d1710c1908ae04d8f4703fe020c2f183d123e63cd42dc8041045610243e187c9109a202440c87b7104e18343448f4b0c6a173c35086bc845707fc26e822b0c4a0c0436a92668457026c7a391f31e6a010404185b90bc631143bb877f07de21343d386cb10321edc414863481d307fc04185e307a2026c4118821109a212c38d874f0eea1f0400881590456101c074828b246201bc6ee4eb18136090c266496d8486026a266c4cd1e8d1f1e2aa913a899b3cbc0418f3d0136133420f8f3523e6491a266cf2f1c56020c79e85e3013631143e38e5f036225b479a85b91d623cac0ff86eb1ea20fbc114830124510fbe02083d10eee1dfc42687a70f6e1f2c1f683ef0812101c26784cd0ab211543fbc52b0fee13aa758c7c71cbe3cbc04189959a5e020c30384fd237e180c92a496d813647cc22189948f8f3cbc7158f3d01364a1c79580731c56045c0a28f2f01063cf42f1809b24f64a1c7958eb124c637740ee87c709ca3d44301928b014a25b2945c2032366079a931c09b014a498a944d2010c19498e04d810724c54a1e04185e30136488c92486ed1ea21dfc7a787a723e620a479a85b90082481e9039285a49e3d2a3c4c7890c194a0e9258820a4f7028404d52758612139458140d38a9a034a8e5c601239549c640687eb909e1faa932c67b0c1943be03f90ee8d531aa429f81210991498604090eea4bf07fc14b82268c6b020c1e785b907da164c30684630c3e19e431a8f4b0b9e192a92dc3cf07dd49660ff8228a49307fc2f29248a35746ac8ea525581061bb437086a71e9d493e2e790e6a3ff07fc8ff52478dda3d3a922c52b0fef1fdc4248800a47f0bc432a523d8dce3d3a91ac5e523e9489e03d90f0a44b16e42ef92218d06183204dc09b1e8d4856019808ca3df3d3c8f586e71ea147ae1919228a3570c0436f44f38106178c1e8840909ba13ca697c6eb1ea11e2604186790d121a0c9228f4a89e7020c37686eb1e9e3d4435384198c061b6a04dc0830c0e095404d8e5f00fa13cc1ec860509f61062279c0830c0e096404d8e5f04aa01f41018d2f188e3cf41e885e3084e01848d5844d07ae1e248f784dd08121f044258729247a38ac08c8055005a02348f581cd016a13ca8f7c789063e06cc03e91ee8f13018404184270bc60f4418f81b300fa1e2420484dd030e061408c81db1c5600cc047872d10821d9c75885170ad607e28d5c0610106109c2f183d1063e06cc03e82032356485426e84090f82212c394923d1c560464046802f006e3cd41eb83f9005a14742a480d2a42b06cc8f7c187023248fa8d5c0610106109c2f183d103661e2492d409b9a5e47bc04d5111806e1cc6413813190121cc4046409b9a5e0174041860704aa04c420d809b07b2020430284351e6a0f3c2dc8037011e1cac399884d0f4e1edc41483ed08c644447a884f90831444604184351e6a16e420d85e10c1a1b9c33c86890d063d3c7a58f4d2163173c7a4c6290c95026e098841b1a5e0174041860704b2095479e83d10bc61e248f484091ea2137404d44158e6646ac30641319a5e020c303825904aa04c41808f4908293d4e8d587329e93017404183d10bc6109c3c491e9242a10223c4c083084e1b5a0afc6890c1904c602e8f491c5600cc08b81311e7a0f640408605082e13743c441319e9238ac08b803300ba020c1e885e3084e))) (q (q (ReplayFast.packedGroup 6 0xdd41435219845241b290bd22d2035482e03a843ea40f04f41c892058a9a0752115c04304560842867c5e5219d122e20d84351fe240f43408f66890b1214298848aa35f17c40368291091e214a8bdc5e3084646243e291550fce20848bd5115854217fc880428982320a248d750eda1da3d1a0c9c1170326056213dc353078502ce13d862d01651da62b8878b101903d625c87e50fc643948aa911481e709942d8400781ea001c07946678526199a3a4c7690e9147f62cf864aa3f718c4059c0b304cd47a603191e8a3ef0eb41e451ef87763ac28f4c1dd01e94786233914ea3af20b48b684b6a3830dbc0eb431b8636061a8dfc5fd21e13cd60328f34a19f42bc34690ce82a3054438e4f47807a3d1a8d9c5c124b546ae92c9209081145ee25c860d08c645ea8cec36b0661466e2e583faa31b172c8af4ddd851e37728c0c38d03a945ee2d983faa2f30b2c0914751a2321d428b9c52d03a945c634a861ca2b317d48fb514b8a6a15f28a4c7e70f711d8e3b1852aa28b159c0f4513f80ea442289ec5cb249944ee22f80baa267310c29f42af875e0aba898c379066144ae2349156a22b455c2c29188a1db436c7b350cfa2e23d9a858c5e3231142be0329234a12b17941134f678b7218327a8c5e30d1a46247a7d16d09753d36032828f044e478407a4f4ba41218927a3c469229d214e429882c9e8717441fd4f3d8d1a1a2c7ac4de1875643626edcde11bb6124c7a14f37819600b279acd2f0be20a3c4294f2fa19a4252795d0cf0e353ac6147879a9cbf1c241e54e2b8a96074a6f0c491091e37826eec0f123c2089a429c7cb0f12089a427cf3f083a3cda426c3010309212e31087969093181420b48418bf6485a41fc5ef22f11aa685a86a8907b180c8cd483780ba4602415c05f23ad18d62f2863482bf16d40af481f80ae4672175c62905d520768958f66903719fc90e481380be47d22c6c0690b192046036922290130f448f4480780da49ca402c1fd226106260d081889007128c8a447b38b9645620f0c1c703c108360fe820c842707f4109420b83fa082a108c1fd04210fae1e783ea87e30f3c1f841e3838e078a0efc1c703bd088e0ff822288130f44204422783fe089a112c1ff0449102e1e8840a8e7b1ecc39e47638f661d8a3cfc8130f3d1cee409873a8fe3204c40847d990261fc23d3c8130fb11d6640987588e671e9c399471f90121c7a3e4c8090f911c5e41e87168faf20f43eb46a590921a92313c84f0c4d1e2e427878a8e73213c39c47d3909e1f4a3d0c8530f411cd642987348f1f214c3c74769906e1da23f3c8410fcd1d9e4208766858f21341634741909a1d02008c84b00211a9641f86a48c4f20ac3134593903e164a400c81d0b251ffe40d85928a57201c29547fd900214aa3d1c8030a551e863fe852a8f3f2014295478b8ffe14aa1b4c7a306d11cfe3d083688e731e7c1b442c78f160b1a057c739015d1cd639a80ae8e7b1cfc057473b8e7a02ba38bc73b015d004638b80108e3f1c7c0084da38b9e47ea697c5f100da12448c44c478bfa1042622c06724f91896036862485ff0f6417f4995840646ca4c1c2012381083e2df820e92db0f748bd482d80da4632414c3db227920662b091448f870f5c89f47c187ae44ca358c6fb0d61099e102826688c30f6c230421f8402087a1fcc3d707f10ffe1eb83fe882f0f6420b44c987ba13221fdc3d707f50fde1eb83f68f6f18049194609810243b2209c3d72229020e1bc8375065100e62098f3d007201b4795809b0106090c304477f854219ca3a9c22d030918263048f2e8e8f058401644138136020c03883d91e8e10f420946a18cf219b2209c4fb08250a2607b802c850b0a141b7828881071d1c04d8f47010601cc72f806b0d423cf23a3c09b1e8e020c03980390d43181421e910689e710e488340839cbe3cac04184f289ef01d487844cd8a560da4266880481073d1c04d80690072020c0748f5109ee1b9c7a7926d247e38aa27bc09b00d200e40748f51061e06ec04191d50ef620dc3a984f702ba045408b8e2b008e482c91e44f7813610f403a83d909ba104a279cf471cbe3cac797808300d200e404d80e91a5d0fb621e832f80ea08a62fe910681d310f41ec84f9065d00e604d80831e7a13dc01c841f1e8e3cd48f98f4f0dda1b9c3508f2e80733d1c27b80391e5e1d1c71580e901063cf42f183d1013608a47a886e71e9e47cc79a804109e63cac31a914b1e9a212c3da882107da057c30684631e9619e485846cb8b42198e2ca86bc845300e479791eb09ed00e627b81450072020c79e85e30136311437686eb067e3d1c7a780e923e63cd43048f2b045218941f78e2a8c13020c4ca8f4689ef00e472f926f0136011c72f8039031a3cf40418c4709ee106c20f86090c163d1c79a83d723e63d3c8af83f90a3a146437686e70b2a165c2e884630aca152426e8f2f1ea2198c7a544f79cbe13cc79584f701d23d1a27bcf3d0106488c7a880390bc60f4431a8f4d0bf61b2c3d3877f0c4a053c20487c91012209c3db44f3813613dc0418f3d0bc63d1c279920101d2020c37686eb02be3d3c9428f5089e73cf4279896d1e5d1dd62e891fc8e9f0ebc857474b8f0e0afa266c8130f45030e13480c284570b540a140399e8e00e479e809b0106311c0db80e9099a106c20f860b1e6a) (ReplayFast.packedGroup 6 0x361400383b720c5104e27a84ef0a7d0b5e003906307da361416b83b7885e40f216bc00720c6104c7ae85bb20da177c16b83b723ca209c91042d785ae406c1f68d8500ba017c7518f8b20a213ec87743b7876e161e1f6808d1b09104e1db83ed1b0a104c706805b011a104c706906d000e418c2ef872923ca20d441386830c1a161c94e866690270fb49338d8488270b5c80d807b1026392c836800720c6177c1f68d85207a3c6c340819b012247944138f671fe2463402f8412a31b41b400390630d02177c1f68d851c963c6c0cd809123ca209c7b38ff10e5219d413b84129027013c10083b705ae406c1ec906d000e418c2ef83ed1b0a463470680b100f600b408c8ea300ba02348f28827207a1a047b3860d1fe216dc4099070a31b013c1db83ed1b0a016c836800720c6177c3418293011a1cb48f28787104e0af47b3860d04d23fc42db898305e641c2209cf8b0c0a414421a9106876f41b4003906305ae406c1f68d85006e3fc401a8f5d207a1a040198e4b005e177c40990710b6e104c3068493104e38348f280b100f6024478d911f032a0eda209c00720c600bc1f68d85006a3d7401b8ff10066392c40990710b6e0b5c80d906d0bbe1a0430688250fce12e42318413223b10d482848138bb21e06179874587fe196e06f821e85af41b400390630bbe0fb46c2806105ae46248b587c5005e00d401b87e71eba3fc42ec903d0d0212e423183fe8607177c340848f250d001e003901b188e41b4003901b06063e2c8d7903c860741b4003901b0bd20fb46c282411eba00d4181458980aa47c2181d16b05af123c81e400d88e61f5c3d1400787da3614003805d24ad001e83683ed1b0a0034725803324c60224394867504ee3e2c3959113000e0c0c7f882d70b8a49bc1228fbc860701ec88e40ad8b8649f2006c007207a01ec1f68d85015a003401b911d1fe102b61f68d85085602b2006d06d000e40f403d83d907da3614046872b0e521cb487286750f0e09dc7c582030606372c058804d001a00b41dbc1191d450c0e88784371fe244ac16bc2411eb900360a2906d04ee3e2c101800700f617dc1ec80b1009a0034880802d059e09141958995020909de2f591fe801b41b4003903d0d0a335c14582bf076a3c6c1dd8fbd001a0a74945400d83960134058807b07b2430c016811b026a04e41bf829906620d7a003d06d07da361470680071f7a09dc33a800d048a3e2a163c7e70e5909de0038fbd04ee0fb46c2805b0e5202341638088815b02b47f842c7988e406c1f68d8520a247748c6427787da361401a824b1eb9001e1f68d85000e03c601b80331fe2392c056c23b20a1001e1f68d8520da016c94d872922aa02b4003901a815b311c622400d8bd6204a005c2dd2529001e8368cd505260fb46c2929f00b64a6c39587290e5a1e1c9508745000e03c4006800b015a09dc90c86750cb647d48ef8f8a84ef444c15e82bf070a0eec1db85630e06215442d87810e721d8413b82d703be08441818589058d4a8694e906ca53f0fb46c2906d0526016c01880ab25361ca43a280f1253b124c81e529b87da361404680890332067c8288ea31c96477411d901b08423fc294cc07f221d4a5e2e29156a52b170c108512b8b8a44aa949c5e9252300c4247916aa51f0b24195528d8bee0bfa945cf8b0bd6089a918c41b24614a260d08f1aa4f745f4113526783363c6a931c3ed1b0a064492bd1e91d45486621d9050a3d3477482851df8102443a8c6c9791d45311e1f68d85084a40f24bcc1951e350fb64bc9051188e406c03a843d020e40f4706921920a225e4623901b07da3ef421e824f20c6090c7c581071c1a42bc3bc91df051e3c6c8f49266988f0fb47de8c47049e418a623c97907da3ef412181071f1640f470684231e6925e605283ed1f7a090c7c589791d4601a412790630bca09247ae8dcb007609bc402876b0cea47d4706806f044e0a4483691131046498c114901b207a291634684230c1925e66e583ed1f7a4144124824f04863d748318f8b0b7609bc2f2927d0ede444c3c38823207a1a3430682bd0836108c148901b20da13ec62343eda07a495c126824701423d747c583ed1c1a041c6e582851e3609bc1dd918d1fe212144bc8469149a0cfc1a28a3b148a485e1d49086a31b495c8c6905087db40f48289257088e0fb490b8065051e3d3478d83bb03ba1e6c751927b23ba172c80d8ff1083a3cd24f8c1dd13e14a1e9449188a1b7455c86d860ca4af418c81e92871eba495c11f8f8aa4af4144376907123e63fc41f684290d1a43b46e590cf24ad4a1e1f690510dda41c48f98ff108521a347b388232226498c021928584220b5432a43eda0a24a1483185df0bc641b41f6901aa50b414422382471f1617c42f5901b065e41b293ec03b04de454293dd051088e1a148369273a2e241d2937c04105b60842936c069060a4962933cea324cb13ec89f5263a0a216e42db8ff123e641c292bc1071c191ff63f687fca4ab0b241d7832aa4a71654883525181be1212927c1650245492688988230c1913ce30284f2a42f124490b5219892648627a8c4911ea125e67f882091b960a14242826f08d225e2923c06d0be247fa91ec2db1f7948d67de82db1c9548ce032828f0bca1e6a8b8c5f322e148c62e2915121ba496a914c68d2079488e1c583c3243b)) (q (ReplayFast.packedGroup 6 0x102418682c50ab212fc266431d88360ae60618586839b499c1f68d850186106c7f8803702b23d742e288351b9602c40a8901b000e073494e84dd1f1617c48b48408839b05647ae8ff120a202f42e2815120360fb46c280370836030c008808d0e561ca4889867522a2084413581cd063a061c18082b90c4a01347c58e4b048a48f215cc3ed1b0a00dc2e2841b01860234395911304220c7439687671e3608ac40982b8863b06b40d992348573145c0c1856b03b607e20e6c011207a0fb46c280370b8a106c872915708ca444c10881fd079e030c303926701ce335408a81190e3a392c39a82db2366210c37a41599fe2054480d83ed1b0a00dc008841b0186499c120824b0b0e3e2c7de87290e5a17c433a91550ece49b4113925908123a8c145830109ba062c0ed8f1b034249da0a8d2190021030e00883ed1b0a01740308ea323d2406a008c00707da3614008805900ba017c0308ea31f16406c2ff86308023004480d90630186392c81e80070bfa499c03d920d07da3614019858723ca209c395911322324394948868d20a210d47f885b922ae496c7a38f6708c6372c2f281cd1f15030e18e8f5d20c6030c7de86ed20e20bcc32a40c381860c747ae805320c6004480d80070bfa499c03d920d07da361411e82ed1f16179415c8821104a209c33a878723ca425492c828b06020d7c1da81510b0e00dc0ac42b9a0c60c747ae823d1f161794008901b2452418c00385fd24ce01ec90692911ece44747f841599fe2260c13482c082a34a2400340c38022406c00385fd24ce01ec87892910a1e4142008c3ed1b0a00440178037006600c47f88e4b1b960c747ae85d901860bb43a240c3863a3d742ec90631f7a1bb43c0907080230fb46c29063084e178c1e8831d1eba499c00385870e561ca4396867522aa492c3c38409250e030c0a28011212a3e2c03c82a1047a07dc7de83010dda41c42eb8151037a3c6c02982f30776087c13482b882a3499c0a881db0326056472581150ee50546432810512ce02a40a841f780f24452008c28b063a3d741f68d8520c6109c2c3872922aa178c33a8409250e1cb43b392671e3600447c58079047a3ef41dd81f703b607ee08280b10225004683185e307da361421385870e52455420480c309c219d494391890ab24794413872d0ece1cac3a083d124ce039c003865719aa07fc312839d0616055c0a9801104be1cbc22d873d0e761f842958369093a15b41dc81fa81873c6c93390630bc60fb46c284270b0e1ca48aa840909ba3a8c33a80c31f16189418090950516062c0ed80770e561d0488c872d0ece4794413928706923ef43978799030e06cc828479987da361433a9095051a3a8c2f1842722aa102426e86250602499c03b8fbd246e392c1ce81ff23120f440738cd5022a004422d873b0f2a0c54162812e831701dc41c818a8e5f0fb46c29063084e178c18e8f5d03ee0ad41588f6701923fc4231881e86930fb419982568187499c03b831d1eba0fb46c29063084e161c39486750bc6455420492870e5e1e6439687670e561d040039115054208f47de80c3004a05cc08240c3863a3d741f68d8520c6109c37690710bae0c0493380770802080478d83bb06920b540618dcb009e02c4082911f005a05a4226886c81870eec0fb81db020a005405480c3043d4a1e26e831d1eba0fb46c2929f25423a8c951823d250d4a8e1f68f8b04ae1894180923710254a861f68d850332053c7de8625047a3e2a94fd26700f201dc7c58ea3029e189294dc03522ee41d218ec3ed1b0a0c7480d806120c648a4245431d8412499c00383ed0bfa01ec878929b1b9602c412c8255222a0a8494e831d020a15a40f5529da22a0a840be8104a537418c00385fd24ce01ec90683ed1b0a00d4104907504b209543b8911523ca0c7c046805d1d454a56346860c988f499c003841b2522311c80d529180f608a2945c04f022546ce26891b2a357137418091aaa51319e43395287a5123ef2409c8131c951e8e24e87250f45499e1f68110a4c713ec87841318efa106c098422b8b8a08aa92bc56903d948862209050a3ff01441fc51f1886a493283ac5bb24f9073600385ff01023fc42dc83ed1b0a00dc83a8f5d047a3ef43769051039a41c266bc3a92109073600383ed1b0a335c87884fb1d46066441484130caa073416a8e4b022e04ba83ac3ed1b0a3fc401b821105aa1aec32a9070905302d4414506d8d2a41d2318d0f109f64142245c5e3084e00d42dd8414876f18c413342d7806e023a003d06d000e418c16b8dcb076e122c7ae85bb0bbe1a0c924927ca31b016c046448ba0da001c83186830915383608c82ed0285122e8288e0d23ca209c1db82d71b9641b400390630bbe0fb46c28f670c1a3fc42d9903d00ae4a44245901a9c1b383475183b705ae372c836800720c6177c1f68d85231a016402f80611f16406c81e868121da3fc482891df89f610d4424518d876e0fb46c282d71b9643be018808c9c1b0edc1f68d8505ae372c018805d12f238347ae83ed1b0a01741db82d71b9641b400390630bbe1cac8f290e5104e40f494890ef1e8e406c2d98ff100ae4144245c48b249925e64bc808ea1df00c42ef8681082b10540464e0d800e418c2dd83ed1b0a01741db82d71b9600c441ac08d0e56444c93e44f58bb2015c92643b787da) (q (ReplayFast.packedGroup 6 0x158c1d386d925510b66008881305b2298a420c38920e11bc61c6827a85b30e3416c83bf86ba4642174c3a721310b661598ab0823704f40e8409b87564212008ca0d10264a8c4db81f1169a0ae400892a114c500461c68813141a4a8c4db8563074e19e41718651255e046c1d583c30666026c38292b710ae216c3c987230ec20b64303835116121b4c0a583190022078c03288410dbe44bc27c8e8885b30ccc95a409b8d0a197419986790ca2158c1d3868320620d441258357049e2c2404d906d0de20b64570411ba54621944098a0d254626dc0f88b4d071a152c15c81d505c6414c33c8651009a4adc8fd811b25723edc7d6411b8cf20efc8cc866f0dfa0dfc174811b0285466633c86510bf64acc0034fb78cf20f0c3468fb70be645c42cb9198a5730cfc1e183a916114ade9518813141a26dc0f883a70ac61c1442b8723071a2d342a581d505c619e43289039256e3eec0d081971b023a7c03890fd07520f0a95bc3330d1a4ad637b92b386a24ac63698b08a55f0b8c40992a30cf20e348298651255e413c3429026a55f19e4866917120961a3481350538cf21a9443286730ca241ba5a6c67914be0b8c5a686390e16194428e9052a0db158c1d386d3029641b23d2c6d3058a1e9438152ad8da24aae379872d0e054aa60ab8707254f42340f152a3941a4a8c5af854b0e1249ba952c6d31d594a8e5ae81f1136d48861d49220a137039c84d52a18c7203745a8529f8752436294ec22d054d4a1e1ac83ca85c70374870426b86ce09ac171527d88aa11ca93bc51924e715942bf526f8afe16042b285188c87191c32185b0a4cf0e6c78dc55b1e35492e368924187361c0a91ec0db246b0284089427b875209ea409c813141948a61dc84eaa4430d441e1452b8aaa14aa90cc6d30de5214625f86d109ae2144381520d874e3c6a06bc5490af9033606b80cca3d3422c84bc561074e425a8d2c5f90c39468632f8704819b0334016512b8a6a121a232c46509a5447622f8487090644662e8924ca22b07cc5ae50a984660c9a409c81303e60c745ae50938ac614aa838c54b215114e629c8486a0db0c548d08702a0c7037c089505188aa11ba6c2c38f1b0903462a580d0a07b15740ab901b8daa42ca068d0fb03aa01340688135005933f61c98cfc9027204c5944ff184420c4a7dec39f0aba055c36a81e3062a3e2e3c9875e9ebb152c0ea46f18da61c0c39686f0863b0e4c18e4f1b8da21c0a751c13d05f1398e10a82f69b971c8c37b481390260e2c6e580db03a206d40894dcb8ac60e9c1c583c30752372c5848ae50da60ce4381885716ae1c8c725c6bb0de5372e1c58d85827a33f606d81d099ab1b443698b02988f1aec5ab497988aa1272436d14b090d219632f865d155120e603781049027204c4db48358da61cbc295481383de07c441a881316b90c762a5831c906b1e9c2a58b249027036c15c47df975e065460947b3851e0c423d3c39306391e662b390a2899b0ecc2664781874e1c0c3bfd08d03c11d9e2af84550e811d1633287048e831c143ef849c8e7f46941e1473b82de00b239ac3b90e0d1cbe379872d8e46215a38bc7a710b51bd63cf885a8d4b0eac1e444ed880613b2318c55f08061b6425f84e68c3f152c8c045878d762e122b6c6d90e0514ae1d086d30e05133607f91b687df0d741e543ed814204221dcc7fb10b50da6300922a86a70ea4875434988c214fa18ec0db03ad0c360a286c706550c2e11682a48573152c86f426d8a96075a115c07f221106ae1d48353078d05660a9815900da01ac67e415982a634d40348d0282a7017402f80611cc503c62e2927c8187016c04440af833e49bc3b68090800f001c9338011015e4a4480d80c30be23e2c12281aa81870d24623831d01e2001c93380af2522406c061801101ce0fb46c28cd502b23a8c41a81ab048a3e2c4bc81fd07a21cac39491130cea45548a8862523121024136826b061a0c2c0a9873f0e3a116c38b41aba4ce0fb418e82090022001c128906d0efd05660039267015e4a4480d82b90e5219d40ac872b22260da4725811900ee0d24623831d041203c4061801107da361441a8dcb0162013408283b91fe208ac0d5816903ee09421dcc04d22790ae662380f105710d261a480af000e00442f985b30c390da6003801120da001c93380af2522406c00883691f7a09147c585f1188e030c2f983ed1b0a33541dc819120a218743d985b30b2e3fc433883ef02b10ee60039267015e4a4480d8011188e03c406185f307da361404787290cea056433885970c390da6623831d01e2001c05780c3002217cc1f68d85033e023c3959113001641c48508349802241b4003431d9eba001c05780110b9a49ca078c01107da03c46c241cd80ee424a057c011244202ba0acc0c324ce001c14582a11f1605462f88226815f0fb46c28ff1006e0f3c008861b0836030c00385f324ce039c66a81512036056403c80771f163a8c0ff85f1063a1cac39490e5222619d48aa88070c4a089c41684091f7a054c185828b051a1384125871d0ce23d7422d861f207a1714920912b24b6084435c86a5015d05667f8815120360fb46c280370022186c20d80c324ce001c66a81591eba17140e68ea3063a1cac39490e5222619d48aa915724b645441088547070e09ac81e84650efe3e2c2f88625105a) (ReplayFast.packedGroup 6 0x40c3ce53978bf24402275c52909d54e5630086dca727180c36e5391875a421226bc5230fd6135a307c60f0d311d062af8740a13b0e7484e538f8b4616a4336536d8d8e05149b6536b874e158c9b582e8962f1b4458b538d883e35629bcc3a726f14e2e0f5807703d94e261c7814101c207429c3c6bd05ed4e1630885b0a707199478f53818a2e41729bfc5f50db94df61d28f1a96ef19945bb537b8f260c5a9bcc261054a4354073865725fe423417450a982f242a29bbc14b06294dce07293728e03158c8a345278a4e1c0a081c1030e014dd636386570e0d4dce10a8284a6e31924142536f84320bd23a2c55f0e894d460d981ea90bb4d4442e536da6764dae84681de861b4cec18681dea6b7081c9ad53698472435284dc2e921364bfa99bc46d1f2944ae296912a8e8f15048554367a66e4d4214ac1670e8d040e1b38295062504060818100a6cf1af417c536582720504016536382f607aa079c37906de03ca080c10100594d8610d80a704b14d7e09b802ca6bb07ac85b81868eb31d643d7535b859600b29acc05108a103ce86180f306fd3e2e7c58316859b0b341bf46e18b3216543705357a5ea451a9aac05107fd13de22884f708914d4e1768284a6a31c9c1de534f8c361a629a6c3b106fd4d2e10d8258a6930e440ea534784c20a0a334c6690cd616c232dc04d0cb54be62f292f8a68b150c26b426b870e09aa181c423060529162f18a44a1db10a487650cf8852433a8bfc05f22fd034e00a80d2a3430e948d053438aa242ca98cc5c3263143de07e90f6a5b300cc96c47818ac61e02751c3911d45398e1c78e628637047c18d51f580ca47d239ec1c90e794cee2b1933a8adb0e842b6529780864a5a985c5fb261505460368150a36701048d951f180aa47c28efc07f23bd472e1ec91ca901301ac404531f875a46da23ac5d308e917562ea931e90930204424498380ae260a9a0c3ad25654cfe2a284b10ae54cf614982e8a6770e9c3815339845a46c22b6c55b0ad94cde2b1908f2116077c1848702a66b15542b840d187260342999c2310cd64352998c80b0ae14cbe2ae814d03bd4cb62b387090afd4cae2b89329a26e1c0a185c3af06154c9e290851f07361b449148702a64b07b4008532386f20db410a8282a64315340eb447b89be1e2a23ac04f04fe087a1b1c47508f614fa18cc5cf25b90c5e18c8363062d26564ca81ea8ff3156425f87f909d1425602f9094a63f01541ff522d888a48b298ec071023206a40c3531b89f21b7a917c5cf245d4c661708210a62f004c8834407880e089a98ac077020943762e290dc90a701b442950dd80864372989c0430b8a4542988c0850221463e011918ea1bb455c86e9150a5d3123c97448538be2214a8dec28b2379368e34b8da2815f1714057530f82560842986c5b922ad4c2e31486930cdd4c26026810a906f17bc41b5307a2fa088a982c5c5008645de8bb9150a607066404853018a22143420852ff8ac6078297ec01302094bee8a49156a5f316d430652f780f2041297ad09107793d462118f50a127158c849908d228d4bce83a92f1a59e0af2977cf5302bd4a4e2129292a5db0a448f1827681e3010c2e292ed01e137760328ddca5db43748ab5249a0ea16ec92452eb88724a4290dc6292435217e2f9885e89731a1424784b8a43f0a0432851e980be487c13b507da0fa47a440552e98bd245aa8a6d14d01894b9e3d88276855b014c15652e5863e0962971c5a70ca5122e030848aa5c301b431a51058bfa441296fc06108114b76314918286430c8436e52db8b3e194a96cc05d0322022296bc0610d1216d421385e308294b568ab92d3a2ea0232968c8310f7a455a967d1130f094b362ab92a6a47701740c8923aa5970a442f5805f057a45bc11351178522445a964c0a50c361132963d17d01194b161cc83bca587029412a4645a4922012320c6410c8a16c2960c20504060a92179c37103ad05ee0ba817b00590ab617982aca57f0f5c1ed8480a57b155429591370ae105f61d8856902fa07aa95dc5a10b2a1b0a95cc451089617dc87852b7876205a40f352b58ad205ac0f447f989361c943fc52b38ad205ac0f552af876205e40f352a9845a46c412b83790d2a0a9a953c1e125471d6c2b852a19fa635ac2108ffa90c707cc431520d883a10ac69e4e4b845a0aa2008ca0d1c9600440f789b6a33316542cf86530d3144be05e826c8023004459451158c56118287bc097022142661d392a69c9700445068e4b222a2ca2838c0a1022141b62e790f70c990ab62eb821e85530ab41ba82a882370e4408d50538aba4832725c0111c962ca27dec4bf0f413ede116832c95af0d0c19e8ad68107020c1534e4b941a158c1cc8e4b16ae3edc368872c9f6f2d345ad4e898b9a087a5a6c54b0e751cb6381872d1699392e5708ae4969b0d0c7254ae38da242ca570c54b2155210606e83fa902703740e9473b8aca14342be42d9858a3ef2008c813141a004416c8a6315c221041c6835d07860dcc572813d1d46074417a82010432086c35e85ad0142032c0e281bd0a26059439d484186ba397c4208ae295c3071c5a683ef0e120e9c2b18387071a0efc13d8ab115c22c1a5a6cb4d071a0efc13d83a70aae0e1c0e38b090f4a09745584b4d838e0e9c2b1838d070e0efc13d8aad160a2b8612e87a490cb))))) (q (q (q (ReplayFast.packedGroup 6 0x4a247b354858bc6179462d530b8dfa057ca4285fb0cde19e47b38c8d26163252a42c6eb192632942dc9483948a32d2a40c6fd0df608041eb85d90b6217eca3b547f98ae51f63758c68a8ef51dc6398c7d23e651ee3738c7aa8ef1bb4a3b94798dd6330aa3bd1f30dd63382a3ad47518de328491286ed1906328c8f98c9aa8eb51d463c86ed19b651dc64791f3197951de2dc8a45196151d62f18683244a18342db947518b246bc6425475a8ea46bc65491f3196551d663391f318bd214e1488852a8e732746458421175151c62dc85b719214bee23385bd25f612f23d8c5f123ea1ec4989546f80da101aa36c27122a151ae032828f080d36961388da4a59f4b3c1604995863e2652a34c5f30bfe0952a33c06b09ca102a333c4930ccd101e2f28406a613011c98453358a864cd2a32c65f0f8d518e0f58010a7770cf49dd54618ace0eb40f5545f806e16f492d51e7806e178c8f38f66a2df1a14976515386021892817d15301111ade817900e8ccf0a4c2f582270d6e199a15dc06d052209dc8b782baa05f3fa420e902ea8bb0374242545b80da4bb2a2cc03501194b4602f808ca30b17c48c2481b88da00f4968881aa8af0b74138820ca8ab17a438c545385ba3f629fdd3fb2481514632e89c0a89f155c2b9913726754ca62aa9328a89b00e482382dd1f65512e06f8284a6c70eb49b1544982960e7c95141d98a9607629e5c2c52795511e1de91430ae951162fb8410a88715d48a193c0a87f0e94995508986a242227a8c0671ea14fbe0f7943ea6330e7c9f7429b86aa0a6a3a2c3a50e89131e01f931885a70b4c263535b806a00e2428c55b10a11e961d087a481eb107407a428980ee0a2241fc06d107d4aa61d792a88e5b0e6c39642fd87224d949ad82fca8830e8454351398aaa44e42b8543d89f650f27f2c1f111213e166a584291aed35ee8158fe5085635ea6f3cf851bce0a44705486183ea2182434c1f310d10b2e09b82caa87f0e64997543d80fe105aa1dc6050b61501623f94048a3713ec28d54398b2a105a9fdd3fb10b54ca69948572a86f0dcc1b582f6a86b04f40e24d9588da3652a12c201284950ce40f844ca8630e6c3e3542f885a3f42a16c3dd0b5a168c36e8502a8574d940ea542987ba16b42d194278dba1422a12c2050505508e2a285431569508627a848485971314165415b8b16056a6dec27104de36f28fcc5cf23f2194aa0fc5c90b9a0bdaa0bd41707f150762a18b40a8371b5474b47d98fb21ebaa0cc5450a8624d2995c5552655505e1c8814100a20742971c59925c550562a68480a827347477e8eed091600e2a05c2012815504621e8110a81f0364016524f8b3a16ac32942cb8596493a96dc59525b54cde99b8faca81b0294088535f809a4d7aa05c20304a150267fc9025084e35a2a03c5d107ed50162e89354a547155c95181dea80715442b854018a8a284a9ffc54516654ff603a8110a7f71fc42b94f8585260a3c7c253f98402081c9c353f78c2a0ffa990c0dd26414e1e2d7859d270d21a60f888688eb7155c1cc81e18ae61d6c0f053f5a5ea07829f9c33d13994d9e2a2854316cd4a9e2ab8399254d0bd617a9366a7e3154427353ef8aba055c0f146c38b5a166c361470183de1c0239cc2c50e714fb62eb86bea7bb4f7457953eb8ba6087a9e7d3cf15e50386070813b03a14fa610380290042060c19853e786b6086404f825081c7153409d80e28537058c14d53bf82ae468a9b1c56926c54e861d093a08a4f0ebc9df40e381c6074a081d08b0a4e040a356c6010d592dde2ca8b768e7309741c38738a6ef0b1419b937684b70e1c12d479d874e1e7478d53e5802a00940a1536d875e08b41d3856326724db419453e3a1ae18a48cf51f7871a47da9f0cb6b14fa18e45c553858c2e4e129efc6d50de50c5619b8314a7bb1aec5c14701874e1c029edc2d106514f6611693d7875e4352841c39b2105131e26386b0a7ab1bec169837ea7a716942d5866ca137423c845909aa7a30e0c9e053a18ab64e829e7c33516394f36100820304a52dde2cb8676959f2ddc5678abf8cba2afa5bbc65f16ed4f2e0a791a2a7830e6c9e053c98f523fc68458f1a84b71b4c1d08339058a071c2b1933b0f021e9442b80e704b61e4c7f882a4a78f17dc2d842af845a0aba041c3af045a0d449e3876110b64cec17486c70cae020a9e3c351074e158c97f81df01ce05149e1d3c306154f16153835527870de499c53c186860ef214dc2cf267102de14d80b6a11308b41d69088a3470e8436c91a30ad94efe847908b061a0de484d53bd8b9a0a129ddc3950779426e1d3909aa773172435f53b78a6a120a58bc6d3162d4ed61cd90caa767186c12c53b18b7608429d7c563074e077a97fc3a725fd4eb620d9296a12343f40ea4701877a424438053ab87124642206c40d089d4ea632b80e705514e9e2e7864ca74b081410182a68eff0ba41d385630efd4e8e2e9864ca7431b6438351b1853246c21dbc65705d105e60bc817300590b3637d82cc816f02dc1db539f8d4e434435e539d8772139a9cdc4c50a7d4dbe1c8814126dd4e663af875703454d362ad86d90ada12fc0a79228861b158c1d3908f21160c3217ac2f50bae0be217dc39102820bec02781d0a1530ec4854509d85924d323cec85b0ec24cba3c7c8552139040e1ce908b0f1e) (ReplayFast.packedGroup 6 0xf64284837b06ee0c9c47d89290db231f4634830518290da65d38c9b08423222112c6fb26fd06c611f82490362106c11289090a0e0da43314c73991210a465446638cc60dec1bb83270a6e14ec28286de8cc7106c07484f50cc51a863508c6e8cc70dec1bb832718e6107c63686fb0dda1b743318c9098e70dec1bb83270df631bc37686dd0cc6328a283c2250362092428385011986461c63986eb18dd31ce20f8c72a30f329420f8c92998747cc6618c7d0dda3382661c6eb28f51a863768ca28a0f24240d8841b0a6e14ec3508507227d302e1488a908d4308940d8824906e214cc350842918e6302c0ea4c7399261bac6364c0b8bb247c25e6cc7f0dd63392484c1b1083624245e6822b89f608aa5e6c2490362106c48487b70a020892484c2250362106c27a881d903a108c2148c82903b325c20f8c848d4332d43758c708a0351e46394225849208fc1268c7518c2089464e806d0be21a842808301060e333440e85fb199209dc3be87c90dbe1374205848f1955207637d89090dc9140663a86fb103a14048648ccd0dd2332c544c5d70d791406630837d06ee0a9c66482910a0120766308c9d0be201b41bb837b06522a242fd8cc918ea0dc41bb83c318560eec40e4a898df61b6c484c4fd19712076148879b0cf21c3466746a1849a08fc630824918ea0ddc1bd8327181a0c1463a837106ee0f0c61583bb16010896126823f18c206c420d8249044a1a84148828f19924a445ed46a198c231d4606830506f60ddc193841b06fa1a8494882a70a011a866308c75181a0c141bd8377064e0df4152850198ea0dc41bb8500844b0894126823f18c2092463a81b108361edc666830706f60ddc194837d06e2522c1538501878630ac1dd8a86844b093411f8c610522522c66441b1849208fc126837706f606c433a822518ea31842808c0d103a327435080e9087a33341948a8928792076112824d036219d41248c75047e31842808c0d22aa01b40a88625230a09dc145830128fa13749018cc88d4309341128cb88a031bf4034926d060a09dc2ee8223230e3322112c1b122aa19d4124823f0dfa0ddc1bd8501064e1a842f28225103a302a112d0af0bca24246018bcd198630541838625044a301c148843d25223042661c0e9180e01b40a8918504ee0a2c26e9203182124262f286fd103b01a493691ed044e09dc63c8c7d051651da350c23f06f60ddc1248501064e06c48aa86fb18021a84a428c5b00d62024204918918d2137437285fb28fd1a86280823f18be14dc1bb843d28c6306a280c23f04921a8441190e50a0217742f28cc3290914060d886750df620744849259060251f4a4386010a021b92a43d1550cea09dc92c8301044e0a2c36f86fd09ba1024a43547d860206c433a827722aa0924a3e8c7d18f2522c63794898db24612a3ec1b10cea09dc8aa83710a66024c66e948b194a461426e931d03a9242640e823f036245544848c5b0812462426e9491291251f2a48cc5b28ff31942478c5ca8fb08fc124947e921308fc1248c57121251f2661c23f07b2012437e86fb040251d42d88c590bae086c63391b317d206a48d4490981d2317a40ec81d226a207411f8249036219d437e890900da52546618291290f51dc6504cc380da330c1b88377044a0c041e19487077652440ce8c9b17de13f498e549586fa1bec1bb828b054e08942fd83010dca524e27e8c9a921308fc12480490402524c62d806717a6330c1b883770786521c1dd80a50022242407b8178a927316c0338bd319860dc41bb83c3290e0eeca4980a1014a26a2a48ca97014e260240ec23f04922074661949128f9524e038818d033a2fa498e90fd014a242407b817aa92301b4a47c6eb1949521e611806d1835330e637806d18ad207611f8249290e4994661881ca9170ddc124926507b2093437e86fb06e214dc29982010bfa19b42d885d30d3e0f0c944c57d0e1d330e9328cc3251231f2661d265060e330aa43c23f036219d4a458225290d522e11f86fd0516522c634829119ba52362fe8676a91709249329288a90f499462f52898dd631ca932c43d24c906c64108249047e09341bb837b0d4231d46309289193a01b4a4386c710220c1c0498329197230343be81b10f92461426e931d17e631d41b88377078630ac1dd819d1345521e126823f049220843508c61251232742f8806d199a521c113877d0f92461426e948b291317eca44548b98c233248d78caaa9131bec36d5487849a333411f8c610dfa0a2c1488cc928ef17ec33b54758dfa1bec10083d70bb216c2944c24d251233340748cb8a513093411f824907b231d437e86fb06ee0dec10086c706522a242d885d70dd2332a8c3c28b0ced2a26630830706fa0ddc2fe82a719920a44544843d19711a8637e853d0a6e14cc10086a107b2461c2ec86ad28ed461e37e928918ae31b42f292251ece31e433c9186a5130f6437e853d0df614dc299820125121ab42d885fd28ea52063758c92a8eb48943758cdca61733449128c8ca513174c2eb8f2b0bca1bb46334f2b82be1c6e3768cd28d431bf4a3a9481290a4a24145930b0e363164a3e8f670bf61a8238dc71b19063d9c3468c968e371bec0a8877d0f92461426e8f2b0dd61c6c6494f2b8b723d9c52286eb0cf23cac65a530b98de31b42dc8a4518e14a26a42930b18da)) (q (ReplayFast.packedGroup 6 0x32ea35ac5b9085a48e222bc2ef0cea20843be91e50a0e179417a820111a21ad41eb85d90dc6017c2da85b708ae328c669842f21de10d43ba8bc68dc71b8c21792948dc71bf429e85370a66325c65986ad22c51ad617a88d105de19d4410877d23ca141ca3886b5085e10b464246b58bca1834371868d19090bbe02f850705de106c2178427215e09dc313ccb1192e4a445ec44578b6e32ca177c2f50df6269428382ef08ae209c8f286e300be0bd428382ef104e4794410915504ee42bc2f29259060242541458c8f17aa189c8f68c0500ee1ad4641918509ba48dc046803317d91ad637e948c8c4f323c37e94771925115ea38805f04ee179492c8301212a0a2c464860d0cf2189c37386b5006e0f3c84a828d00be09dc2f2925903fe4b4439591e521ca4c3422b92388d6b1bec64990c9191d189e3398cda88af1ad440084570c4e1e3a468c6fb13490bbe02f85070bca0bd413b8ad719621a3446882ef05da336c5fb85b700662b763068f5325a1234602f8277215e2f7c2ec83d70bca496418086fd0a7a14dc299820111a233743568ca117c243bc0488bc508ea334497c882122aa46140a78c1100ee2b725f0c72922aa484c8c248d180be09dc37d86e711a12b7602f84750162334488f92f90232209c5fb91e524292b5e28390af28ea425414585e500be496417a86fb0bf62b5c56e90ef17c22fec46486e7042a305423a93ed178d305637d93ed19a508562ec86fd05de08546698bc708fe194a5fdc50705ea179402f9259215e51d42fd8ad7212a0a2c56e8be110424554a444be180be43bc1808be1196a2f24346808d012200cc0c68bfb05da11d400392f9104245548c284dd029e305403b912095bb179437d872923ca455441391850ce619e430686d50b6e26946704ad7a8ea17ec2fe86fb194a1b9c65189a585de4fb2468d3ed19b5232634492f890231f2c39992d08dc700dc96845078a0e0bd412581b11752318402f8cab0dc6332413b86850efa4bb48f28269011a00dc0198c8b17e60bb44c146e385ea092c0d88ba91956141c63088c90dc601ec2fe929121e251d422884f9191613ec6668037181a20dc61546e3849606c464e86e328ea2c1c4688ccc8dc7092c64e81b1175232ac10085a30bf633344088c0d11a2015c41f8077006200cc5e086e317e5234664e8ba91956322c01b883e9193318437e837d06ee0a945ed86771e6a211e2fe8c9c8a0f0bd412581b117520f14645842b19550f1620d84f486d319fc9764307831a46a217ac2f50362095a17ac8d10a0e06c41b8853706ee0dec29d82010b9a4f1c18386110bea184c1948369134a140c49483c51192211c37d837106f606b417a49a59252269458189a98da233924d2c6d319c9211e42389a5067a26a2464cad715ee0ce456e4369840217349e384f519850c1e10085cd278e2324468850703621bf437d94750b620c1c641803706d223ee2158c9686d31bec1b494930db520ae2b1909886d3316c02f8ca5258e464a183c37706f60da401b84211e960ca4415837b06ee0ca418391870c361b4c47d5187925231aa183c30711af1b44605482b86fa0ddc63485f11056186c9c782a719ba0a44429865d11ad20ae30e88fb067e20ac67282910d2a33727a5c36908421bec36d86dd09ba13f41808c5f18173d2c8c243698df631642f88c0b19261b6c36e84dd09fa0c041b4862524124b7a605cc590be2464c3be87c900c21b4420484251909232660588d10a0e06c41008ba90b9a4f1c5cf918728ea23245cd5187972a17c4036837d06ee0dec30885f50be60ca45d882a7175a024c18382910efa2a4c8c387c909ba197420548c987be4f1c5cf8b950dfa1bec2d888c917622c1c1b491ab89fa1b6a583c5f100da1bec36d91ab0db923265ca86fd06ee0dec3638307065251e447d88c90c362c1aa3ccb9f083a2e8a9e3c6fd0df60f649e354678dda32ca9bfc5d924eb1bec35e51d38dda2eba63dc43509e931e637386cb18f523464688c6d28ea302c63a861118af24a463f48d18362095c0d88b9723a631bc2108c5706fa0ddc10085cd11a2184430985f3054e31e414888532407197455748d198ae1bf41be86fb06ee16c490182a718f20a4442988d10cba186c46b5203a71e1a5463f48c986fa0ddc32b8291054e1b4c46451d38dfa1bec10083d9181631d42e693c6981706c4303825698071ba435e8cca960f19b45d642d7885a0b5a283c37b06ee0c9c0d885370a76095c11285070bba184430985f30bee1424583892919c92c1e0ac837d06ee0a9c1bd83271806474c6058cc3160e49d46004b07860e204458391870cbe30428e9c37d06ee0a9c62d8ca1060e474a605c37d06ee0a9c6058c0118ca0c2427291870cbe2c62605c093060e1df43e48c0b1822474e14891878da22a42605c30709ca519c58c91d30cba2fdc11d8cbc98070df41bb82a706f60c9c62b8c0318de31e418784e51815330e4948ca70cc732542108bb28a0f08041bd8377064e06c412b85cd044a1bf437d94750b62095c29b853b07b214241bd8377064e198c2838cc3230e2ec465284211925461e4808307061e300a661cb9518b6108462c466387b20dec1bb83270836186c331892918d614dc29d83d90a12339418389018da22402494c37106ee24261e1870c8cc7315c6018c6f102231f2283c5370a76) (q (ReplayFast.packedGroup 6 0x2f268ba92d0972f1b9c65a86e319512e3e37e919495af1bf4348864a8cdb1bf41be83770cda19cc2ff82a4951317fc33b49a58d0a2512495c067092242c247dc6bd1921125624a87a08fef11542a387f68f7f0184019819f011d1ee6a318c3a86431bec30183208f1f333c3738ce28e67199432f8b528e371c6c212842119091c6e5d1841d17351b5e5cf88fb19051a862128bf118ba32c46138033033647a231ecb9f1942327c2f6c05f06d1175e5d38425195116168b08ba3084e325a283c6850522123c56042f38a660bca183cc9d1916107465542f586e214cc0ea427f8bb2457210ec68300ca4bb210ac293146506c610a821d083643e410e82f5042a09040d88b9f193a10bc64b421d85ea09fc10e8c9684ff080410a863d0bae087411e82411956519c638421d85ea085411e8241040208742eb863d18de327413f8c8328ea180ca47427f8402085410e85d70c7a0bd41838c9f04823274346850703621bf41ef844d0b0a118c234865304fe2ef22c2c5b9006e455c3dc87bf0fce1ccc25e80910ad6063428e8c9a860f085412082f5040208742eb863d193a1a340d886fd0a7a1bec2998633060e12042268c8308ce247c5a791830d310c1e283821505ea080410e85d70c7a090464e823d18de51d42ee815f104e47949818091180e06340cf910b17dd08762838215047a09040d882010b0a087418386050c7a51d42d986a10dae1a1c3068823104e43948f285ed18da4c0c60246d79916303401b846700ba4b52350c0810c0a498c302808108a2441a183c21d0c66161428382f5042a08f41208c6f193a0c1c79545ed806e478210ec2f5042a08f410085ed043a17643504307904e479404881a1184508762f685850a0e085411e86d70ba6087410d8c77191a334c7958823104e43948f291b3260602445fa8307181d1b5e2f682f5042a08f410086a18d4218f637e86fb07b250ea2f6c2f5042a090437e86fb0402327466383d90c0a18f22c2c50705ea085411e82410dfa1bec10085dd28ea16142f68c9d198e0f6431ec5d30b6117b610a8241047a0bd428385dd28ea06c410085850bda1bf437d85df0c7a174c2d883d9089a32844958693194d18f638d8c768bdb1a3417a821504821bec64e8cc70d0a0f642e992dd19911616345858518da322c3768c908b0b16142c7803708ce455c3dc882f0c79141e17a8215047a09040d886fd0df608045d48b97173e0f6430285070b610bd617a81b1042a09045d4823d172e1bec2f686ed0d7a2eba2f6c215048206c417a8ba9047a2e5c283c5d723a510662ff86fd092219dc1508b8e85eb100410a824103620bd420c841b09ea51ca20cc21504820bd437e86fb083217742f685e9199a332436e822d0ced106610a8241047a0bd463a80610832175c2ec8ccb19161ba401b8ccd19721ab426e84fd25be48446064419842a090411e82f518ea018420086fb0a6e14ec20c8c8b006e49d466586e9199a1ab426e92df0f961ccc047883d09fa06646064419842a090411e8c750df651d43018c0319990bd610a82f528ea180c20c86ed0dd64dfc6704419842a0bd4a3a8603047a31e463e42f5884e178c0308215047a1064636911105ea3d9a20cc507042a08f420c86d7197e1e3c0cc8c130dd63384468c4fd0d591e3e213806123ce19e44948ce28daf1bec54444198a0e324420c818d033e06645f6910b1809106621385e30dae4b7c26e8215084e106460294810df6180c19286e48833137437d88090832324a283c215047a141c3768c6c8a0f085411e842700c200dc39885068d5b1bec20c45078bc63d9c37682f58cf2315a10ac2f50a0e08543568c590f1e316c4d2882321ca23424d2c5b9148a3172468c2150a0e06c45ca86ad18b210b417a878f18b6317c4688c6723662fa402981b905da050c08c8c0100c2209c8f282d7032a306a3c7cc5f11a2319c37186e718d11b8e37d86e28d5b085417a85070f1e316c29b83d70402176429986fd0a7a1ab463488d111931b9c633478f836208545ca82f50a0e31744688c670b6e109c030947500ae0c0c5228c651042209c2fd915523ca31a4404808d01223004019818d1c1a2fa222bc47502250bbe37d9394842b0bbc410867503620bd410a850711a22ebc3738bb1174e115c180832323aa2e4222bc6fb263643245cf924717590bbe0d882f5042a141c2f286fd0a7a14dc299820105de2e6c1eb85d908ae23445d785b70dce18345d886ad22c22e8a22bc68d17450bbe0d882f5042a141c2f282ef175e2e9c37d86e717622ecc22b841f173e1b8e30084f90db5115e37d8f67244a19e45d6870d06a24322177c8d105e9085617a88d10a0e0bbc33a882108ae109c10a88c90efa479402f90ef0bca1bf4a38860d0cf21b8c3738bc70f1e334a371c50705de19d44108457084e1794306867900be0bd410a863511921df48f290ef0f92461426e86e3134a1b7c2fd834d261611d45e249a58dfa001c5e4878f84fe4e8a371c6fd0cda2c1c66e421585ea141c177877d23ca19d44108457084e23443e4918509ba017c87788c90a0e1b8c28382f5069a085436f85b70dce520a371c6e3148a16dc5e3847519a51b8e6568475177d115e17786751042141c2f282f50df6115c3c789a50bb20f5c10086e30b6e32fa3c7c5e5191210b47b39225119219e465e8c9b220a) (ReplayFast.packedGroup 6 0x23e45ef8cb1092e2f6247cc47b07b232845f68c968daf1c6c36b48ab81be120a448d1630c95220644082e3063a16a42cd864f1182168c2d690eb06ee0ea485a85650dca2404003488188f616a42cd831d24fa194c34d447b8b52168c9c7847b12be22043849474910323e423d895f2242224448d8881125e0e6c285895712b6156c3688f1b10ae216c871876121664e540a2814f1156241c2b383b103d5224647c847b12be246c4408c1f03de224445548f988f6257c890850d15c2246c4ab895b11f2242e368855b0e59225692290b2912311ec4af85a90b46133433b447b912a244493e86572832242ca3b8891076611eca36489190c650c43e383a71121242e2d485a30cee49f444a89110aaa195c49880ff121524c6a0c8fe50add242e1c69191075600ac01181e724d6061c191908888f724442aa927d0cae15bc405847b211615a443193ec912b244493e938f0cf2195c2d485a30cee0a2c83880e701fe0a8444a893121de0284485801092630f647768ebf00da17c43cd48958aaa0e6c382885b0ec224c4a1892ff0a8a2252498c39b076a4f240f98767112d244693e85a90b46244433b891f01fe4c8c498927d10de07d48cf938f0b4616a4488867701fe49f41d9891f24ae15ac1ec83d7250d24c693e89110cae168c2d4938f0cee0ecc07f891f24ae15ac1ec83d703ce0514498919f250f43ac34a8517089124c61cd91390a8a4c9c49b49119262128c44b891103e2220432b82e910ae1c8c4888931095a00449c783d907ae028c885850f089a181c34a895b27821b44377928722ed24c693e893e923f247c49884ad1245247e25184a7123d244693e865712220e9ca0c91389223225c251889492174e3c1ec83d727461a547ee9005084235d223dc6571016203484587db0e0a1bfc1b2839b12162444486845508f61262a3cc52d0a1151de2d485a30ced51d63528676a8e709c464454718b72010c86d509981fe4262a36c0ff03d9519e23484671b2d259681f88c192ca230431c893e9b2b3b746ca8efe92031b4c480543b83620a0a9f6d13905d20e6c4484fe59016422c17488aa90d706c41be83710505218e7f2886310d53f960fa8fe4a793242c0f98894a78322ac0f9891aa7470f641eb93a32542107c9dfc4271a914e8e1ec83d71f82447c7fd539591024fbc4ad538d92860534438537f8a2e3c421edc41b07b54d668a183bca647028c088530b901615d297cc5530aae225a1e3c34b078d467e8cf890aa5cf166c2d686bca5ab1b4c00352c787b215a40b5817d28514afe07f929581b6043a35bc0db217d0f6e28e86b681cb0f6c1eb864901c949d6015801b072649d293ec3db07ae153406e8482a4eb036c0a181d0a4e3129493e5263875a485638583c8a4270d5c1e5521187364842409c54d102548461c193c92781398e9918e62a3db0b241a78ea2a3cf14ac48344898db626a2072c54d01ca12228ead1370add467e251890ca2170f641eb910aa243467c8ea861b2241475635b892ea33f44842d1859b07b20f5c30e80a50895461e3688942a2c7420432651218d6e0f641eb8449125d3cfe16293be909f19e430e46b7a2c60f641eb8f3f233e091c4278f6d22421adc33c8fd1233e1a5434b91871fc2458624786210f2d448679f83d722c2467a427c3d71e7e467c20d85a30b36187479f841d109e409c1eb919f07b21a5c35b484f9e7e458c1eb919f083a093c8ea824d109e106c138900f0ede1e1c77d83bb224219e416051d59f2e10747d4500f84e24c4a3cbc5e90f2d21de43b891103de228279fd16307b20f5c7e18f3f1eea091c8ea4f3f87b20f5c7e191631e7e3e8412791d49e7f47b48f3833307b23cfc110825307b20f5c7e185c50086403c33c86950d2e402c804829104e24bc4a3651ed87b20f5c7e1841b0b46166c7fc84290c3a401a8f3c3d907ae3f0c8b1824d23ab401c2148ff8909f0f641eb884f0071474e1378dc2a33f467c7e8841f2049467e211841d1fbd461e814841d1fc545fe93884d4a2ef255c35d88f8a2c70f641eb91631a96356c20e8d68a2c70f641eb9163084a10ac7e1516387b20f5c7e884211ff142661d981ec98fb152495f4c1f983e31f41ec8c23083e107484c8c2a98fb458c60f83db07ba31f42bc857b0a7d31f61ec9177213231f28b1d16322223c4260fc3d7183e3bac7a98edea1330f647768f072132108420d85a30b3618748b886971e02347477f824d048e16f401c8ebf008601b4973946ca2ef1074777479780da0a443cb8276a2c70f641eb8eeb083a3be28b0c41b2243168c2cd861c8ccf0194333511f885a4e32888cc271ea63c1a885c0a3089544163738fd2a1df0f641eb92c8a1330f5c76e4f538af615e485a4f4b87360ef24a2c46b1dc521be43784a310e124e649c89310962251249cc4a3095624e2795c4d107e13836022935899b7016c217808c995301746544cc380c200d48bb4cbf8b761832654c0350332023a64dc5bf2226083416a86be8d4b0e3435240f188d203c2644c5c305ba0eec967820c98fb3c2477d84231ddd31e62df946c98ef16ec5224c6d8be210948bf4c578c52467c3254c158086496a609c439227d300e3328cbc97f7501434c4bdf8922123c5ef4bf7979a333a5fac0df103d2f265e4915695bb17943468adc97e319f49214bed89262f5a5f0c2912129)))) (q (q (ReplayFast.packedGroup 6 0x1bec36b46c382be1bec36186d78b921af2361c22519ca31fc3748ce282bf31fc0af86a78362315416a82dd0caa338a0afcccf198a2fdc0748ca70bc606c462a85bb0d4e47cc64a8043083e08443b891130f7a208c8ab860d02be118c33c922f19b11a9e6678c7f0dda338a2d6cc4715c9168e08e90b706d607522cdc26f25e5033e00d80cf281d11ee00d80d51e6d0f7600d93091e6d0f6600d85d325b9005e00b91d887af1a9c9ed40278dd240ea011c023004e36e42338dac804f11ac2368fd08047409c6e184691fc1006e23d80270b4623041cd86c312be0f5c00d86d3004605140b892a30a8623f2011c01b08f6008c1ee83d90d8e168ca3c90aa88f723041cd86c312be0f5c2cd932a80471b1c01186d30b5a2382011c02707ae008c23d84a70b5a23b2253c745211a206223dc5ad1185008e013802311820e6c361895f07ae11ec493892311ce150c1c19139254e124ca21447b8b46006c0b8802711821b0c4af83d708f616b447688f1094e150c3ad80e7055d16b601186c312be23041eb83830dae510a013c5a3004623041cd86c312be009c1eb801b112622742a193352656202c36385ad211605c444b84a70e8a221443888890706510a438c34f24a9168e01188c10d86257c01392f907ae168c920885b0fe21b5c2ba45a38da2256a293c3330a4d008e460839b0d86257c1eb88f900464cac2d192a701ce21c48c345ad804e1b4c44645a3804e1b44450459b8d86008c4af402780361b0c963802707ae006c2d1859b0b5a1b6c38786bd1e4e3c9448091ed22ed1b0e1eb887b183e24ba1ebc01b0b4616b446991210a1a152c57086c30db60f5c3cc8567120242d48bb8ce087af234c2d185ad2242006c28686db10f60f6400883d7129a49f4368893512821284201900287af234c43d801100362b8436191210a1a0f5c48688f324fa1aec49b894309420f847ec490d921a158c460839911a621ec008801b15c212fc3688f1b0e5a215c87184e7080623b2486c8d32242006c570850d11822274450890b1111241e368872c91a7257c4698027278123e600d850f2215234e00d92c70aaa49f4a0c88c111f2250c49b84a30ade202c84592410e8a234c07f92b7120123e647c85552496230247cc55524fa506442d87f111f215bc877893891f3155493e94190dae15ba43dc87b00352306013891a91031fb43ea487b8a22448243bc6d1092b156c25f85430ade202c84587f30e061bfc2738365092921c623d893090c73c0483d8eec8daf49f448f45a987060d041de43db8ad24262011d27d2831006e00d892f07b6006c43191210af211ec7a9837706e2008c136892f0dae041c0f685a88daf0f641eb86d690c7448400d854b24ed16a647c88708047448423d83d92222308c7f28c30803702942d4801b12be218c01190ef083611ec1ec83d724fa24e48028d75208a3f747d980370bd206848b5865d10f5218e1ec83d700463bac77c8d29006e11ec790841b1101008e460801ba242142c2d489490036218c01385a30b5a159c36d802312ae1b4443b402b8a6614dc2bf401b8b3616b435e91210056006c2bd8f5306f60dc40d882f7119b050c0ea4871804e21c448648c1804e1c3a011c02b0046060c7838e5d20464e3444b487190e207bc44b45a9804e43bc38685a91182257c877847b07b20f5c22682450496044407f88cd208a49f449c48cd8226233406e8938919b009c7838d751f024d6c8f4829103ea2332460c5a910df159c431c54b0afd16a6877841b08f616a42cd83d907ae21bc431895f089a091418e927d0c9e2304837903f1f1a46bc80e48638836009c23d83d907ae218c7908eeb1df234a401b8881a5d23c1a437d0ef0e1a009e4378027120e16a42cd80db05c6192c483835d244521be4838027071616a42cd80db05c6192c90e8907004e16a42cd80db05c6436493a925d0c964d4a433c3a922c5206e2aa91a08eab0e94a32427b87564352072d07705223e3a013c0e5120e0e2c1df85a30b5a241c1c580e504f61b740119101004e0eb49a0908512021b0c8bb89070cf209a41da847b07b2408483b82bb1f1d009e4838023004e041494a444981b60a020d2d1d50a550396440895f120e11ec2d183d90b5a0f5c07280db21be4b9c93a92170a5a1b741ed81a5285a240482a8fe720b241746e285c11036001c34b902d0892247a0d2c88112be241c93a921701b6437c296925d024a0394a0c838b07b200ac011851d0a2e50a40898555028a060404283ad1bae0f0c19987550ade202c407908b0eae0694433475590de06943aa908b23cd458e1a5928ea26f1c2c8fb5089a26e4502483c2e3120d375e07f940c90cf21c43a288669263375c4988f0120f7125c6e94dd788f624c424784911bad408e23d83d91df2123c790493fa1ca4a5a483c88112be24fc48f888112be50642aa856f1016422c295890712cb0d4494f493fa1de24fc440870a927f16a42cd90ef0c9e2594440895f1292128c49f4fe5891e252263ec1b1189126960d882710071220623d85a90b360f6489088810e1215ec2bc8fe50c9a31f446090b5193e3344656848f13493f961c59121110215e42bd87090b52166c7f290810c953f9685a8bed86fa50ea440c54b11012f7e211842f1a8d255e23d83d9209241ec2479022926311ec1ec8eed1ba224462498ef491f3) (ReplayFast.packedGroup 6 0x164e65a832118b9141e214881d18e61b8c65a44fd8d6606c41be83710506024c199853706ee312c655827108ce1a2c52c8a69083a1a6437c8c9d0cae4a4442181ed21160ba44e944c78b7a06c434484c7083e10a42168039134a2e8c02188050ed61dbc33a882f09fa11b45df810717b247d41218c5c89fb269492182430c4e47d462e44c78d1216f40d883690072119c0d890db008248fc5f343698d1216f402182710c890d460d88cad189a331c34680430b8a10a41a883691ece208c889928486d317842f280070642318a1a8c01b198e06c437e86fb0bb6334c1a885dd0bca16c41018c6286a306c462685c500863d9c41190e52226305435d8210812709140494323a1f2320a11ac273176d024e03f86fd06fa0ddc04982350bee4a4434a90c4846b0c8c29b8533049e08d465e81b11892317c5d3815f19750c9e02f927b28b10c8e1be83770dc6093c153837b06ee477419886fb0a6e0c8c1938c5d183630045ca946300ba00d40ca842b0112316439585cb011647c4889869717d2318c26382711936319a193c351064e30dc66e8bb1006a06548f44351a3ba14dc1bb8c1117fa30245c89463006a10ac8f48c050336172c8f88be4864f07f41938bad186200d441b43278bde01a418792590f120a4446388c5278e1b242d986170b261964549432386f60ddc19881b1189e00e461e8c5317fe0a44342830f118a2a4c30b93c6844b09c41b4415f84e217b2049c07f02be006c11281b10dfa0df437d837106ee093c04986790d2a1a5c3088617054e0a0c2d88323064e248445a88cf0cca0bba193c71b04761a82191cba3172a2eb48b08baa8127093c112809306fa0ddc5c782a706461c6c11d86a117462e542838bac86470df41bb82a703620c946278bad18ca33746588035107d057e03f86fd02be01fc0498225049e14dc1be8cbd06ee0a9c29d850306660c8c386832509120d441ab835d064d122624486650cba2b2a244cabd0cbe2dca193c403064e0a4462f4327930e2a349e58a80864b1ccc9018aa88647006c37e86fb0c22185c2eb85b11242300c46742ef8362313c1388cd0846b1a5c2be870a844b316c37e8c97049e2e7c02f82250b8e1a5c8b8864d194209a48b742258362310c37e8c9f04e218f40afc6952329024e11283230126316c6038c230362310c1278351173e1c3401a81950d2a47a4650409380360c9426e822506460c042fa86fd0df6024c12782ef0e35024e29b837728c6302c60d407f8126329c11a815f199e01fc1278bb3084a32da192c6fb0bea1b6a11ac23509ba0c9463586ad13510c960af8ccf046a0c9466f85f309ba1bec24443258036195c110815f199e024c65386fd06fa1bec1bb82a70522214c467865d270a2aba11ac15f199e024c653807f03623154122824f18d62ecc8c280351021057e6628093194e057c11a4319852228ca11ac07f046a0c8463581b118aa16ec0498ca7160e17ec9708cde846b024c65382351766109c672831918d60c9418088d6864b024c653842725610c660498ca70036109c2f181b118aa181c37d8325197e1e3c341868919be0c6466c4325884e06c462a8061006a1cc211acce5064e08d43038324864f024c6538607083e0c9464a415f884632da049c01b0dfa1bec0af8093199e17dc177c5cb0b620064926409382be33140498ce50c0e0bbc65b842f17660c968f9878e85df14dc1bb87b9198a0bbc27d851885df01fc29b837703661ee20afc2ef1766057c0d88c55192a17140218cc5064a333c8ee8c1700ba0234982872b04e2439466c915708c601fc2fb86fd0b8e18741228ad70ca619e46358cdf04d24bb2192c2ef176632dc0af81b118aa32542e28043198a024c67285e115ba1a347b38c6b104e21248f284fb011a017460b42ef82be08d664a8cb70362315429b837701e22f2c08393251875057e64a815f199e10a465b415f992a057c5d9842b196d057e127807e81271b8c662407f80fe31fc049822519ca1ba436b8ce2812731fc66786ed179a4e7c671407f8126057c653884900fe333c5e684f9198901fe049815f194e181403f837706f63314311943d0655057e00d80930406057c63f81b118aa1bf41be86fb06e20dec11a8ccf0bf216c42e485cb0b8e507c671866319b20a0c16e8271147108d663f81b118aa057c5d98035084e16ec11a8c1719521cac88986a7042108d604983251799024e1808c7f036231540af8bb3006a0ddc1bd8c6b06520c9c3db8ca70c4a1ddc889800b19c6331435384fd042245642dd8cce80ff31fc0d88c5502be2ecc01a837706f6024c180823505de31ac193817f00fe329c31287772226002c67191590d4e4ec466742ef8466024a11ac37706f60ca403e832a812731fc0af8bb30dfa1bec29b853b0126020403e8ca7182e0bbc67285090612139458182350cc6109c8c785cb199d0bbe37d93928127024c67286c305de329a361cc6b0be2024c6728c7f036231540af8bb3006a1bec662939f19c6002c3b5867502a249b460b807709fa2f8c37282970bf6337a049cc6b00b231fc0d88c5502be2ecc01a80930eee1df488987c90016338c43d807700fe2f8c65386c31a5e32da43dcc7f036231540af8bb3006a31ac02c80930efa479460b819901111b0e84f866282bf33140af86c3048e1bec1bb837b06520c9c2fa91aa8daf)) (q (ReplayFast.packedGroup 6 0x6c429e85370a6614ec62583232266312437191f318a61b9c6284323836200e42118c4d0b6a2914410915512562f44191810704690c8e0d88c4d007214f42998107090e2edc2358a58864308741a8809300fe06c419184fd0a360c8401c8f3d189631345c98c43085e29842da8a450d32208412a91551256141c5e843218362173c2c285bb04aa0c844118821222645544028001006a2e8c5cf8303216210645d64321864232b464b86890baf178c65f43218d1a31dc65f86cf064232922e7ccab198e2ea464e85bf084a330a28dc4fd06a21bf42e887750c9a194c349851b19562ea45e08c9d2526332228dc01b0a3619e40d886fb0b0a22d452d864104aa17741188cbf1456208c332911320ea2f1228dc1b10b9d13f61a881b10dfa13f42e887750c9a19e4349851b0b9f00e45c98c43176e4a4c627451b84de2f045c6848b177913f60d884c709fa146c6268cc7193e164e346848a8a3713f411a8051036209c43458c4b188616d4030830322f60bbc2488bd104aa141e37e85ff054219da27ec1b1172609c45d5432381260c8a263c9a519590c8e87c832289734a440884235836212e411a8c4c897309c41378bc286a306c41be837105021dd45f6421d812606c410e8c4b1956322c2e2835104d212e45d4842b260a330c02f8c9d21f2318225cc37d06e206c4140826918961714021824318c245443b58675098e12e464e44c7a2aa1074697810717b512e60838bdb23ea17bc65c86e319990d46049821d191632ac1a884b9083a10ac64e8ba900ea0dc4883932125b512e6049821d191632ac1a8807f19721bf429b8377185600449a884b90cf21a1432690cd199112e61bb85371856518c99280110362312c0788bc1008613f466484c70972118c49f87e489fb1a4c84c93e28973131c23184bd097215ac28d8c9c898f4b6c083943d17524ba464e421d86a201fc0d886fd043a00e464280430b8a131c65885df0d0613f4283922528e2208c23191130ca608442e78c471965141e40e86fb172e175c65944fd8d0606c401c8c85008609a4402876f22261e1c4119225085a2e8c1218c5d05220af2263cc85036200e437e8693098e2e8c216850704d219449f193a708c60a2c65992970f6a19d484a84fc8a0f10b434981b10072010c37e90dd100a118c3b58c570c9619d414585cf212a32cc27ec6e70b25131e28381b106fa14f41b885330bb508761a8807f03620df429e83710a66087426384fd0d26141c2edc483243d141e083866c89fb10a427e85070a6e0ddc2ed8c3089fb13f42ef84290d1a06c48768bb7036214dc1bb8c190bb7041c99245d78b9e1af227ec5df085216e434686fd0a6e0ddc0789471197e118c411882122264c4c13486530b9e13f408393251866010c889821121ca30540fe83cf0d722d54330871889fb16e402191130422439460a86bb178d131e03f8351043a10a42dc868d03620df429e83710a66131c24182810ca21a4c27e803715ba141c2ef92e921da2ef487c8bb88a0f06c462780f1178913f627e8bac898f01fc0498351043a10a434686fd0646131c27e915b175913f60d88b93008616e437e85df244a51c4411846321ca444c60a9313042209a432985cf0d762eba263c07f01260d4410e8323085206c429e85370a6614ec01b84c709fa1a4c627922525d2209c89991e50c0a023463e805d287a2ffa27ec42903621bf429b8c19002242648c58325189d131e03f8093064610a434686fd0916131c27e918b0542044227ed0f916a63284249832517ae03fc0088c22898f006c346848b006e080c21485b90d26131c9128823104e439488991e5182a084466d8091011a04ac02e90f917ae301c5f780b1009a0732263d0f919410c8e0d88254843b1a340d88c410b7608741378bbb064631642638b9b085e00d456e44c798b206c462085bb098e51ac0838bd4898f207463980750dc6324c3738c910d96441a191c32304862e6a191c1b118821a342458322843b06c462085bb0d1a08745cd842f006a2b74245832318b108761be83710362131c140868d09fa323c1218c59020e08745ea44fd8d2619cc1218c59036231042dd837d06ee0a2c152929119062074a3744c78d1a1bf41be8377098e2e6c27e881d0a0e17f434992910cde090c1524507a1f2323c0d88c4118b20a4410e859b17aa041c5dd44fd86fa0ddc53086930486323c62c82a7052228aa263c1b1188210bc01a8a61100a1a4c8898c8f1046177c65f4351812606c41be837105060d446208c8d04e2298c263859519163214217881d24562e6a263cc8b0df613f426388fa89fb006c64581b11882323413885bf190a1a34299853d09020df41b882830dfa1bec52c8a61116a11ac34c85b128d22eec8c1810718b251ac5ea44c7903a31cc37186e719250d46299853d0902024c0d88351098e176c27e85070bae00e46598369172e20722ebc01b0a0e1a240d886fd0df6119c2148b4f06d2247434c8c510b6217ec3738c528a0f006c0d8837d06e20a0c37e86fb189632ac13884670d16296453488b7083a1a6442385b089fb006c299853d090206c41be837105061bf437d85dd0b6213f46258cab04e2119c45b44fd840617842f2850718ba119c48e44c781260d44299853d090206c41be8371050613f426385e10bca141c2c9846714b209c462983211879) (q (ReplayFast.packedGroup 6 0x33cc0c78d068d7b06840ca8e6e8d73152443646ad8b56167484083930c965092353c0a1281516c62ae814d0b610f66139826f1d690c5647a86bb12a50b461c690c285570b1418a4217875e0984155839306fe0b3c16880cd07b1027e04f821704a11a862fb92268cdf08b4894466d82ae0ce436a839f2149189e97a81de803b007400986268cd311c429484d48cc705349514659a3aa1d12322c3b301fe079a321c3e10a8e136a320c4d5024a4d2231ec6bb10a1189e2b3829501f607a2311c5c921cd18461c6854b04da17b40ea45fb8aa21202246c48d091e1e2c42a86fe8bdb518429d931e87b3098415290bf07b20a022edc1a70eb20ef22e7c567236e006c0f545b183de0e642c2d39903bd09f61cd932a84f309e413e837e8a7b00dc2158bc8818b09cc062453b8162013400d451b83da141e1b581d68633064418c450180f6442227ed0af22fa030a243c485130600e2240c5430ae1106625f855109d1101e2a4857e87bb18ac05a8460839b1094048401b803607321e1c01b26c50dee00d942a85fb006c17e435180364d7a195c01b26c905e600d8178852b006c14a410180360402079c01b01e50c9600d92dc81a3006c06843218036190a184c01b0cd105ee00d817a819b006c066428980360a22131c01b04c50bde00d918285e7006c2d8402d803600b215dc3d128a90856883859f08c1024e2118f4f125501fe03f8e0b0922402a03fc48f092637ea039c2f7057601fc192809300e60c2487c853706ee0854a3182f30362308c60c8c31184e2ff42dd806b06050bce192837a842b0dec46890f9042a041c1794215864214dc1bb9325186214dc1bb93250d0608541958c22842b06c465f8214865714dc1bb9325104245546228bce842b30fc3758c5280ff0c9403f809300e60d4430390f9042a24a4025832b06f71bf4544435180e643e42c24325864a0aee039860701260aea192c07f01260c2403989290cf243e41b88377064a0f0c387856b051606c4266801118463064613859b1ea22ed40838bce864b181c87c8215009624a419282a10657446434c4325a1f20c941bb8607042a47cc494867903620df415586930656108c63880391966131c644432b836231bc6218ca328e6327a192cc230846309a191c04b07f10c862f085df19b90c6601a805d011d0c2617b807301260c2437d85370a7620f42804309a1f20bde04981b100e6181c129428395d628fc31c8af480e701cc141807f01260dc41bb82f70c2e242217bc01b03621bf437d940b0b6217e4128428380e6024c0d8837106f60a0c36b82f6850701cc14183078b960b7e025924c850701fc1bb809306e20f0c38682df05050bbe19d87008507006c34b85330a7a120437d86fd270a06c41be83710506238c47488af11d6128426342df86ee0dc41e186fb05aa4ee4177870d00360b5416f81b7008e1bf437d86110c2e16c4014814285eb011c8d442ef86ee0dc41e185370a664a2216fc1b105de30fc62882df17cd0bbe5fc82dd05c22faa11ac5c70d2e1932039c09305ea01cc15d81b104a608d46458c7518560eec1bb8371078606c4625837d0a7a14cc65582ef020e2f04140848304de11a452642ef985631d429b837706f62f6c99281ed042a212465c84f909f633341958c0d061227c211acc7518560eec1bb8371078606c4625837b06a2162417b8235146d01ce0d88c4b18ea0aec9e6825300e60b6c5f9837106ee0f0c17781b719710bbe61583bb0362312c16d8bf30a6e0ddc179810717b607b41ee8119181a065c0ee896a857706c412c423584e209bc5e08775198d087602f9458842b20741834093843a024c3ba82f28127087419082bb042a090c04942158a6e0ddc0f6801b00960d4437e853d0df614dc1bb853301fe041c07b8487046a07ac1fd88b51456296c0bc859502f61994521867714ba1b9436c8cdc81270aec049821d06420c8c1a8837d06ee004410a828b054e0a9432b80e725220bbc2638271198e327c63185bb0d1a51ba177c77f13a10856049821d06420c8c20c82bb00960d4427e82ef06320854192828f1e6a28ac1388c9e864b318462d868d00ce12448bd4215a20e141c2fe8699042a0c9463242ef97b62f4c177840689fb004429e8533020e121c11a8a59185a309c2358bb4880f00445ed8bd317b22f745eb85bb0d1a09c4036840713a2129c52d4419812e0c8218cccab195a31742dd868928d50aee03f8093043a0c8418c807500e6146c191837d00e60ddc03782a500ea012c1a886fd057619dc2ca924c863301fc049821d06a20c8419183190486012c28d82bb0dfa0df41bb8419054a13f40874419809614f42998107090e0fe215dc37d06ee1a64153870d076a0aec20c8214857732ac6638c9d199209c434582ba8a37318462d842318b913f633b859510810c66191835106fa0ddc12184fd1956331c63082710d16141c948869919920a9c18c45079956331c345827118c20df41bb8bdb054a0a3c51982290d3113f612184fd18be1b8c8f988c918d113f6191824306a20df41bb8507054a0bbe11482158d3213f410a851b14662b04177827109262f7228dc53d0a6e14cc29d828f222d08562638cb1042a2f62283c37d06ee4a4434c82a70833041c20c84fd8d1a1a2465644198a7a14cc243823514d228cc1488cd1196211ac5e2432386a2) (ReplayFast.packedGroup 6 0x1c1758f2680af082c78a8e29006602b4003805725ae3bda02bc20b1e2a13cc78f85df015a001c34485b500b63ae402b8dd91c52181427e860d1e0a209c8f280aa89e702b4003820b1e2a016c75c80571bb238a411e8ed709e63bdc183929089e7109c2f192ef0f7d02b602d8eb904163c540568f1f047a3b5c3768f2705d63c8a056c20b1e2a38a4019805b1d723c1421792e91dee31ec78740ab885e02440cf823d1dad016e02b8dd904163c54714805b0156001c0568823222641d4a028d9a815b3c54279808b1d8e3c5430284fd015a181415083198c5219da055cd2701163b1c78a803f04121a2463c87712226479441180ab1dee181427e8cbf0632177c72d8f1f25ca07da27ec41b05fd02ae21385d680b7022c7638f1500b6444c41180ab09e73bdc1fdcc771e0902ae03c84f280b741d4427405784163c5402b8eb90b7602ac02d8d2708723bdc78288892402291202dc0ab0836015c75c820b1e2a016c94d83fb087f10fc6cd40ad9e3e177c3418cbe8157015c75c808b1d8e02ac00380ad07f6349a056c20b1e2a090c0568ed687f7082c78a80571d7238a401f8c790ee24794344808b1d8e4b642458e5b1dee477c78740ab80ae3ae40458ec704163c54714803f09fa0a4c78f85ff051616ec2e887751b3602ac83a826f100a1dc423191e507f6004c02591011a4e096496c831f1cb513f629e8d2700b613f400387751b36166c94d87790d06109c0098f1f04523bda29ec04b0ef214f46cd4809a1f23bda3bcc5bb0156166c13788050d12118c7a180068a7b1dd400384fd8d1209fe63c827125e1015e1058f151c52015c0198d27047e09fa02bc0571a4e08fc02b8d2704163c5413fcec7215e1df43e4827f0a79015e2ec805704163c5471480c3033e3b5c11e8ec7215e1df48f292d108364932061c4fd01863bdc183c4351e1d030e061872922aa0c1a27ec0c30e52455427e8ec721f214f677b830791123c1216dc4f51d71082e2e58e2904163ae41208ec71e1e1104126824b1a4e3b5c019830723d23c7c8b88f26841738a40458ec7007e172c7878441048e349c1228ed7060e0b6c1fb924d08c601446cd826f04161dbc3b8874323ca40ba21fd405000d0c1e0cf8f0f047638a2056cf0f23e61bb4791408b815a3bdc0458d27060e3ba49168f151e0a1a3421f8dd925d63c7c14881070b36366a21fc08b1a4e02b477b83071dd248b478a8f050d1a10e414790af0b361de46cd87870eea0af41388006860f3c141838dd90116349c21f80f1109d10fe0568ef70116349c03a841b0852443c78a44379cb6499478743078116349c0568ef700ea3c14867843f1e29022e0458ee9043a0c1c78a808b1dd2171402f8f05101214f49828f1f08c6119c1349281000d0c1e0458ee90b8a00d421688b6811700d402f80ad1dee022c78a85bb060e09dc8578f1f1bb24a4420d88b6860f00d43bb8675222622c483a8c790836366c3ba800681173c3c0568ef7086e172c2fb803523e250f47148e5b25b2064439591e922263c7c0458c790d22001a10ec42b1e0902b6056821d1a4e1094782421d815a0874774841d1e090876056841b060e22ca056c21d015a349a10ecf05006a22cc2f8806d235e3c7c10e85f30e561ca4889867518f2089c8de800691673c542dd88b3116a349c01a88b795ba3c1245ac8b3015b02b478248b39e2a108c78248b1806a1ca404648af8cea041c8578dd8815b17c479a8dd9015a3c54457884e815b3cd46ec80ad109f041c6cd40ada35e3c7c2f8806d041202f4078826f1dd2111442780ad0ed619d4113828b24360a1453086951e4d02b601d85f318f202b40038f230d224282427c5f1115e3c542f980f11dd2172c42748af8d1a4922404c21d22fa2232323c0132211141e0f481e70a5a141a17bc809241e46ca10bc3af258209841528237042e0ebc13082a521ea1bec37e886b05ee191c86648ad8686210213cc1b104f122862aa924a913b010479548978852447a449c3372795211e30c8846911b017c13b4889884624aa079c37501e50f7623c83dc910b06c4626487b86721cba436d38b26b90dee1c8837a8eb707cc3ad486584064fa2429c1f3254d211e1ad936086fb0e7c9bb40f386fa03ca420d3590ae1207619c881c907f037c9b8483d840a22f241bc35b27f10816102820108930e4c224410391620b1445c86d50dee040c421481d858a468a408d33d25fd201601d914d22a11cce35d87328f730ebc19840938922024a337c34d0cdd1ede1018205098e4f4c153478f8ace07aa1ecc3d91b2e09cc1388d908eb34bfc9d482e88dc7080c10283b30dc5131e26388ad11960adc46a44c785a222cc15a88ba85a30ac41598914840f131c168836b040e08041ab93868e671b4c07247318cca03b443244c785a222f41d683a90756131a38dc6d311bd131e47a88a71206236c1c381c70ac609743d242d18b3a16bc1688371210e1afc45e84c707921c2c33c831500e6106c2d5820304023144633826f04e22f1c669924f046a118c23f8ccb19221794a3844c785a20dc41e488bd210e167416885ab0e12193438d89610d16131a38dc59d0b5e1afc18a8cd28e031b4c48146eb917a258431c893a8dcb09c47b046e381fe0a9236bcf3104de36aa0c4c1891a82067467941898312066c71846c38d8606540cd8e128d87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16bc04586bf031a080c10080a104aa0c5410182011f223d846c6883d006a47a437290790d2241ca00cc205043a1694010854b0afe15948788581020600a42ce801907224c841ff92c90a3100a61af802906d60b5a081c205043a152c2bf85650b02080c10082530c361462072c081040a0394353823a81cb081404080af0b3a080c00c85af04020b441ad870f0d7e152c18a80e503aa06d40dc82550c3600449268d7a81cb0814168835b062a0e4c1c0836b0e1e152c2d285af06aa1b742ce86bf0666080c10080a1040e095439d86070d2a245c9d282db05d60394081871a85d723142b1883482070ac408142db8b4a16bc36e82031116221c44c873311050b5e2d285af0db62192168c2050477245c43e81ef114d00a60148019043a152c46640af840a1c341028081040608040578255014a028410e854b24dd087611d821c815f16942ce861d014a106c05742ad81ba044a057c59d0b561ab432682050b4a080c2d78201107a0b4426387b706d60ebc99086dd0dd6001c7af8f8d1b0e17bc1934081855a02041a680ae855b16742d786bf062a16ac2ce82011d6e20f4137827104d2366478c80dd0ca5081e1cd83a7074a223c37188ca840b0814103423b8476228c10e886903de21e214fc391264108fea338d92847721a4430421d911e21a4489420b9b2a519c4a240f18da6015a057c5a50b5e1b74380805681571b4402b408f9f3a3ee42148fb081170e4441b408187224fe202dc50b239d012612b804904a5015e0458f1500ae3ba402d84291e09016e0558ec7011e349c02b8ee9006e020441391e5231a376403c805b011611342288605015d02b68b981ea8103022c78a820b1e1e02ac763808b1e2a015c77492251e3e17fc0478d27006e16e430685e31dee020478280ad011a1cac8728f471b36044404085ff054207dc05890f102fa0412057c08d015b017487884fb1cb502ae0478d2700ae3ba401b808b1e2a16e445b408f80b6022c78a808f0bc602aa047c08b1e2a082c02d80571dd2022c78a85b90c1a20848aa8f0521da366c787843d1dee222404740ab9dee10f4787405b80b6349c02b8ee901163c5401b80f121ca4c3478284691b364784003821d015a3bdc35a85b904763c7c2ef860d1042209c33a91e519b6376403d80b1015e3ae4100847506562f8471480ab1d8d02be88980571dd2022c78a85b904221aec0578f228477016c05684b91ded08760458f1504171a3478240ad81163c5402b8ee900b6349c2dc8f0f015a178c0308821104e45548f292df05ae13740e6c18d0a3103c6411872b00ae3ba402d8d27006e022c78a85b9244a463478f8dd925223bdc056ca451e09016e0568ec700b63bdc0458f150bc6015c774823f1d720da400382431dae1bb479180af10460fea057d0e522264a5c989846304d247e202dc05b015b02b477b8f0501163c542f280571dd216e4522868d104243b44578d9a815b02bc0568dd8815f015c774808b1e2a433c78240ad81163c5402b8ee90b724a4478f863500d210da047c1071bb1022e0478d270116082c763408f81163b1c0e6808f04963b5a047c08b1d8e017c02b8ee9006e30d40568eb901e202bc3bb877d21ca47943e4808f1e1e06340cf81991c52396c08c91dd0ee63bdc7919185105a17042ac9157247211542a384cb112903c602b821d1dd102be0458ec700be015c774803725a602bc77b80f11cb6477478740f181163b1c02f80571dd200dc182926d0b1a088c2f5915705163c7c90d800708ce3c12057c08b1d8e017c02b8ee9006e45a40458ec702a20a2c4039185105a02bc003921b270502be2ac80571dd200dc61a85bd28be455c25f87f6815b02b4045c0571dd2091c693821d00ae3ba41238d27006e091476b82411d7202bc395911318f24c4c005800704d2022c79140af815e38a402b8ee9048e349c01b82451dae090475c8203231a32a46ec8e5b0a763c140788d9a815f015c77482471a4e091476b82411d723c1421580ae8117368c793405780ae022c11d420b849a0732045c20b0116349c2218f0e8117015c045823b9e2a08ec78740c38b960ffa045c08b1d8e0b6c77b820b08363c140618eb9053e08f403c807d1dae376472d888922ce4c0a061c2db0b263bda045c2ad0186015c0458eb905da42044c142ad903e07360458eb881873b5c3038085039a366c12b80310416106c16d8ef700c24a6c75c829f00f201f46ec8e5b0332030a0e6c2ad05b60732156c607010a095a0e6cef71dae0ab414f807d03990ab6303808504b10a7e16d8ef70406015c2ec823d1dae0bac78f83031b3600c496b8007064a1bb479185d5055a1aac13c8649053e19ca181cef70606073672d81990bc6082c20d94051e0a001c97781cc8607015c02a8119005a3c3c0d680d3103d0bae0308f0506064a4c2da843e85b70c1c105c0570b123c8c37682db1dae015c2c48f230b6e0154105808b1d8e090c69380350f864464231800718f21a24138876f222620bc411863f0b1e1832105c0ad0486349c2138808815b022c763405ba1f23b1a02bc05b1d72176402b915f1e1d015e02d8eb9041638a4693803300ae02b477b83c51a4e3b1c02f8f151e0a2b742da808d000e1ca433a8be1212a3c7c14585fd063102b669380571d8e082c78a8e290066109c78291af15ba3c7c2db85b51e46) (ReplayFast.packedGroup 6 0x3e1e783d10ad20eb4144926b03d604944aa8019001e438460e8c290b1230821b0c0050786155448c887f03ea0df449e854506c10df62aa89550a9a07d425c858e86c30d1c1b04005800a0f0c18a895906fa0f54092855508f50f562aa83cf07aa0f4c48c93412302497445485410a9a02f40e3893d0f421f4429e400587860ed42aa800507aa0f4c2c689550a861da43878c388b1f0f3c1ea854322fe12022c6c3c3062a07cc4ac837d915202060b592b3256a0dcc1b5837d0102075406a852f024614821bec13b026a1482195c37d0f260caa144c569079e0f4493583ad24ba02c40f5828900a23b7c27d8eda86330e0c35d83190779162621a87c289ab0f541e981c70aae07c43b444c7898a05d409c91788937154c24d435182c605b414a4315862a131c1a8800509aa4d9c4ae44d5800a0f3c1ea83d10b12049409d8135115225744aa853b09aa24143f487f30db24fc2283c5210a0d16264aa800512ba0f3c454893d0b1a02f406a80cb0406191446e8589128d16361e883d303a60744040852d06d605140f680e7128e128c3fc458990061c5c3a2453d9006251a263c2e3098d0fee0eb836b0a42079c28d816707f6080a290c0fb0a4114ee95b84190a4303dc01644c7898e246223dc1c712aa003e1e783d507a6150c0074315862a21fa20cc0fb255d0d861ea83d30ae2148440583610f410c5620c831508f6131c487452187aa0f4c42083650ed111ee17189330a8a11ea218c6d10861106618a8005129d0fee29a823e878700144ae4315800a257426e8005079e0f4418a83fb190e320428a843d07862e621fdc31509ba00141e884190a2a32642908ba507870fec1e14419862a150c2ad83d10a760fec2b883cf07aa0f44405880d0fe61fac274819109a90fee2a183cf07aa0f440ca819b07f6106229dc53b1932110c5ce453b886a10e45d243158a860c52290c075287245721e1c005079e0f446148c2107863072282c3ad0052460226dc12510250f0e21a851483b304ac1e14005800a07642a384da89b3037415c41d983b2256423dc31506ca11ea002c1d9129600141a8889a800b0b44002890e88630d14379432b90ae4cea18ac3d507a20f4c2ad831483b310c424f81d908621594195854b230215fc092870909b22494257895089b30f3c1ea854709aa1fbc3eb84d912c507660ec84da89fb11c444084d483b310c41958463071a07641e7831d09e61c243288fd512c618e445f44f38a9649ca26dc431093f0b8c49e4431800a246218cc7d9064d001618c800487871aec1934319a102152c45f839b070a11ec4ac873b10fe034c1a38813024a4c8406e836b0226021402385db05b607bc4544005800a24f20ecc7c323fe0762097c5050c020bfa004c3f907ee004c9294005801200148da400992aa0cac49688a9025e151c1cd83cf07aa0f441e981c70ac61e843c5887f0f9a1fa442a800909a6135499d8431078504be2638b4d12b1001600283190a1a002609788a90012133415888dc8633131c4ac412f83de21fa002c005025e143424f856721461b7c02b84c70da623fa097c00508c60ed419583cf07a21464454887f068e05f448286d300ae4c6c76d8ecb282e0d7a007c7fd09a9002618e88be800b158c0e3839b09b6118c19583cf07aa16441e883d30a4214ec3d0831907861ea43e887e910aa1d74174933b25fe13cc26a8125000a143471580bd23fe11c476d866710923aea002c00f0012001427e84dd27a21b4c097875102b913ce27988728a430cac2b181c707360f3c1ea83d107a6148429d87a106320f0c3d487cd0fd221542d4933b11de239426984d508631b9c0c884308a43148429dc54712a914862b1895507a60f540e387a10fd2152c1e7864089fb131c43a44f38a1a131c4a544db863a0adc45f44d9865624b425783cf07a611bc2388639017a43ec45f44cb8c8e0fe224fc4c7113d10de28591c28657251c1958567213210dc1e883d30abe23743a2866510ae21643c98725093e039c8db91450762051448286d3067a0a3c18b432b865622a2263c39b08f512e6092812b269223da23dc3d507a21b4478d855b27390f163c583c4887f12943a0443792320cac16888a887f71fd43f584d48787071c1ea83d307850f1642a8f1a87871d8c0ef432b86a225642b2832a86f7152c02d432b8656469a18ac78b06290cae2858511065621d41a8c55d07aa0f44368835109cd0da634e844702210cae28589590aba0cac1a8d0e310ae414a195c3d507a2053427443158fea0c52193c4d90a42136a192c2c9069a4dbc854802c8643423c845881086330f4c1ea878a862b1b4427343098cca1d02183c3930d6d0c0e19e833f0672264a11fc295238202ea105c20b047d0bf609a829482f3159c0bc81ea85e7168c29f42eb851e01941114019803214ea00ec01900390b6e00c85ce85af00642f642d18032184214ac01908f5033e00c80ce8037006400d428980320f0a11dc019278d087600c837a840f006417e420580320d420bcc01902f1080e00c829482030064080420180320c820bdc0190611040e00c817a819b006406640d180320342072c019051102be00c82f2805b0064016408b83e25122034c0690e6d02060e881d306d600a629681ea8033006410286e3107a245c15888da8043186c96140198b3a02bc04080e50032)) (q (ReplayFast.packedGroup 6 0x151436e877320fa1b8a38dc063034e18261d485cf8ad6173a17bc1a70aae15142b9880b211e20643aa8b7a834f1c6c03182f7034e1f3217bc5751016422c031871b034e19e42a28555074a1d14382865705ee1f243df8609014a186c089941308ea1a623e4c063210e0eb43e442f78aea202c8458745034e05f450c41a78fae15142ab85731016422c84792ff05d2039c0d38773092e3bb4a088efa834f15142ab85731016422c99d86c7211e4ebc0a292ff01ce1f5c407875708360ea443390d91df604441998085087a110c32a898f1dda3b7478182f7034d1f5e2ab8545064215ca3e6c575101e1d5c4f283ad0ad24e2c0f58175028a436414a898f066642b492e47c9834a27d238fc09d02250c86190880a85271c7c14982911bc91efe78082911d7d1ee631c897a8f4318e44eb475ba35a45c238dc56b0e351cce32e89dc87d30fa43a286e28e3f3dfc1478e048dc7278c0458a928dbb259c4c3907d13191b261c28a6a896728442598a088177098c05d46c1808249fa337c4a30f41198e345873283130624360462783ea1baa2e0c3af0cdd154e2e0889c891b157c24642f58732189a0d4c1a905e9131e0f88662872f10bc56e41df884a4ba2031c1df072e018c26381f503e625ba263c06316c6018c1cb8a131572154c40c908f101612045b344ab89562db2031c06303be0e5c2518545098e179c1cc8ac30cc344e414992cc8bcf128c50c45a589462702263c1f503e625c21f4ca1701162c421f3c38507850e5e0ef83970dba07d44dd439783be018c25186dd03ea0e5c4c3437d86820e0c42041df80c62ccc0b5c4a3167503ae07581f113fa128c4ff4147828e2cc42518b38828f12ac2588b2a81d726ac25189ac80c7131c1f485a50dc6508c4c789e515720e643ad85570ae62034405908f03be0df42b5870f02d650c42f3814700c61f4c56486c91586195c075866111b20f9c82886330d350df6569837d15851be61a083832105043609281a7010a04322d2c3e9154907661f081d887d31b8c26383e928020c8498543e987d21b8c2638555286215cc332880b064228621f4c6e3098e0fa42a289fd094e2caa1f4c555098e15cc40583210e3d0f9e1f483e70b4917861c383450d7604ac0ec86f30df20b9c0d3804307ce0f842f084148e3f131c37185550ae6202c845874513fd0f4e1d1871e872f0e5c1e947b3868e511a38bc38527751b8e26386dd8ad61c3c117871687a705f42b4822f07a5196608181ea87a727044d389a1066a0b141e9874501ce215c0f48793028a1eca263c65903e607d4263896712e2154c4b7865312e5131e32c81f502fa08bc181835f098d1ac64c387f10ccd131e32a89a113861aec7d8422f8ad2131c11780d50196148408181e8845f15a426381410a0e040c290822e8cb31ac40be86dd03e227fc4ed89fd0aa6151432c46dd935626044d686a712d505061c8814103a11ac63588af927fe0692358c5550a8a47542aa86e30db9146e32f8b38845f07b41ba86b10a3503369998261047a08bc88d9347019a4f5410047b79bee0a446f147a18aa625e23bec6bb14390b964bb89ef143a0d1409586bb05c91de62e393bc8eeb16648684773a57a2a323b4c5990b2a509a3b3c67f20511d8e225844f00a218641ff475d84aa51a488046c18d82347a3a8c59523f91cde39990310d0640e2399c67f0d1240ca2e9c54513750a0614385d3050102ee01680cd01751c7e07681e08e3b2bf457c83e115ed1c6e28e8efa8e330e6c420416b8aaa4fea097c16b0ad204bc8e6471782fa0d7c1818ed88cf740dc33d903e8187113c061844a8e0343e47bc41e18aae0782317c62f01721182181c71706061c0238bc3030e2d05de0bf817700591c5e1a3834313211c064d1834515a91bb68e38ade86cf0e6c405836710290cc616483308dd70e6c2d446dd8e0a1b74332852b150d1b969508897277e3f02371c3a52881085610a853e8d6314c405d44c389861ac21a4c025098a0d2236ec52b15f51ad60b786b48d7f4a0c7b346b7a57a2c02080c569076607b40f5817502011ad60b2802c8d5b103c22546ab8d760f561ea852a8d4f0e8c07683d28ccf154c25191408ca7128c84487448c8f08c412a4641803e004c0a1463fa7a227b211cc2390f7118d635d86f886330d0409583188c23150c2a28b648bff08b412a45ed8d7604ac9a245e58da62bfa2ebc3af253917563698b188b9f1c2c87541a58aaa0692056c161026a02b22dbd37b10ad16be28880d68b570f8423840e187260382002c005248516962c685908b470eb486c459d8da60cfc73a45938df644b2002c82f000a1ffa2c8c0051001163e00287188b1b001438f4589800a1c7229ec6d3161d135630586f68417082c6ca44b98aa626fa24fd217257a2c2a078c0f1163511ee19d935687f70e341d5921482f30ec40bc80b1236d0f56369887a87a71994251876687a31d141e7c4a323a90f0e1a3884086fb12ac32e943086c30b241a6936c859b09841d7874f26f20b34435823904010c5638486a481e31b7c078430981aa1482144c81301ba1534071813507f5003e09e82cb02360a540b78095037d001618a895906c200141e183d310fe003c0f888a9128e15a4935817d05c642640738905127a23741d084a30611003e1b083c30aaa003c454849f000a21fc1e1854509a9) (ReplayFast.packedGroup 6 0x51c5a582010ade202c406908b0fb6046459d42018aaa0f9c0f68a9e83c315542a2820109620784143856f1016203484587db023227fa0f0c4b10aaa151450181f1074e513c99f875503c21f1c363880b153e039c32b908f275e05141574201940a0a1c5a141b18aaa03ac2a2806306ca07c426f81b107f612c42b982010ade202c406908b0fb61fcc3e9881b023215b45468a472132191431c852d028a437c05e84730da213aa100c06309be03ac1b281f10362080407f90990c8a0da6296836884030fec25885550a8a47541004573875a036c3d3925d095714b486c938b246e07aa1fdc5550a8a2c7c255856d0db2053c42b885b21c61fc49a1856f09462dba0d8c5550a8a018c2b58573096206c42b7880b2116206c2b683fb13b106c603185450ae612c40d84573963e287c2b686d9029e215c87193431435137e0758608898f128c43b436581d6018c1b244ab963e15143718b7286cb15ac28b870b1e2107b607f81a6836306944fb411988aa197486390cb0932137c1b2878a81d7018c08c81b103e212ac0f680ea892b07a4130d31d021107b62aa81ed01fe069c2a28b3b094615bc405908b0ada2c020f6cb3b04c22a920d3c3b103da079c29681a681d7018c08c81f1036212ac0f886d113fe03ac24a8a008957280c2a284ab01fe42643228b370a5a069c25181a515fd12ae2aa8a9f07cf2cdc130c54507a106c608c81f100c615ac0d883c304c2259436f81850a2e27ec368814f1d2d0f0e07f90990c8a14b40d38369a3020c1e98e811084c307c451041b184c206c41e186df075a43641ab83070aa215142b585170da20da4660937d10aa216c3f8856f094629cc57683e916250f0e1d690d90666485c2a885450da20da49be885710b61c8c3f886f30ade128c5b886bb15d90da65618ac9094612520d8c36903e206c442b90e30aa227ec0a786d5216628720d8c56d03610da690b81f106d221543f589ef143a12fc2f64369a6fa2792130c9650a8a1554100885b0fe22dd4251856e840314ac10041a7883205cc14a90a70212011c0e941a38a2a3c4208cc0630ad609841b381a301fe4264322852d2302437c08c829500e301c408841a38a8a15540d185711016422c2a2856d050e25944fd41a38aaa069c406880f0f1a1fac3ab872301e2033433c921714f6288457881a316fd09862b5806304c20d9e387937e84c3151403189650dbe0982183c3ad01b61e9c92e852d24d207ac07b801b0587011c08940ab8dbe02aa143c3a7098d09862aa92bd0ae2202c84580ab04032a443a28b0e83634df44ec417b8746131a031c063036226ea045c65d26d5018e03183db0362022c0bd81f5161a424c509417b811606c40bd82010d9209842558b6284c30b0c045420180c609841c980db04020a1c31493d882f7022c0fa81b100c605ec364834705023d2ca0082e58b9e1ea2161c39b03ea1eca045c08b0362018c16181f107b627f2161c06307b6022c0d889fd011606c4161909315f10b0e0318557011606c42e7880b09022cb2045c1b11376018c1ed808b03e206c4509408b80c60f6c04581b116c64d9c50983a72272124c966408b80c60f6c0d889bb036225949b382c301162c32161c1a513e5086610c8258836306c42b4909900c50a062aa839b078509e60528112836306c44bb827903e606c44d981b10b4a06c42a28965034a269a13dc2b706ce2c7a13cc063036215142d285570ae617841d393290da6269a100c39301b642fc100864a84132c7c15b89cc84030e4c13080db050106c638d81b106d207d42a2820109464af44fa42018a8a06944fd41b1840207d40d88306840306c413d85450aaa15c4075856e82f70ebc1c9826101b642fc1408593040205ec9b441b18e3620343c6836900c607d42a281b10aaa0e6c1f389d683630ebc1c9826101b6112485f8209036209e43a782c305c91c6e13d8369140d16a607c80fd00590da62a2855703e215c41b4871b03e2155c405908f228e2c7c3ac82b71492151440a872700c6098406d81f1073216a485d87388eb31c6c13d81f10aae202c847914706d22c7c2a2907d15f50c2e116913106151c6e0f88557034e018c0f885e08d4f0f8482845e18b9e202a1b4c27b06d1068e1a2812b0bc205240d145cfa116423c116875886d315142b5870f074e07c42b592cd1e2244e4073851d0cae0da2183c555034d09ee13d80630756173a13dc6a70a8a259438d40cd87564364875838d060e0334349827a8d4f07c42ab80630cf20eac86c8545074e1a9c4b2808b0ae24a8c5248b15101a203c0a4878d0fd61d5c39185e106ae1ce60458ada8d4f155c1d582612136151499841a78a8a15c2031c1a70e3e018a0d3c1a70d4e26ea0d3c6a7034e1b760f88a128d4f1a9c031871f0dba263a353c0630e3e1a9c03186dd0e3f0eb42b481eb02ea4e2c9348521052a1c7a36ec6dd034e07c42a2871b93f61bfe2f381a48dc7128c0d246dd92ca018a353c9770d4e2702330c55523aa1bfa1f4c3a50e71069e0d38ab9034e0fa40be8b0d26ce4af21f4cb63094e284a0d3c3e9034e128c56143e9834e128c2a283e9094628641d285450cc10fa60be92bd16250bde95e8a48834f018c0d382f707d20e344f2856b24c50fa60d380630ad644dc38d82f7034e25dc2a285751016422c3aa83e885ef0bdc0d3871b03b6))) (q (q (ReplayFast.packedGroup 6 0xb8c031465f8cca197c50b42638eb20a7c2d880e10ee61e2c3cf87a303e615141318d850e351e8e6c282b113a91e7e2a280eb12ea07cc13189be8f171d645a247738eb20a7c5b44759853e1bcc0314755816200b23a7c10f1072044a397c54314391bce165813d0236035406582950d6a02541ad81bc8dc7150c5b845b1836a2a122a0c0a3022514ae09e811b06a216c226fc4ad0349062e66b8359027a0dcc2d880a1031604421b9c359027a49742d880cb01aa1ad20dac1b501c2137c1ac89e521560b8c09e925d0a822ae456480cb01aa421466b8373152a3a8c2d8852b034a1acc35a885510b62b343f582ae89bf038426f89e503e62a9226fc1b501c2137c3718aa5159a0e643a386c88dc7276c4f0839b0d92150c4ef44df836a03844f28aa50732155c165813d023636141db80cb01aa0a5451a86b5012a0e140de8333108106d654280e1036a0c244b3856b05c6485c031897f1316137c28b81850dbe055c74b46b1a3aa414a1dbc543159106d6070829f00c606d4143898b12ce26140f983990a8a1b220d7c3b70d3103860d780e102462a120dac98101d62a62070c1af01c206d44be830985c60a1a0dad217053e0a1c4c285d3130e1b8c4bf40e1835e038453f86b1130106be37981b5015b0eb486c838d035e02b4088830902251bce0da86f305c61cba0dac6f301c22b7a0d7c1af036a1412024c25300924faa28dc6650a351ce607393228bcb1b442f246b1853e0a1a330c33f24310f3e1e788a081c303843588a8481c31ac40708aed0512020433282b1017628f451d86d10a8a1982070c6b10e5e420439c40bb99fa1e9c07081350a6202ea39cc2b1147d1cbe57580eb1341192606f8649284220fa358c6f302460a7c0318287131626144c488a10d62216a38dc2b114dd1c4e36f86f500ad198625186608de7048c37946f58da21752379c29f050e1bca1c7c38f287d12e62a884b88de715541c8932126ce26ec36ec3d11381048e855811b01aa032c09146c9a8063fc440541a38ad6068a356c6d90ada0ee49a146598c924dca002c621000918f606e810e8a7706f409a813b0a750c361d7830c86db0db48ce46099a863b440cd8e328bff01dc89193148bdb3e146b445e1802a4bf22e7d3dd1f7d0d961b283b92741127e04a850f0d5907060e081bd040b028c28941e9874e127a091c2030a5e14b40f581e906e603ec290820502450d962ad83648b6302840de4593a736033a185c3a7211e422c97f93af01ce05147259375061511ee23d81a1032e342a23dcd45032a39ca239c65f157d0fb61ca81ef08f50f361a385b086170ebc18543c7a07a0f3498c412f825e4ad21c9c6d10e5e4df205dc0db0a42141c0b380ba85370e4c07080db03a20fb409a85a883a704ec0e94217897e1bd49d0413f81ce10fa04fc22d0536085c1aa809e81f30254016409f81fa03e404f802c826f04dc09f802c878b115433283c683bb15643d14083810627241e2870909e60772076c4550942199407643c78a8e1b4425f86f50e0d0f164e5808313920b444dd89c9063a1ee41e389c112ee270c22a84a5212e0e9c2a388550e821f4c073859283bb020c4e482d1137627044e38977138605fe22a855f038e0e9c1e24083936626ec4e4831d1392020c0bf84cd08e505fe2d5898f12ee158c4e0854b0b9e271c02d89c3002212841f0817f134e1b4c99d872d10aa26843e98391225e15a20bfc54b00b61784275941701fa05fc73d81dd1be117864e189a10caa1aec7ec881f07f21f0402585fe8b9f11544bb8563038e0e6c1e289c28b570ac44bd443f88aa197421f45a58ab23ef2157c1c70aba12fc1574593a4e202f408745698a8e115425085aa878b151c1e2449f8cbe115425280ec86a715a432c40ed81da1d02041c49f13920d4c04144df8da2262a1a9c3530e12152c2bf85650dbe015c1c7c6d1138d0d4e3848352859b0e3c166449f93920c744e4849f137626cc26f897a89d70e449a48139052a075a26fc4cd12ee158c0e3839b0a96270422a89c30a8e0f144e3805b136e12841f08edd280e207c8ff83d8878b12fc1e2449f936611ce4bd84658562263a0a0c22f02810fee42e924087cf441c17f93fc84b711442fb844a810727241f3831d12f6272c04182b3131d020e1d584cd12ee020c84389a704b626821f3c9cb139226cc18e82b712f50f1ea2889ca871315ac389937e850f4d9c14341198ada053c08c4287850e03ac03181f503622da2143c287078e0e221e9c85721c642ca1e3c0eb16660f1c1d69086878f03ac36e4389850e03ac03183891666018c90b80aa8713127c5974287850e03ac1c48aeb03e203ac4498a13161a03ac0f68ab916ce0e94095863c8713018c5b4428780c603ac5b494031016422c2b68b0d01d6018c5b482871426500c405908b26fa07b455c436787120f1a1b2c14f203505061c980db03c205040e887a7027214b42908494855f11943cf427d8ad64dfa131c4a307a5080607f909908321914296853502e608fc10e41e181b60e4c9c4907f03a21064299813904c64272075c0eb00c607d41da856b06cd06c6368827c828f0e0c14041198db248a2075c0eb0a8a018c2aa81b1028e07842588b450ade202c406908b0fb604642b68afa83c32c7c5a1856d0db2053c42b90e321662cfa0a3c1b10aaa03ac2a2806303c2) (ReplayFast.packedGroup 6 0x2b604480ad001e1bc44f78a1d0d5627ea04ac089015a003c17180f90cf21bc404a8a1316d24d9c07a8b6681f302241718b6901120b8c00780f916ce02242b5838d05c61c2c35281ab038103e61718aea81eb071c25f85510d760e9c82986d110a2215442b885b025a1fac87187f109a62b8c273914102aa123407a409595b227a4573813d15d102260448a5702b6022404a80ad001e15ac9ff810b0caa1bb478680f90a1e281c2ab8571101a1f4c3f58b29095a049a0adc089001e03e4085815b0a1e1954376816b2055056e0568089140e155c0858545001e15ac00884ad0ade20343e987eb024f2d0456f83e10d761954269852908e211bc13a870f1fee260c7b0410b8112025459940f9811202540568b33140e2d145a081c71676151422a86670b4a202a060c42d082902260608089012a29ac07c8545073207cc2ab800f0d8a22b207cc00f147d038e2a180f88183022405689d6811306c4071800f011203042a2810a818315141cc81f30aae0e1406088531082039c1588333067a16c49e18ada818305140b882f5067a2b6a05fc4a315d902260d880e3015a003c04489ef070a0d0c50e86550d763b5478683550a1e27ec50693bb22860c1a044c3210362038c26e8095015a003c0b78a1d0caa1aec044850f018240aa044c0a1143a1aec0c6801107c202fc05e91ff04c6354c7408127025a01740ad8088817f12b405088a50a8a02fc084416f81c605940b78295246902fe0738a1908aa199c405880d0fb61f4c3f5849b0cde17a405f4321815a003c4f74307895a15d217bc5550e31098e2a284ad07c20814406856f0a4a148c27e42058fa61fac33441b1801e02b404a8a13070a4d9c07c8aea82170e1407cc39903e6098a071c0e3015a15541c28095001e15ac07c81b10c22042a0d8c00f015a025407180f90aaa0e142b581b102171c3c2b5810b040a3c420d8c5430a8a4844573410b873215ac42992a31082039c0a283332646144c0e140f98aaa50042b888150e4e06c431f40e383e602b42aa800f144227bc4838a1c8183179c5094095a6420dbc409813501c603742a680ad018216a42a08113012a447408240c1a27603e408540bf88aa1aec1f085690c86101423784d3018202fc093858d0c6e18ec260859084f740c47e9846d1b75098e2ab88ac847f0b1419a91a284631804913420184e23eb20e9c81d1629070655c81c11619059e54a8167162502b6144855502c2074c10080ad27fe2a7459683d1166908060e980810aaa0a24118820116d2194c0568b368403074c118854302c203842aa828904020f440568b3a84032d8c3a288570e462ccc10086f102cd08c60b08081159a058411884c7015a2a6a118c161051202b454c41d382c202042aa828903a608c49b382b114da0f4453242318aaa2b1455d8ab528460f3a0e9c0810462074c0b080e10aaa0a244838a6f0ca6299a118c2b103a7058407080810aaa241c56641678a860f445864161a132191407f852d0a6a059c0b08295047e074c01642018d760802104c3551f6d080619c93de83831aec19c8392801f003c2a1854503820a7c14389b883831d1c007c1c1001e0a7c143897705aa0704075829f00c6426432280ff0a5a0e44100830703a9070609182c9240e003c4fd86ff142506d62db856c83170a1c4bb400f801e062c0f981f11366062c164800f03e61bcc5a08b01027a2d120c5c00f03e2076c16a856b031603ac0da82e300c6145c190878a836b0eac1a586c106cd062e0ed856b03160d6436083ca827b055c356400f85aa003c07082630aa204f439782090ae104f60558747027a0b5400781b50746098c05592a302ae0b2458082b1149104f616a80ab0e8e003c0da83a304c613742b592a3028a04f40e042099016422c9be81b483830d640e0411b968a055c580400f815615ac08d80ab04f60ed411885fb0ad61c5400782c906b63b649f987170411003e055813d10261ebc3f882f7001e143c2ba84b30962289217bc72f2806288213dc2310bf602ac04d8a06846302ac13d856b0237046c06a813d10260d6c05082cb038a144c30d884704620ffc32c907085930d3c295427b815609ec2ab80ab061a15c417b82c9101509ee3b986b70e8e0e641c285570ae2210413d852710151ade2ab80ab283a15c4405908f074e4cac9d786c7028a21c435b427b870a155c13d8570861b150c53b42c985920d3c1864773813602aa360d3ab0e1d19662879227089917ee09180aa8a73154c87486c08663150c4e14237875e08dc198438f8d1a166a1b9c425200d09f629785388433027410c40ab86e6137413e80ab0ad6485c38740ab86e613740554389871219fc341904a8713413c344904c846308c4309825686e70a7c0bdc0630ee503ae13180e102f603ac184897709ba15ac28b92170643061436f89a702ae506a184c97703e626ca075c28705c607d40f8829f01d627f20bdc17b04c616c40708977064217ec4e1417b861216c4131817b09ba270c2a1838e82f70dcc13185b101c20a1c0bd8659071105ee143908102f60ac44eb417b940e50740bd438987464cbc847880b02f617eca0e82b114ed0dce13184dd0711098e070826306e6062c3c5c2e30ee70a1c4e3471b8c36113a1b9c26306e61c6a165c2cb027a046c06580d5052a1ad404a81bc8eb300640e1471b84c6)) (q (ReplayFast.packedGroup 6 0x4c00ac0d51c55004e0078b490a96046400a8013043a46d42b38055008e04ec026865504da0dac0f5814502f22d045a284bf13662b7c28c86ed055e0a0422642af96762d142ac840109d21fcc42184308503181c0b088430fe6056a0bcc00f169205f402d84fb06be0c0c3768b291f3a48347d84119801e2cec5a4854b02322d140be81010e762c0455289b3067e0e742af86d3255608bc3764119801e05e45a491b50ace13745a084bf023246dc0f581ad01c904660078b490a960dac1d881d7160204644d98135003a0a520bcc00f1692159c2a58e2b034607540bc8adf06d646e458081eb0162080c08189b311262d12131c00f0a962d2212dc3e11fd107d62e38f488387128459d411b8ff62d0408d89b3029a056a08dc00f16822d243fd80a30a22056c1d3855b09ba051408d81c3069e0ccc37692ac83db096c27b417f801e118c2ad8b4902fe281c2b384cd03da2a9404183a50cca0d9458083b103d605143688735216507b60078b4916821e6458084cd154a0e7436a84dd0ab61b7c0f6885721c62cec1e286311982144459441ed801e2d242668aa50f322c049d08665167502be37d86fd015d06d636b827104e636720d2c0370b720e5a0d1c54b2691062e55984cd141d05ee2a49196828f01ec8df412d8a9222aa093c77d13dd043631c92d481d717b4075902508563f7a075c42f285d038e00786550b9d032600793ce81571abc33586da811308b49e24063962e003e00780ab2102018c04480c903ea0ed418489c712f60f6c23240e18a36062a064c1ed015602240078063264203740d18813168a0dac06982c306a502ae07180ab03da032409680e101d6472414040e18a862bba064c0ab01920384093810d01c60e0c05583410e5e0bda086c0e10156155c071834107064b143d787f109020fb40da80e30aae02ac1a0838301920e640d280e701ba4b143d487ad0eae038484d836f021a4812071c1ed01c503ae13180aa81c7038c580941d2579038e2aa8b410902202c07080ab01921554093830b140d02ae04480ab134207b40448555066226cc1c1839b11590386157817b055e03ac07180e1154a0edc0a342af81d602244c7418b9546197454d40eb81d605ec0c54287a21e1a620c5c0eb01c6038414380e301d61554070857103165072143c80b102a422c39387450c4e2cea0bdc2e3019103ae0f68089001e42042d589b281c7038c07585550112259c2d881ed13b61bac3d787f10902277a075c17b01c6022407589ef03da0e942aa82870a860df45034287942a280433286f882f7038c044897681c7038c0bd83b7074e155c0f685b106fa2a920bdc0e3011226242d8808903da0a1c4c040e3894e0e8c2ab808901d60abc07186e306fa2bb2071c089055e129c0bd838301c626f2157c4a703da2cea143c38301c5098e84080c8847f1d840f9c85b1e35068e0d189b283e304740a141ed85c6003a0e9c5f9065907162ca9226827b14a424c40cd88aa16943e886a680c7018c066813d038a04b400782e303a61e744f341d380c6033409e81c5025a0e6c36485430f3a27aa0e2c00f03e207d4171829f13cd04f600780cd027907066de8486834707c40fa8a068317003c990838121020d0417b83b705620c32066c00f05c6033426e800f0ad60374387808904f2068a066c00f019a0b8c03181f503e2003c0938a06819b003c171806303ea0b5455283450dda0e4a031c00f05c6022406680ab00c626820bdc089015607042d884a7132d033600780cd05c6003c044817b053e25a40f9899282f7003c09ec0e1024f03fc31e40f581ba18f40378112819b003c171806385aa1374044856b0e1e195428b905b0d76270a007c08900c603244e3856b001e1c2c04480c9027a07140c586a501d626ec07a8127133d003e007808902f5003e0e280c90112074c066800f134203d604480c9031626ec07a89650389074e064808913760224064898f019204f411f41c5838a022406481d30156268404480c900c6271c90881d3831607cc0e2c089019226ca0c5c1d3031602240f681c5019204f44dd823f80c6032425c86dc83a7074c0c5c0890315074e044823f213203fc322852d028a069c3d3800f03a6018c064899913361ab44c8423f811203ac06481c100c612e403180c90ad6145c387865520b61bb44e38907138507b604480630785074e04480c900c6269c4d9823f138d0716064898e838303ac07089688217197c08589e2836b0ebc58a41b1827e4ad20d5cab1094e2d520d2c1f327e905c62ca85972375022691e808882df1b640da416b8d86388a0b3c55909d905861a286348233156c08c415b8ab62b8a0aac16103d904f62e98082825b063405540eb85aa03aa064c18d050d031e0648003018d049e25885570d61042e32f8732817f02fc1398da4817f474c7aa40ad8eb2071204ac1110032044a044c089012a042c171812d017e02b42ab93670de20e341df8127027a2c5426f8b56827b1aec1ea8166825b028c2879323022602c406a86b5037e0bf424f840f07fe18542274127961a1aac5b340bf81120b8c00786f126ce2b6c57580bf0349042e044856b01f31c2c1f740958112003c04a80ad0de203e407a8b7f0d562c6a07ac0f5162a055c0e940f58aae151407a40f995de2bc409e8ada81eb1aec829885510b61fac3f882af0add) (q (ReplayFast.packedGroup 6 0x347c0c88e5483271b940c9842b083a35720c9cd4d084a3f120c5d06f0d1241a20bdc531229505862a493b701ad01c603881ef02c2484c15784f3168501c6038817983de0052038c3570e16485c58f814b00e216743ba939f16da0cfc736831d05f619441ff8e7108ce39a2038c54b0c3e0ae4275801900e1058617e8b8482b70e6c78d885721c6056c2ad84bf0da2139c035872310aa1fac42892ab09a61bbc19e81930bc6107c35f414986ce052418e8161143629d426682b1158d0586097813d12162bd20a4c12f06ce15744e58ae115ea241c5c2413d95c20a7c041412f825e08fc512412f876a1c34437813d0da20da49a68145163e0ec43c7836681830e6c1fd406782561aec1a081ef07320e0c2b193d10e5a16143d587ad0632176c36781490f1a1c8c01b82e702c21714060401d816603b433c8711003a0edc33981192102019a068c2f7056a0e0200ec6790e2203fc1d9801d01da0f6c95f81a703ce034440980dd04c1034633c80d082330464097406780ce4112097c391056a070208cc2b3056e05e207cc67320ad007633c801d01f219e4076801d0e2202ec14480d1873a194481f8067895212bc1a7401d82f60464097801d0f3202cc03384cd01da19e428d867301a2442436f85e520ce407c3e080a11fea10846c4412f803a1e640598067099a03b433c85490e76146c33991090dbe028409786df095203bc80f84251b1104be2f290428233143408c40ed831603b208cc12f0a5e465a076c1b10232072495f80ec839302cc15b82c2836302cc15a82c28317019c059817b05660c74525417b856a019a068c17b003a03420bdc0670166182c15a82b3149504fe345904281df1b4429e40cd80a2044a033c0b300ce133454e8067099a0adc18e8a2c80cf019c266831d056e28d2033c0670ace0ec40f5817d099a2a7c54d81450da2056c1dc90c680cf019c26689810cf22a1c54d80e106ca2a7c40b88570e4610dc54b833f0da61352033c28900ce13340ed818b019a020455b40cd8cba13343cc8a8b019a4e8442b90e30c622a9c28891b480cf00743cc84cd00ce02cc54382b701a2289a033c4cd0cf219cc56183a100ce05ec09f931e80cf11542af865d094a0e840668547031a076c9da82b7087e21640738725256a126403381b1042e072461781f90e9203ba0d8c01d099a0344517417b8cba12941d080cd099a05ec0d88a9e82f711542af8547195e085a066c4cd157613341c98799151e0e840668ac50a1a4ad40bd80e7087e2ad21c9c393099a2aaa1c9c799099a159c33c85af0a222ad4547858107421c3498f80e7087e2aea1b4c55b07a64902056c10701590bf60a690530772056a066c6d1019908fe1cc823f27dd0b463d08a1284cf05340a789f881671c7c05941d788f63b4a0e8cd6f032a3a4a08fc609023e348c0ce8cf4823f067c0d08e248167259408f81d124f2141407d82fd0165074608f80cb01aa080c059836924d102ce2b980ff0b4603ec16885170165047e1d6838d03a212ac0eb40b3875a0b8c168838d00c61b7c81683d501aa0a54065811f0166099c8fd80070b2e167c82a83ff220243c47f38f87201a119c20e848f07250f560e881d7246e00a208fc3ad071a0f5493481eb023e006c1bf853323010f561d6838d0a5a14dc8869180860f1c3c32a83a31e490a061ea8083060e0d0c14f828087ab0d1c00a43d18b96174434f43cfa5b2162c91d43c58cc61cdc342868d20bd0f0e1258698877f037c24284f528950b7e22282de874b10ac1d2400f801e2b3a1dbc00f08e5020e00780828127003c04943a5801e4bea1d1c00f27b90e7600793e0872f003c7a84393801e475a1c8c00f14610e060078ad086fb003c25b4367801e2e2a1a9c00f16d50d3e0078b608697003c25e4335801e12ea198c00f16090c9e0078b1c8643003c5c1430d801e2d62185c00f170d07e600781f88613003c5054307801e26ba17bc00f16910b0e0078b24855f003c5a34281801e2672131c00f15e507ce00789c883b3003c4da41c3801e29f20e0c00f14a506be00784b482ff003c5bc4179801e2a8209ec00f170104ee0078a228237003c5ae4119801e2ab2076c00f14bd033632e840309520332047c70d0c3e1c2a00ac08f002a2ca2066c5590e0e215c42c90e30e4a04f4273408f811e004c503408f8232003c131805b1691005600a8b33019a2a9459d8013140e0e8c0764015801e106c5a4831d002a152c06e829f1676023c5a584a90236446483684830a6a11742bf82350dda182c81a411b801e03745a4829f063a070452b408f9026049414f841b168200540098a07011e0f7c88c924d0b961bb419387e9211606ba047c00f1692152c990836f06d60a7c56f80dd0836004ca2e84830a6a117c2bf86930caa1a5c376811b01ea18f4089873b020a0a9c12189b3068a023a066cb330386003c5a4854b063a295c5998b41019a09cc59d817f0ad22d143ea873b0fda26cc0ec8adf21ee13aa066c00f1692152c18e8a571666106c00a83f916820f8409d8b4b0a8e004c50381c71faa2cec0669051168a1f442b2908b0afe47e434b8fd9220a4cea09dc679095e18e43288fd482372ca45a28013140e157459d84030da2414c42b90e309ce12fc5a04119968a0e9c08d81f2802b0054023804d0225005600780151691004e0078b490232) (ReplayFast.packedGroup 6 0xa3641582e8850f190428c8105281909ae18086df016606340c2814b254a0b8c2a587a706021b7c059818d030a1c24328814b0da60cfc19580071cea0d5c14142058a8e081212ec0dd0105096e26c8082847f0b4451241e78b06079a0c4c019031108a608092910d3906fe04e8097005903260df80c882130f7423080b9021107060e08d24840f182c00841e38172043a0f0d2bb220d077634586851f75046608c801083b3042c0a68488803f009400f810481d703ac2288010839f12bc00841c78bca05242ea41ab88d64cda0c9ceff0d1a3c4a0c5cd6f1e02066c72241818ba2457a0bad261244e0a920b7c2df055a0ffa0b3c1ef0732176a0b2c229050d055e0ab910882b7028c99185110a8203f40ad92b9280a01449fb869882b71a548df814082af46fc30790f082ab05546d082711b69055613782731e81046608c920d1a7610947c94141889e08fc008412387a24932090c155099a003c040411b8362369c2338da8820311340c9801081f30f8400840ed897e0772009c3a10241004600882e301f1004608080ed002202cc00940ed81da03e60808b2881db03b45af811b0a961c248759273075203e2076c11b01da02cc00881230cf2283418e8651028204f484989651611050632a85ad1e3103b60808b21024619e418e8651164603b42528efe81db19e408080ed0021048e18e81e08203040415b811b028204f418e8101024628e41c190c114b5050608d831d217204041cd8123068e0ef43d4908b21962d52080c15b02ae05041cd8a0d136e05f4584822f0b5a04020adc5630282046c09189b70a960c7485c82ef16ae2c241a3806705ea030457281450d8e13ac11b81aa82af055c0ad811b236a28320adc1410a31055e091814116b61e744db4141824605040ab907101ce1e043688b5a82af2d3408d414182362d3408d812301f21e64506412382360044266831d15620ac45314121867e1b4c33092ab108a147c26b4101867e1b4c955855f16a903b60768b26819305ac04140bb80fa032412180bb02ca048205dc243048a02ec2288123028202bc1fa80c9063e01f4880810102820dc4299831f00fa42420a0c14101920dec05d41418192091412180bb089e13fc091831f00fa440484c90ff0302044c08881f7053a0a641bf81cf071a4e6c1ee869906ce1c440c540bb8486091405d90f9047d02ee87c831f00fa048c11e80c904420514199814123b643f40c080bb004a1b1c0ab861f06be1d94103415780220c240ec83310ac63e2c8a34141863e01f4091910107b60322091c2430192091418f807d044210343028603047e02ec0ba8121852a044a05dc1450666060400881210a06153c2b2830903b20cc48a3875f0f2602ec18b40c9a4c2032207cc6df19aa015a064c2450486113c064831f04420514199812301f20c32091c31f0dbe03241228243089e33548da801100ad03e60b7833081930914121823e81130ebc044409b8b0e2bd2040c0f903e60204193835b0142048c165943502760c2c19085130e720f1a040c09b01f207cc0a0830b05ee032419380810276158c0e38263058a0bdc1c183950da649043d2885510ae1e343c98313051a0e0414d81c3074609aa0a0c32701360bdc06480f903e6098c0a0813b05120c841d183530a8e056a0a0c6d505b2055c33680e70f2a4c8c3fd816681370c9c07c81f30136098c0a081e30615059e0b3811a83c70ce479f82aa828303e40f9832706ba4d0409d81c70136098c91e81c3070e158c3d2825d1bc20e0204dc35901364e441c0813b02fe1cc4165830a81f3078c09d8367066e03e4193814104b6098a07fc0a504f2186c088869d0d3e03fc07d84750eb9096e449830a8283063414f814106420d4c188811b0a2a505c12d4311814a186c088869d0d3e03fc18c40f9864e0c4417b833b03c604ec0c6822f05ee0d7c1ba82790caa03e21bac3db0702036c15881c2866f0c44387416782ce05fa188c1e3055702cc09d41e3873a0eb40e38327073e052c9098263058a0cdc1e586a521d60e041ba856305560c443c8879507d21d840e181e301b61124073824902110aae2b18381064e052c1cf86d305561e543c9876110ae078c14b8706875b00540f79093064d0e7638783b5074e0c9c2b1814b067e1b4c99d885710b61e4c3918761062e078c91986f687270de48d842618d0a19fc77f423fa81208fc1308d5a8723027494540f18da203c209fc0070cfe04fa1b9c259234a09421b4c369032a064470f43699ca2066c7074365829a053c4fa434f832a33d2056c5110a82028c0568110868311840f8c1f10a7d03e61d180f885a7130c1698182867b11a47a3914906950c6631492db0ced0bee2fb919885cf17ac92f42c38336065470d42b599f2063c68841e196a218e4531418b831619ec33e868120c904e612782471ec904667ca8f9f084234fa07cc51d1f6902ee3698330803b1c3c071400f8166007408c80bb19fa1e9c06d852d001e07841179389027212540728506801f19e4059801d01761c4414080e306be05f428b800f01f1007607f940d00390abe15b81c284c3108c6bb423f885e0dca10bc12703de1bb20fcc43d227d038608581ef01c107ae88c86b883cf016c926419383261b9444b8bde8393395c69181911c49070672c81911c4d06c67cd8fad08d236aa0b5c6c302d6))))) (q (q (q (ReplayFast.packedGroup 6 0xbd41ca432180320442188cf6b05ee3dca17ac599111a4324177c3d11fad09ae6a48d591a6e09ac0a882ab851646b2135c26b1ab234dc9238d6e84d70bdc1e8888d1ee5036e001826b0c3203e412785c705be0acc23686390556036c53b42df8c32093c2ca8166857f19fc0c542b39ffa0bdc6b642ab99ce0bdc6d942a59a3a0bdc77642879d223bfc0ca8d6c84d7185c30c80f91709073e04d81aa82cf0bfc08840038b9a172c2e385c90c2e18642ca816702b62db4001846705ce11a418883e71e82030480c8db5049e091c0838ef31f4a3ddc6fe83bb00160a3c3a5876e8007059c30b861902b62db42e685cb0b8e172411b826b0006052405081ed01820a94143830b1e66073c7c942a586b62bd41528d2b05c233b40dc8d4a854b0c2c7998fc305c206e471a40038c32171c2e581670c2e056c11b80730b9a1664001824f048a03041db8111022607b4152830b0336065471a80191cf10a960c68b6d06320d9c6958d471a6609c403692ed1a9635442bd85790c5e14fc6a38d4b00da17c428c896d09ba13c4680840b073a1f2c3c48068800718642e485c70b96059c30b815b16da08dc13585cd0006091c06081ed050e0c2c0d08f92850f34ac0e78d3a8007059c30b861902b62db42e682510b92171c2e5823704d60c642d982ab020e0a1c00183cb1fe63bac79d8345077609c415242ab8ef217342e585c7055611ac19a827114e10aae79c8daf04de29c2001c251020e0a1c0018fc71bea3b8c7b785f100da47ba143cec91f263d8c6f485f100da0a3c7a681ef0f35000e0018ebb1e52073e1dd827105ba0a940e78af48007094408382871db63abc6e785f1051e3774001827e850f094408383bb050e0afc3c28783222619d40a894571e650a1e145828f05be1eda135cfef03563f2c235824f048e36c47738f9d1ee2041c1dd85f100da3ac46fc42378c32081e2ca83e683db34641858eda83b73b8c1738ef2839f50dc843416782b6186419081cf16c5056e2e585c728b9043634580c181820b9c1858d4e81833f1c18b8d5e8027152c3d38a7b0026019c06086790a961e9c32889650dbe2da40868b1a80cf019c0ad8a03074e004c0608b2f02ce019c0ad8a030ac60e9c00980c1165e152c3d38a510c722cdc32e84a502221c1442c883b014a081c347416781ce10fc59b415b8026152c3d3806714a2048415540c180ce0b8c00a40a388861462033c0130a961e9c15b8a7a8027019c0608013002a1c24909401380ce03040518013051600540c6854b2302437c384932d01960a1c2c0401381460304033815b02ce2a7c5418709071a04ac35d83c900260ea4548416780ce030418a801482b72cf418a8ac480cf056c2a587a7014629ec5bf8af100ce0ac41ea415b81460d1c2a587a726920f340928a7b070a0ac41ea8acd02ce03f498841458d3a051c080413d814a4eca060c54b0f4e29e40608a1f01662d0c09082b1159503065be854b0f4e29e405180c1168609ac4b28b1e8183158c0ed854b070a019c0f7834705de2bd4060908305ea2c7c9a483cd0d8e051409282370565028e4e38b89027a48d406a923501ba152c3d3815b0146028408881ed0a221a8422541ed95e219545bf86bb07c5028e05180dd0142152c3d3811107c20402051c0a30a2207b20adc16f246a0374a0283b507fe1a6434f815b16ed05be2e5816e87c704441da81ab07c301ec0a382fb082d0f6e06e881304f2035c08981b70a310f56510812115990f4e5b1863914e50f4617b83171ffd0f362a584ea865344d4930832887730bdc74243b7876e0b9c1858d56876f359c18b8fce835706ac8008d7105ee3f620d6c1ad06a238aa1a7d031062e35f2198c313066235b215dc3171fc106c601c935b008635220d5c1ab1f960c2c6a941ab862e0aea08dc1b10356046a0e4c1c9069e066c0c78d08869f0d3c70a43b5a3fe0c8c0894189820e06221d6c3ad076a3b841738ef0876b0c4c1848eda87673eac7ca82e91f3d0c9e09d814b064d0eb67768edd05d23bf212dcd7505ee40120a4c36704b6020c1b389b10a921c340a4927313890e9624784911bdd0cd62e685cb1b3d0b4634582d0858f17a424786850669024634682c301220b1c1a543a188fe1a5c075439fa19a49321cecd5505ce35921cacfdb20060bdc6b942bb9ac60b9c6b842098dc2434a055c2e71b9d0226044820901564ce2107c5f100da07f42df820f0c421dac33a82bb0d9a496214bc4930bd6019414b884a870f0df441287e706950cd619b83350f890dd68b68374866b1f9c19a4205a27e140408841d788f6075c69281991cb1004607c8011040a1f3a1bfc30905d23f620f5c1eb02c1023620d808c86fb106c306437588360df21a5c41b06950cd620d833486b3106c1f5433d8836496a19dc41b22ad0ce620d84088123106c0484337883646220d7c41b035d00462198010866310b4008432b87ca0042190c4a900210c662508010862f10ac008431388520042188c3e30021021e0438010861b109c008430b884a0042184c42300210bde210801085d3107c00842e7883a0042161c42f002105d68818174856b0b0c15a42df8d2a1d6a16cc42906790b4601b83a4834f4adc0d3406580ca0b9a0fac69103e90b2e2e582de858b152c7158047214d0ace24483cd02150aae15982b7153d0a9657a8e6314a9) (ReplayFast.packedGroup 6 0x56c18583171f850116023804506ed0fae346868b209502fe14280be87b30d2c8a493ac84170a1410583d914d50fa616490bc87cb3b7c77782e71df50f8e7d08fa905ce3e5a0d3c1a71fa23f0c1848fde834f069c7fc82e92049069e1738313200d003e0d3800e83ab075400741ad835a003a033c067001d088e111800e879b0f3400742ab8556003a1bdc37b001d0b16162800e83d707ac00743e1969a003a056c0ad001d0f6e939800e82c3058400741e783ce003a0bdc17b001d068e0d1800e825b04b40074315862a003a1eac86f001d0f4621b800e81af035c007405b80b6003a16dc2db001d0b5e16b800e8763101c007402b8056003a1d3c61f001d0e8e980800e872b2b84007426d84da003a15cc2b9001d0e1e8e1800e8703397c00743779c56003a1bad1b5001d0dc68cb800e86cf159400743618af2003a1aac50d001d0d4e285800e86a3144400743458ace003a1a1c709001d0cd62c0800e864f15fc00743258afa003a18ec57b001d0c1e2a5800e85931524007414983e60522084c62b02110ade18e800e83f307e4157c1470221004e009800e8537489c93082a884c74eb48ba80a8845f362c3428d748453123c2f482288433380c8188ffd092e08dc81c41f3801e020c2a4867905c607cc386927283e7003c04182e30cf2470c051c00f0106037408985490146120c29a83da83d3048433841c3801e15242f9921b0aee19c20bfc0cd02010516785819b1af104ee1ab870c826f3d7400741239cf63a141748e8e81ff01d48df409f808648c2040c2eb1a8100763ef8c32801f007404f838101020d9c007813b01fe0d4c0f4817e81ff0b8c00e40e3a4c20402068c62d054d027e35280810e15022e22b82548103022c33c80808117259400e40638d3e04440a28112805303748ff401d801e04ec00a817f003a00a40f981ef00c60204193808a80c700540bf801d001e04ec01481f303de129c1b0838080530b246c282af0101007600e800f0276005418381ef03e600a41b38063013e0e0491a80a106aa0d4495480e2813f0ac491e81c280c700541a1826280530074007813b002a0c1c0f781f3002a0adc0e1809f01a10076007813b002a0c1c0f781f301020adc0e1829b01a1003e0598063001e00a4117835f0039018e007802900c61b7c059870f2701003e014800f06ce04dc059907101421c3c07f8122826f41c407d80f7014204841ad8137037a080c9f3939704310c4689e80cd8096033217fc2e71a050bee1b785d685eb34740cb8d3e85df053c0a689fa80a7094412b80531d110bae35e8ecf03323952114c375066d034e06e80d30e9d02fe05f802314d5074e1aa800303a5048e089822900a2048a114c25b251a08a20e9c2bd03a6187216fc5f707cd0af600190d284b70edc12d42818d02177c1c341a7888e16020b9cd67200a0edc1619015019a44f2014c3b1034e106407b828109d60c940b98028850302cc0be81690caa1c3c1d1851720b50076140801c82d305a405083550a750aae288808304f3037413c42a5828e0bec913428980f604020a2d405028909d6089940501d509ae8a4833a846f000c8b8422381ba4c84144881302260dac069804705b507562a5837706e20b6c0ea40c18182088a113d405020108361139209066d08068138fe105ce402209cc0030c39036e23e8592818b017c098888c815300d40464087810e02a480882e7206102a618982e91ff9021e7f58fc706123f52005cfd91b8211b413a8a6a8007021c00185cd0b96171c2e486170c3200e406d800b048e43e40d58223046e0b74797801b0cfe2bd4a1b90870e1901961528edc80370bbc6b7400b8b9a000c01c80870b96171c2e486170c32165400d8fad1faa40ec7be804300161dac33a80a924560bfc70190cd00c902a604380030b8e006c7d685c92076173401c85cb1faa010c005876b0cea3df430b8ffd00da054413b82aa80cb01946b78faf2326410c8e59028807b0c4469b401b8b6617242e385cb0006021c2e6803904e208043b787870e861dac33a85950c320944915861701420274866820d0526041c3df84850106006c135813880370eec1608197033a19fc6df8e931c8a3f5c01e846d018a02a400d420d857a19fc7ff81511efd0806100820d28a63e52155c28b235a40e2135c2911f5d036e00185cb0c32036c12390f904b7096c7ee40db810e000c30b861901b5080602193130402002c138903a846f3e547cf82f71a7d036e2e680390b9617242d98fdd1f02513402182110ed619d42e490470b8e40fc2e6803903fa16542d98f2f208a17ac31080650b1e381c35182ff209240148a98774810f091412780030b9a172c2e386170c3200e40d882df044631e43b5867504d6186430b85cb0006093c12285cd007208dc04382df0b9206ac0d885c7044631e43b5867505561dc43de82f71c7a036c2a942ab9a923dac7e0888d02a20aac7eb42b380be017473242378b9a000c12785cb036200e412285c70c3216646b4815b1ef2409c63c876b0cea223481492911bfe0bac8fa83010bde4324816415b9fa235a417b8ff8810f06e411b815b0b9a000c01c824f0b9606c430c85c7044631e43b58675010e020a111c2b31fa9021e122824f0006172c30b861904d6186430b8003049e172c12280870622223417791ad0516089c11185ef0602)) (q (ReplayFast.packedGroup 6 0x361c0188ea48057047c01580a501661c32015c3510c82029408982950396013406e811127ca00ac9a783610cf20d441838353028e1a5431781f11756327c663848b110900ae15b802b0d360f5408280b70546443208fc2ab014a044c1d3811f014a1c346c38e4d03363c7208fc3a7014a0d4c1a88111023e07241af831f0c36008434c8147020250cc06f898281831a3416c40b38caa0d440a4835302260304059813b0136049c0a2811f03920f049108184828b0444089831d06c201348d4801301ba0a1c0a68c0f03e21a143178e9e82773c640cd81951c923a8402691a8824b018416340c1822219546c1812501360c741b0800906a204440898d6d17561a343428d7d1b0210ec6af824b027603040b38cf50c5e01340f8412580120aac0898d231a8600241a98351023e065c02680e51a1103060ae80c109b605140928d8700120d4404183531ada2eac1b0831d0222072408f80770636091469c806d058e36042f986950c5e47ac29f86a912da169c0f482d2828b136c004844b0b96051404193550a81059e2318d311ada00242208d4f275a0f643da86790d0a19d46c081c302220a2c15081511a71057626d80c100c200cc004815d011a0024041814506a6066c03081250e5219d408881c9023e3bfc6168245058e3b0c78b81510c5e189414583010bfe0d140f2830710d9057600483510a82112c2e59354818340246af800906a2030430d81488183066c779400982ba002418880c082bb00240ae8d5f1ada0c246be415d82ba0b0c185901082bb40c41868ffc801305740048331069d05762fb81668063065478e40098012057411d8221040208fc87c8f8920960a5c11591cb1d36001c18780690eee1dec88991d1051e13741b384ef2476459427a8e471b8e3d648f880310b661654108910705aa190211fc1e1040305741108feb040238ec94c8e7f288a137487c8f6f1faa0aec8e583cf061e001a100c15d1fd617dc887800904423f5415d83a3053e1902004c15d044200247f5944525323f5410082ba8477331c64685cb047508061aa8201010508860ae8d4f1afa07862e583fd221d05760ae8d4f1af20a3c27d81e10f86072411f41e1851e13d469885bb09f6342427c800709de0d9c5d5916519d243e401d8d3900d21ddc889821105aa1b9c6c1909f03c105761108023051e057416184fb050d0576161902705860a5c14784dd09f213ec27a80071d2200e49ad90f900ba16ec7be830f00d21ddc3bd911323a2084491d815d05aa390c08a9126851f44241478410852f0d541d19109051f16541fe423f81060d54265422185863f52100ce7f1dc606546a741eb83d60c241898e3483d738fc1738e3882f70e7418b830b1f990596011815f8a320c1c1ed415b8caa026c0f140d79abe09c46964075a02a0b0c6b34023804608fc06e80750046012c0f5404980920db41af40bf8d0a4b2a03ac1130046033403a8165028203748cd407f9ffa35647ff815f1ee501d616491fe804701d406b815b066a035c03a807f020e0584022802316da02fc100868b1e5e1d9a05fc2df01ad01fe06b807f241602fa0adc40b02b5035e0d380eb00fe01d406b8dff204a041c948833502c240a40228683052d035e075807f00ea05ec083833502c2035a0bdce09062637ca06bc04507d60a5a03fc07f034e0c94102836702f60884073807f034e17f4154828f00ea035c3a8838915a50c9603f83252456069a14bc02316d901fe03a8139052e05ec11080e700ea17dc2f982a91bce01fc560868520160b9c7f14297864a05ec11080e700ea3f4414783e3052e167c2fb85f30bea3fe41549029205a125c5608767204e093412780391f521ba43d8902b04d24e9a14bc29707c705ec7e88075064a069c915822101ce0fbc3bb91130c0244941248039201e059481382c90ea10c960738110852f01d409c417b82f61c040bd829706260c9487c8f82864b039c0bd920b02210a5e0bd90f91ed905ee03a81a702f6104c7b6417b82f6069c03a82e708263dd20bdc1a700ea104c7bc40bf9be637ec1738dfe80eb01d419a8697017e0b7c0ad4075834e01d40b2c32506ce081203ac33501d6069c03a82c9008a059205fc17b282a0cd41a186790d2a482c1f28297049a02fa14bc24d020e0804123824f0552379c14b83e304fe0eec0218a9915360c647e842978072377c7ab8f2d052e3d52209c5f90271103e7728edb092e373a206c34504aa09644ca9100881717dc09c4409a7360a520bcc2b702f1043674182e71d29006e086801b0cfe03021f6c19d19e10dfe720819d1f550116022808307c20814022808307ee501c34b81cd81420402022c3f707da0c741b08697280e01140e641e386fe078c18982e72025078e7e583091fd901162048101031a078c0228025804a032c16241e3812e0402022c10100e6078c9cd80450059102603981e30825101e1028100839b07341f642e985d23902202c3091cf9100e0cd818f1a190dfe81a837f20010fee7e98ffb1ef61ec470041e387ba078c88a43f98d7603e47ec43eda80e0fb434b81a707ce0adc96d43eda80e1d441f683e7034d0fde15b865087eb0eec7c942e99c7a0ba471b43efa04a37fc8578f7887db1a5c3a8813886471a5c869423f8f820fdc19183f90b2a4c5c0a0415b82b60fb46a582e71ab505e60bc823e87db) (q (ReplayFast.packedGroup 6 0xc5c73c410d821a3a2a08fc31305ce3a1a08bce3719e20bdc71e40ed880a048a06fc38b014a0934127873f008a0f2a06dcd0b0336385a06cc18f19ed035e09d8144819f11dc1b3811100e601dc06d40c783d60ba205fc2ff1a0101d60638075017e0c2c6bf40c7a06e40141868d74817f0c2403a402980520eca059cebb1d7e0b9c75e409f90521a6204dc1ed05ce0c5c68d408988d609cc53540479e720b9c7a04041823629aa01acdaf05ce36d2014c04705ce0c4c7d14027890a082a002c0a1000a02241c0835106aa00a4a228311008200d40f680270776179436f817a81130d441aa8029288a0c440208005041204e4050802702f61ba436581aa810f34cc1858f6880c70d441aa8204805302841a88355080e0d440148112808300141a880410142096427a835506a2101a025c0cd2499011e7cc83091f250106050835106aa51141888005008205a401a8113022207b405881ad01120414119832d288a0c4401383bb0702188c0d583950dd9010600283510082074c00180a102da058c1b981130222013c3aa404186a201041da82ad06a2012c1da4041800a02841aa83510202212412b400586aa0d440dd81b300820ed4002804703a6101a023c35100820ed40dd835506b6101c002835d06a201041da81bb06aa5114104813902f61d4400381c6800b0d440dd8041076a0d5402183950009010e088810100c64a440228698800b0d4402083b503760d54a228047000a0eda020c1b9102500d61ef804128ba0d441aa820507be0734021804101420f7c1ad80348087021c1a882e700820d54102804301421a2c5b683171a3634f41c083bb165a0cac04d8d2d01ae4b3c63c409b810e0d44173804106aa081402180a10d162db41c083171a3634f41dd8b2f02260444058804f0136340c04f871d060a090469a409f86a20b9c0208355040a021c0508111022602c402183df0d162db41c083171a3634f41dd8b2f009e026c0448241153234d41488d61046e0eda04dcb2d01ce01dc101802d13fa058c1e3871c80870d44021408786a20104233804381420022020c35106aa081404381130086118c1a8831705ce0f7c0c6809b0356027c67780410aa613443dd874d016606cc681811702660b5417084751a5902ce67781110226118c0c681bd1a7a01dc29c8115019d027e1a8808707be026c0d5831705ce06e469e83df0202171c04f83230dd205ea04fc3df076d026e043835107be0404021811301be368c1db40878086012e0db8812808f01141db404386a20114189831707be0d540508d7f288a0eda01ac35506a2101c1a882e706aa0014a228172804f009c17383171a79009e69d830b1f25001602e8111251a017418882370012001c00282e7061607b46a88621091e08dc6a887971a6617e412281391a760d0c1dd86550dda06aa002c311046e00240028fc903da351c0138f33072209047448f6904d202fa013c03504e231e4965876f1ed21e1c160824507e900161888237001216f418b84671a36358400283430caa06ac37683bb1a7a0f0c06b8d2d17e2010c41888330f7a1c841f886bb04250016188811300120af409c8b6d02f617742fc92bb24a2036469a81ab1d1207fc35180d70009001e02e8007004e0f1408892910202017401383c50cf203341cf402780ba001c33c8f2f027217dc188801a800f19e402e80470096026c043824f057a04e47d680072576009a04dc04b008e017404d8087810e0cbc1e2409b808e19e402e824f057a3cbc09c800725761a140ee86e920d5011e023804b85960f1402e804b249a19e486640478d16017432a809f01421a2477e83c503e6011c02e8249007209c41978fd304860fec80781070ede36ec13d8743018d011e1bf80470135027e33c824f057a3cbc09f868b0cfe3ebc374904081373eac1bf819723523a3a02ec0a5002900ae0548038802b044408980b300560d4c1a8805d013e0134072830701ba03b404d801481db1a2c5d1867f1aea047c6b7409f86a20d4c01580b300ba04f408880e7029204ac3458ba100720afc6788145029a19fc2df803f04e2051c220824518f235646a48d370ed61dc42f8809f00da45543de84cf066e0ce419d845501d904ae1a8814906a604aa0aec46308ce207c676414d8d121a2c6b541459a7e0fb468e405d86a6017409ec391025f044408982b701ba3a2410f81c52865047e1b0862f03e1017609e8111022602cc015835306a2047c02680e5002a1a2c3448039015201740308e8f08763a1200ac35106a6004c0e58149025e195400a922105ae099c37a86df1d51047e1a880b3029200ac1a9811f028a04ae00983a7025e005208fc11f15ea04ac5c2411f833604443458689023e00e415f8efd015209140a3805f00c23af209ec11102260d44059814900560d4c09e814d0336026c3458039057e02a40a380611dd905360a4809b028b04443458039057e02a40a380611c7904f602680e5056e0374141809b0d161a2401c82dd015201741598e6d048a3a3a059c351022604440588145086a110434f8699068602cc09e802128d20d7c11982a1081a0412054c03518f21db4054414586a6186c34c81f9020104ee08f8e2f0342388208fc19b033e3b3205bc6ed024e07bc3bf40b3a866418c4c1403188760572015c0a506a60d4408f811302220aac02680e50056) (ReplayFast.packedGroup 6 0x27c0398023063a04d402284790b250016005803b0012040404980450d260d0c029829f2642088c09982fb0009002e01d80090202008c049810f00e60c74056813500a61a64242862f27360b12004c0530236040c1a186970c0e00ec0298009010a091c04b824f049a00f401a803f021e12141428027008236f4073808300ca29ac0cb819d02fa012c1dd800b149e273c31180f900220a347ed8fd51ed6083c7e0403f806a002401e824f048e021408183430d2e1a543038679007602f408382a901360a4c05180ab04320eec138827f153a28a401f80110c922a6201ac009007a093c08186970d2a19e401d8035020e026c05180ab0632052c02385bf077609c416087850fba444c921900f1f91011e6fe8493202d00d6004803d049a040c34b803b050a011c138826f0069011e01d848502da29aa01ec24d02061a5c01d8039008e00f4083807f090a0a14535808908ce367a03fc04704e605541738d9e807b1a546ed80a28013040c34b803b0086044c0888009007a02fc03f811904960ab415b8a6b04e200e4053830b05ce34aa05fc11300a6097201ec111022600ec021805308c6020c01e8245010f046403fc1a1032e067405f801919de04ac08b403d80a6118c04181030d2e002401d80430d2a01fc05f8159032e065408c824b010e074401e82250071021e23380871a5608946a8407f80a6118c04181030d2e002408881130076010c00c811f0232092c0b6807e823f014c2318083066606840ce80d702ba094203fc03b02061a5c34a803902c601fa081c03b016f024c12d40ab90c602ac09e891080970f3410b403b876a00ec066911901ba09f201dc15f004601cc156831102420a2c09a83630d32195c05183b1068619e408f80cd07d2014c28c804b02060efc27a91f30592037414f863d238a14fc073814d0a12114c12986c7066600ec09386ed016e15841cc897b0e061d040aa88570612372a01dc03b02ca121c2cd8dc082cb0c246db838f1e8900ee7ad90611b9200ec13f415f826a0ec4171870c820704d40be81030ed104d602983670235047e103804a814f34b418b8f3280831214020409b8146029c7cf809b1f5d029e1d280a71f4d024e04983348183030492c4093814a024a086c24b028103060a783388127014c0af405580a60592007ce95001e3a0c02a80930b960304745830b1d32457c68840c18126015400781e11d05024e02a800f1d063a7416183091a223a2c74c91f301d23aac3738eac80ab003c74180550669003e1ef809302e6118c086800f1a2200dc30d833508763a2c03080c104c602347538e610e52090433a8e6702a20a2c0e1410d81260f7c18b810d24163442060c061026a05ca049c0c1023e024a060ce9d0182363a037c06f0511047e3468e9c812705c408f8e9d020e37340498e8b087a0cd20b8c11f1d3a34440b8803708c6453c8a4834a82e70cd40b883df02e6047c905810c82e710f42238e8b1d3a0e5c3468dcd05b2041c6c741719a220c5c01b82d11d4a0cd41a981731a220f7c74e8101034a05c20b9c43b1d16077c0fa8ea680ab110c72e82ab08823a7421a8e8b1d2a344415a81a100aa39dc0b982c907e60c9c0bd8181844e044a0bdce9522563a94343848b1cc20bb432d4173903e0ffc73085d109161a1c7524171a4c2399a0b6c319014502ae6e980ab1ba105a6344868b1df9018e0d3806302d102b605681a6800b00140b4c30306be00a20b3c4e50025058e20086790d2a1a5c0c580d70012092c1228039007a09c4a2d414d85424bda0a5c2e7091e12446fb413d88020eb434a80a3081e0b9c431413588c608a2099c0dd004a1d3a090c18102e2457a063c0c7075902b6031851880eb08bc0918074814313ec0c240758dbe1bd4687405380c60cd402980050e19018e02980050e1a018c050835100ea0c4412d4053815a0c1c1ca83a705721e9c09a81b703720a54088807900a502b61ae80ac81df0f4c5bd40ad815a008a051c13d0242001418380ef07b6028a077c12107aa00140a58133071a0f241d481850dbe03bc00983651d59052e0a5812107aa0c1c1ed801324ce216c3b093ef1431052e09083d5060e27fc1ed801305fa2cd209ec3350243052c1a1800513822cec0f78a19024204f20a5c14b029a04f656182b7027905360a5839b000a27041a381211432424c589814d05ca0ef20a6c383070a2bb41668a7282970d0c59d4147898a146208dc51900450106142804080cb29ac032811a808306d402040cf8642068a03ec34d04ad0146067835300ba01f402880dd07fd01f62ca821b269609541a6807d030a048488040cf8a3213ec08080cf23fd051623a805d01d62fd44c1400b890a002c01c413fa5b64b8c36d40a7892637aa04dc48f092e37b2032c347067e2902002c0050a820d44050932307c2186c03280eb028e2fea032c00506a2029c38d400b801640ea002c0050045010e04d8064800b0284156835106aa0ed40219445000a04fc0d54005872a1acc1a883b506aa010ca228113000a096c34b8009056e0354744803904e229dc53583f9147d04fe1ca8654827b0ac453940f78226043c1bb826d013a03dc1b582da82670c1c1a183da818f03b40c780c682570b9c676412384ce2c640a58a1e823f3a541898e9c81db048c08f80ed1cf102fe05f8e7b0772341205fc0bf0616)))) (q (q (ReplayFast.packedGroup 6 0x3bbc1bd9260801b000400680071a3e3c2c1688edf019a044c08880b10022001402980a91d6617640f3802300324c540c28e2305160c04019822d011a4c1c7604023800e000468f800d000a014c01180c902d6118c0a480910c363c22011c0011caa00340038d1f1e160b4476f80cd0bb2079c345811300a60974089811101620044175823d021a0bb403d8157237e087c08293d70245003677d8001807200a4000800500ba00340118d2080530014004843d1a39003601d85b500720014155803d0222044c0178031006a10d401481f71a3633ec0ac8d15148a0034410403d800a008c02e403b800200ec01c80051dfe348c7898443087a3b8c77982d9072e365c0838dd4807705a40c94039810a00d400283530dbe03c402b40358002044408980b1002200c40a6800500fa0172018c113000a0aac000802f005210d4088805d06a60f1434c803100f20f32018c009002200140ac807d024639441638e58805f044408980b10002001402e83530022040403781f902ae43cc08283c500ae170437a4001800a111c21d8441001200bc000802b05a23c5c0928ef2805700240028edb024a3b92000c009000a348c68d8d190056349433e82c70b7a123c0d7800104d500be00284470222044c058843b001211041558011029a00bc0188d231a36346468a85bd0d160d2c1ec87e50fc6344c872867506760d640948ceb0032092c67d88071a2d00c600284470222044c0588011029a00bc21d800908820aac1a9805300620b4476d8ebb00c21a2c1a587e30cea0034312884d1c9d00c6002844702260444220843b00620aaa017c005087600242238113022211041558353005600bc018cee31d863bcc018803700da389404680190e52003472b402f8012001402984671db63aec03080a91d5e013c1258ec918da067c72780e51c3900ae69184671a310096328805c802b04440c4811280230d14002830706ea088c07b80cb01aa02940ea811101f6148427582f302120172005c5f100da0832004c0090016001c6b440098022002c0038d750012002c00a80071a0a00ac0128d3f174600140298361063a3474089818f19e201341a6805d03e211e411385c7056e18ac34b864e80570ccc17a8010804b00141a98d050dbe059c6b9402381320f3200ac005002a0294008809501ad00560058009002a00142238113000a186c1258447048a34dc0298149000a111c22081b1007201b46a48111003233c4011877702a209dc14586731add008e2e290e522264c3c19e4015800a014c052810102265014028400b8012021401280230076044c00580150052040200ac00506a6091412580850226044400c80350be207fc03b80bd01ce0184002805326b6023400d872b0e520c0433a9155030e054419c8337022a15642c4845b04be1cf43f080c50939002e01d8025001600240308005002a1104125803926b6091401740158016008c01d8e53033638440428113004a00240308005044e005474882ed005500ee0058e8d004a02140a08009000a00ec01e82c90ec6044a01ec00500a60dc402d8184807702ec180803b04964d6a01dcf790037018400d8004806b38b40cd8ebe805f0014046872b222639ec73280a904c64c4c0628e9108c609a49408e9280530014a0280cf002900960128085005200440a0402980a600940a480278c360012012c00b004e06840128e52804f002c7368025810a044408980190275002e0058023032a066476640238022014c0a48005010a1c6a00dc1310c49002e042800b005e4d6c019810d010a00141a98011032a001471082ed025d0046155800480170214002800b0556014c002871b0291002e0ca8efb010a002c089400da2aa19d42f880c0801706440ca80091c4202f4002835300c20234395911321ca014c026800b00ba050c319940508ea004c08a8c251dba00e427184e10b8a098c0fe833d0a8e162422c800c8017001416a82f105da00e49d882110b8a170c81a84411fb100260038d5900a60444776811304ba06540cd8e85003238f2003c0a5000b001c049807300460c740028135040a13bc29f800b037e02e4004400b8046001c049831d00e60014102813507ce167c1a4800521f2008c1158007012e443c049831d01d200ec02982b709d60b8ca2e80492641001e00281350046014c18380730226044406e80b101aa01ec0168147042900160028007027200443a88f2f0076002c127801b00aa1c3412781390b420d5c9dc81ce801700140038011001600940148093004e03bc06f870c805300ec0214027804a0014003813900221d442fc8f2f0076093405980270f7e3c04776803902a2098413891e2804f1a2c18c8b6c804b0014003813900221d4401d81db1dfd002e01382b9004e002c04b809d0796008c18e80730022001400381390b3e04d402980248017014c00281490076002c0894027800a00ec38680b6804b13ac0658341011d00460028007000604e42cf803b01ba2244242400b810e0442004c0b5021d001e003802300760404049831d012e02740568053004a08740bb81a9074e018a003c0230076040404983ad063a025c02980050292031c07681970052009410e923f02b6078c003804505c6088c0254005800a037401d800902020014049807300460c7404b80ad026a1024004803b020200140568093012e) (ReplayFast.packedGroup 5 0x47470c400f800a0dec0088053030a05240038001002601d40ca800e80271c34005c00700261a941a18005022203f4089830709d60354171805b001605140618647244d004e3528343000e044407e8113000a0c1c06a816f00b6002c95c400d87a20012005c005056e13ac171802480030004011801b0516004c0068011000a014c05281111a3a349469086a11a36123c163800b00d634543a98cfa8003004c0008005005a029442f8180804700043038023000e0602011c013001a00b40158d1d1826008a016c0ff055d00ae3038001000a00ac21a843904e900ae009926100360aa4118805705361774346800d000200140118d151a4a34642dc837d050220842318675005e01a467d40238036004c93082a905360004002843d020e05843a882b70549006e00280a5001a000400281110226347400d807b00b2346c1638d2524365014037401b802207ec088401386f60012006c00506f600c4011808502220004350800d01fa486c15b80f5002604fc02b801b1dea139472c401b8062021408886a1000a006c000800d01fa486c0518009022650140158037005a123c0628ebc803700c40428111001a03f401680230d42054c01a8031010a04443508001001a03f490d8113280a00ac01b8053029200b40118ef51cb23b1400d814f002500d602981490012004400281d9058e3942006c031010a0004016800d006a044400881130162041401d8113280a171c1ee8629007100ee1d785c727ae0a9c13280dd0c9d00d60138030801b000404280310226001400682ab280a00d430d8001010a044401886a10012008c01d862903ae1a14389403b8062021400085c702260f7401cc64b025a193201ac00100620214088802d0022044c0588105006a171c3528315056e0eac86b80d1046900d60298033879a0d7a006c085001a044a018c0850222044c000940500de00b41e6808a805b02140898001000a00b40188353280a038a018c113000a05040758e0d24c217440f3402d8046014c016814900620914175403180a600b40a48001010a044c08880b1002205340118005280a10ec12280090056075c01b81df1ca20664765402d8bf200042e380af010a044c08880b100224bdc14e8299029a01e4011800501461a5c19a82ab08760024018804d005a072c8864031810a0704247836880470214089811101620004008800500a64c540118353030a08b4042800102260374017c113004650140028353022202c40089315003200bc0fc81f5020100be0088053030a0ebc014c2a706de04da011c00506f604440898077001b0014a0292b88003001400080071a3e003402f80611d82)) (q (ReplayFast.packedGroup 4 0xadc06980070222044c058801100064c5400081790ca236040ca8e9e8013001c088811301620044001931500a6001430d814903ae4bdc128810500f600242f08001056e042c744829f0d0a01c2001c00702260444008800500a603f400783af001600341a980130032005c0c182cf0652008c0018613045a4f642eb825106de03cc74483d705f1004e005800f000e04441c985d6801b0034005800f000e04440298393002a0ab4041400d8bae003a005c00f000e044407e8113000a004c00d822d27b2175c132800b08ea022c01085c70c9e003423f92b88017002c0098005269e0e1a00dc007022203f41e640138026003c003811101fa044c00283530036008c00e80050c36091401d401d800e044407e801d0009008e003811101fa00140c0801d879a017200dc3af21e243cc0ba83790471004e00381130222006400783af063e00a2007c0530026003c0058007022203f400e803300350036005800c803b014c1e683028037014c0a4800700020044002801b06a610ec0c2800903ae00740ca81251cd5007667f86850245006e00a80808027009c007c00b000e044407e8113000a014c00786990d3a004c04182ab0741004e0c0811307ba04440008011000a014c13a804b06a60d8418e80a100ce489c2d086cb003a100c29f82ef0992) (q (ReplayFast.packedGroup 3 0x260038003000a0ae41fb805d070d001e13c80048007001413c80050002000c3498695014a0004002830700b600b40888141020205fc02e83ff079a16542cb80fd0ced000e0008005060e016c0168093004e060434f40018016001c088811301620044001810500f600240a080050302017415583c50d32000406e80710215002e0038111022602c40088003020a01ec0048141000a060402e82ab262a4bdc000847b001a0bb412a40098016001c08880110006178400f8053074e050c00583570011003606d819501b1002e0038111022602c40088003020a014c00580f50105002e002861b0022000c000805301c2) (ReplayFast.packedGroup 1 0x1000a000c0038009079a026408880fd0ce5001e003800307ed002600480d5000e0004002830700b600b402e80a50185)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33320 : (runProg 6 (evenMask 217) (s33320,get4 s33320 0) p33320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h63 h64 h72 h78 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R Z7773 u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7146 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4116 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R Z5513 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),Z6533,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2846,Z7359,Z2846,Z2846⟩⟩,⟨⟨Z340,Z4492,Z340,Z340⟩,⟨Z1360,(R (R Z5661 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2235,Z6769,Z2235,Z2235⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7464 u80 80) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,Z4968,Z559,Z559⟩,⟨Z1500,(R Z5843 u106 106),Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u104 104),Z6874,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3528,(R (R Z7611 u64 64) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3793,Z7794,(R u65 Z26 65)⟩,⟨Z936,(R (R Z5301 u62 62) u126 126),Z936,Z936⟩,⟨Z1822,(R Z6313 u80 80),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R (R Z7194 u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4232,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1193,Z5537,Z1193,Z1193⟩,⟨Z2031,Z6588,Z2031,Z2031⟩,⟨Z2893,Z7389,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),(R Z4558 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5708,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z6787 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R (R Z7485 u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z582,(R (R Z4989 u62 62) u126 126),Z582,Z582⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5997 u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2512 113),Z6950,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3594,(R Z7698 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7812 u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),Z5443,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1858,Z6364,Z1858,Z1858⟩,⟨Z2763,(R Z7266 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z266,(R (R Z4364 u62 62) u126 126),Z266,Z266⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R Z5562 u103 103),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u45 Z2089 45),(R Z6645 u44 44),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7416 u44 44) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4624 u103 103) u106 106),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1425,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1425,Z1425⟩,⟨Z2329,(R Z6832 u44 44),Z2329,Z2329⟩,⟨Z3373,Z7534,Z3373,Z3373⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5034 u62 62) u103 103) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1645,Z6080,Z1645,Z1645⟩,⟨(R u49 Z2530 49),(R Z7013 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,(R Z7733 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,Z7834,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z5469,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z6428,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2801 63),(R Z7319 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z290 78),Z4424,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1327,(R Z5609 u103 103),Z1327,Z1327⟩,⟨Z2204,Z6704,Z2204,Z2204⟩,⟨(R Z3049 u124 124),(R Z7447 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z539,(R (R Z4714 u62 62) u126 126),Z539,Z539⟩,⟨(R u29 Z1471 29),(R Z5791 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2397 45),Z6852,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3465,(R Z7565 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z748,Z5229,Z748,Z748⟩,⟨Z1723,Z6164,Z1723,Z1723⟩,⟨(R u49 Z2577 49),Z7091,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3688,(R Z7749 u44 44),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R Z7777 u44 44),(R u1 Z11 1)⟩,⟨Z883,Z5268,Z883,Z883⟩,⟨Z1789,(R Z6264 u104 104),Z1789,Z1789⟩,⟨(R u60 Z2642 60),(R Z7152 u44 44),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4204,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1147 u88 88),Z5522,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R Z6544 u44 44),Z1975,Z1975⟩,⟨(R u24 Z2853 24),Z7365,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4516,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1370,(R (R Z5670 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2241,Z6774,Z2241,Z2241⟩,⟨Z3310,(R (R Z7468 u44 44) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z563,(R Z4972 u106 106),Z563,Z563⟩,⟨(R u93 Z1527 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6879,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3550,Z7618,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R (R Z7799 u44 44) u104 104),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),Z5420,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,(R (R Z6321 u44 44) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z7200 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,(R (R Z4247 u62 62) u126 126),Z194,Z194⟩,⟨(R Z1197 u88 88),(R Z5543 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2036,(R (R Z6604 u44 44) u104 104),Z2036,Z2036⟩,⟨(R u113 Z2927 113),Z7395,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z474,Z4568,Z474,Z474⟩,⟨Z1408,(R (R Z5715 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z7491,Z3351,Z3351⟩⟩,⟨⟨Z593,Z5002,Z593,Z593⟩,⟨(R u93 Z1580 93),Z6008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z6984 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R (R Z7705 u44 44) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R (R Z7817 u64 64) u104 104),(R u65 Z64 65)⟩,⟨(R u84 Z1029 84),(R (R Z5452 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1865 u104 104),(R Z6376 u44 44),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2776,Z7284,Z2776,Z2776⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4376,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1281 93),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u106 106),Z6660,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7434 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z517,(R (R (R Z4644 u62 62) u103 103) u126 126),Z517,Z517⟩,⟨(R Z1434 u20 20),(R (R Z5745 u62 62) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2357 109),(R Z6840 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3386,(R Z7540 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5049 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6096,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z7024,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3649,Z7737,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4078,(R Z7839 u64 64),(R u1 Z102 1)⟩,⟨Z1095,Z5477,Z1095,Z1095⟩,⟨Z1937,Z6444,Z1937,Z1937⟩,⟨Z2817,Z7343,Z2817,Z2817⟩⟩,⟨⟨Z314,Z4434,Z314,Z314⟩,⟨Z1336,Z5619,Z1336,Z1336⟩,⟨(R Z2211 u44 44),Z6726,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7451 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z544,Z4924,Z544,Z544⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5805 u62 62) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2421 109),(R (R Z6856 u44 44) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3472,Z7588,Z3472,Z3472⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5238,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1730,Z6184,Z1730,Z1730⟩,⟨(R u49 Z2587 49),Z7118,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3707,(R (R Z7753 u44 44) u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7782,(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z5281,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1812 u103 103),Z6280,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u84 Z2661 84),(R Z7180 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4212,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u24 Z1155 24),Z5526,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1984,Z6560,Z1984,Z1984⟩,⟨Z2867,(R Z7372 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4532,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1381,(R Z5683 u103 103),Z1381,Z1381⟩,⟨Z2286,(R Z6778 u64 64),Z2286,Z2286⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7473 u44 44) u64 64) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z567,Z4979,Z567,Z567⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5968,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2500 49),(R Z6932 u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3574,(R Z7631 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R Z7803 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z969 84),Z5426,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1842 u44 44),(R Z6336 u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2720 113),(R Z7241 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),(R (R Z5549 u62 62) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2044,(R Z6616 u104 104),Z2044,Z2044⟩,⟨Z2942,(R (R Z7403 u80 80) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z481 u14 14),(R Z4592 u103 103),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1412,Z5721,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6801,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z7517,Z3357,Z3357⟩⟩,⟨⟨Z600,Z5008,Z600,Z600⟩,⟨(R u93 Z1591 93),Z6024,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6998,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3619,(R Z7709 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R Z7825 u44 44),(R u65 Z68 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5458,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1870 u104 104),Z6392,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2784 u126 126),(R Z7298 u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z281 78),Z4384,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1293 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6676,Z2156,Z2156⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7439 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z525,(R Z4659 u106 106),Z525,Z525⟩,⟨(R u84 Z1444 84),(R (R Z5759 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2383 45),Z6844,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3424,(R Z7544 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5212,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6116,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7073 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,(R (R Z7741 u44 44) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u103 103),Z7846,(R u65 Z116 65)⟩,⟨(R u24 Z1108 24),(R Z5484 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1946,(R Z6504 u104 104),Z1946,Z1946⟩,⟨(R Z2836 u103 103),Z7348,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4444 u106 106),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1349,(R (R Z5641 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2218,(R Z6756 u104 104),Z2218,Z2218⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7455 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z548,(R Z4929 u103 103),Z548,Z548⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5821 u62 62) u103 103) u106 106) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6860 u104 104),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3495,Z7594,Z3495,Z3495⟩⟩,⟨⟨Z784,Z5247,Z784,Z784⟩,⟨Z1737,(R Z6204 u104 104),Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R Z7129 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3713,Z7761,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,Z7788,(R u65 Z22 65)⟩,⟨(R u84 Z923 84),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1817 u103 103),(R Z6296 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2670 84),Z7185,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4226 u106 106),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1186,Z5533,Z1186,Z1186⟩,⟨Z1998,(R Z6573 u44 44),Z1998,Z1998⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7382 u44 44) u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4547 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,Z5694,Z1385,Z1385⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6783 u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3318,(R Z7480 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z573,(R Z4984 u106 106),Z573,Z573⟩,⟨(R u29 Z1556 29),Z5989,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6943 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,Z7691,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R Z7808 u104 104),(R u1 Z40 1)⟩,⟨Z980,Z5433,Z980,Z980⟩,⟨Z1848,(R (R Z6345 u64 64) u80 80),Z1848,Z1848⟩,⟨Z2750,Z7251,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z4346,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z5557 u62 62) u126 126),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R Z2053 u8 8),(R Z6632 u44 44),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2956,(R Z7409 u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u78 Z491 78),Z4608,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1417 60),(R Z5728 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),Z6813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3365,Z7526,Z3365,Z3365⟩⟩,⟨⟨Z607,(R Z5022 u106 106),Z607,Z607⟩,⟨(R u24 Z1620 24),Z6052,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2525 49),(R (R Z7009 u44 44) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3635,Z7720,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R Z7830 u44 44),Z88⟩,⟨(R (R u84 Z1041 84) u88 88),Z5464,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u45 Z1880 45),Z6412,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u63 Z2789 63),(R Z7303 u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4413 u62 62) u126 126),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1316,Z5589,Z1316,Z1316⟩,⟨(R Z2160 u44 44),(R Z6688 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 Z3018 63),(R (R Z7443 u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z533,(R (R Z4687 u62 62) u126 126),Z533,Z533⟩,⟨Z1451,Z5774,Z1451,Z1451⟩,⟨(R u45 Z2393 45),(R Z6848 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3437,Z7552,Z3437,Z3437⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5223,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6140 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7080 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3677,(R Z7745 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R Z7850 u64 64),(R u65 Z126 65)⟩,⟨Z1128,Z5495,Z1128,Z1128⟩,⟨Z1960,Z6520,Z1960,Z1960⟩,⟨Z2840,Z7353,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4464 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1356,Z5654,Z1356,Z1356⟩,⟨Z2223,(R Z6763 u64 64),Z2223,Z2223⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7460 u64 64) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z555,Z4957,Z555,Z555⟩,⟨(R u93 Z1493 93),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R Z6864 u44 44),Z2467,Z2467⟩,⟨Z3501,(R (R Z7605 u44 44) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5254,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1760 u106 106),Z6224,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),Z7134,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3721,(R (R Z7769 u44 44) u104 104),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7774 u104 104),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5262,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z6252,Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R Z7147 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z139,Z4198,Z139,Z139⟩,⟨(R Z1143 u88 88),Z5515,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),Z6536,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u24 Z2847 24),(R Z7361 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z343,(R (R Z4506 u62 62) u126 126),Z343,Z343⟩,⟨Z1363,Z5666,Z1363,Z1363⟩,⟨Z2236,Z6770,Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7465 u80 80) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z560,Z4969,Z560,Z560⟩,⟨(R u29 Z1501 29),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6875,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3545,(R Z7612 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3794,(R Z7796 u64 64),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R (R Z5305 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1824,(R Z6316 u80 80),Z1824,Z1824⟩,⟨(R u49 Z2687 49),(R (R Z7195 u44 44) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z185 72),Z4234,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,Z5538,Z1194,Z1194⟩,⟨Z2032,Z6592,Z2032,Z2032⟩,⟨(R u49 Z2895 49),Z7390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4560 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1396,(R Z5709 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z6788 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R Z7486 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z588 u44 44),Z4991,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1567 29),(R Z6000 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z6951 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,Z7699,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7813 u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z1023 84),Z5444,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1859,Z6368,Z1859,Z1859⟩,⟨Z2764,(R Z7267 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4372,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1254,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R Z6648 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7418 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4628 u103 103),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1426 60),Z5739,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z6834,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,Z7535,Z3375,Z3375⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5040 u62 62) u106 106) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6084,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z7017 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,(R Z7734 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4056,Z7835,(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,⟨Z2803,Z7323,Z2803,Z2803⟩⟩,⟨⟨(R u78 Z291 78),Z4430,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1329,Z5613,Z1329,Z1329⟩,⟨Z2207,(R Z6708 u64 64),Z2207,Z2207⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7448 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z541,(R (R Z4715 u62 62) u126 126),Z541,Z541⟩,⟨(R u29 Z1473 29),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6853,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3467,Z7578,Z3467,Z3467⟩⟩,⟨⟨Z750,Z5231,Z750,Z750⟩,⟨Z1725,(R Z6168 u64 64),Z1725,Z1725⟩,⟨(R u49 Z2578 49),Z7097,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,(R Z7750 u44 44),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7778 u44 44),(R u1 Z12 1)⟩,⟨(R Z904 u20 20),Z5272,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1791,(R Z6268 u44 44),Z1791,Z1791⟩,⟨(R u60 Z2645 60),(R Z7154 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z163 u8 8),Z4206,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1148,Z5523,Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z6548,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u24 Z2856 24),(R Z7369 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4520,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1374,Z5674,Z1374,Z1374⟩,⟨Z2273,Z6775,Z2273,Z2273⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7469 u44 44) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z564,Z4973,Z564,Z564⟩,⟨(R u93 Z1528 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),(R Z6880 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3555,Z7625,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R (R Z7800 u44 44) u104 104),(R u65 Z32 65)⟩,⟨Z962,Z5421,Z962,Z962⟩,⟨Z1831,(R Z6328 u80 80),Z1831,Z1831⟩,⟨(R u113 Z2713 113),(R Z7207 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4248 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),(R Z5544 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2038,(R Z6608 u104 104),Z2038,Z2038⟩,⟨(R u113 Z2928 113),(R Z7396 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,Z4576,Z475,Z475⟩,⟨Z1409,(R Z5717 u103 103),Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),Z6796,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,(R Z7493 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z594,Z5003,Z594,Z594⟩,⟨(R u93 Z1581 93),Z6012,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6987,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,(R Z7706 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7818 u44 44),(R u65 Z65 65)⟩,⟨(R u84 Z1030 84),Z5454,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1866 u104 104),Z6380,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2781 u126 126),Z7285,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4378,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u93 Z1286 93),Z5573,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,Z6664,Z2144,Z2144⟩,⟨(R u60 Z3002 60),(R Z7435 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z518,(R Z4651 u106 106),Z518,Z518⟩,⟨Z1440,(R (R Z5748 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6841 u44 44),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3413,(R Z7541 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z5052 u62 62) u126 126),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6100 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z7029,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3651,Z7738,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,Z7843,(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),(R (R Z5479 u62 62) u126 126),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1940,(R Z6448 u64 64),Z1940,Z1940⟩,⟨Z2820,Z7344,Z2820,Z2820⟩⟩,⟨⟨Z315,(R Z4438 u103 103),Z315,Z315⟩,⟨Z1337,(R (R Z5623 u62 62) u126 126),Z1337,Z1337⟩,⟨(R Z2212 u44 44),(R Z6749 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3061 60),(R (R Z7452 u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z545,Z4926,Z545,Z545⟩,⟨(R u93 Z1484 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6857 u104 104),Z2435,Z2435⟩,⟨Z3488,(R Z7589 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5240 u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1733,Z6192,Z1733,Z1733⟩,⟨(R u49 Z2588 49),Z7119,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,Z7754,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7784,(R u65 Z19 65)⟩,⟨Z908,(R (R Z5283 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1813 u103 103),Z6284,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u84 Z2664 84),(R Z7181 u44 44),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4216,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u24 Z1158 24),Z5528,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1987,Z6564,Z1987,Z1987⟩,⟨Z2868,(R Z7373 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4534,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1382,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6779 u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7474 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4980,Z568,Z568⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5976,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2505 49),(R Z6936 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7688,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R Z7804 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),Z5427,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1844 u44 44),(R Z6340 u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2734,Z7243,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z4326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1205 24),(R Z5551 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2047,(R Z6620 u104 104),Z2047,Z2047⟩,⟨Z2946,(R (R Z7404 u44 44) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z483,(R Z4595 u106 106),Z483,Z483⟩,⟨Z1413,(R (R Z5723 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6808,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z7522,Z3359,Z3359⟩⟩,⟨⟨Z601,(R (R Z5010 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 Z1593 93),(R Z6028 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z7001 u104 104),Z2522,Z2522⟩,⟨Z3620,(R (R Z7711 u64 64) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R (R Z7826 u44 44) u64 64),(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5459,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1871,Z6396,Z1871,Z1871⟩,⟨(R Z2785 u126 126),(R (R Z7299 u80 80) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z282 78),Z4400,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1299 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2157 u44 44),Z6680,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7440 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z528,(R (R (R Z4666 u62 62) u106 106) u126 126),Z528,Z528⟩,⟨Z1445,(R Z5764 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2384 45),Z6845,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,(R (R Z7545 u64 64) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5213,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7074 u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R Z7742 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4095 u106 106),(R Z7847 u64 64),(R u65 Z117 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,(R Z6508 u44 44),Z1948,Z1948⟩,⟨(R (R Z2837 u103 103) u127 127),Z7349,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z324 u8 8),Z4448,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1353,(R (R Z5645 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2219,(R Z6757 u44 44),Z2219,Z2219⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7456 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z550,(R Z4930 u106 106),Z550,Z550⟩,⟨(R u93 Z1489 93),(R Z5824 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2459 u64 64),(R Z6861 u104 104),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3496,(R Z7597 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z787,Z5249,Z787,Z787⟩,⟨Z1750,Z6212,Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R Z7130 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3716,(R Z7762 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z7789,(R u65 Z23 65)⟩,⟨(R u84 Z924 84),(R Z5294 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,(R Z6300 u80 80),Z1818,Z1818⟩,⟨(R u84 Z2673 84),(R Z7187 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4227 u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1190,(R Z5534 u103 103),Z1190,Z1190⟩,⟨Z1999,(R Z6576 u44 44),Z1999,Z1999⟩,⟨(R (R Z2890 u88 88) u104 104),Z7383,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4548 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5696 u62 62) u126 126),Z1389,Z1389⟩,⟨(R Z2293 u124 124),(R Z6784 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,(R Z7481 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z576,Z4985,Z576,Z576⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5992,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2509 113),(R Z6944 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3586,Z7692,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7809 u104 104),(R u1 Z41 1)⟩,⟨Z988,Z5434,Z988,Z988⟩,⟨Z1852,(R (R Z6348 u64 64) u80 80),Z1852,Z1852⟩,⟨Z2753,Z7252,Z2753,Z2753⟩⟩,⟨⟨(R Z244 u77 77),Z4354,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R (R Z5559 u103 103) u106 106),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R Z2055 u8 8),(R Z6636 u44 44),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z2962 60),(R Z7413 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4614 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1419,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z6829,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3366,(R Z7530 u64 64),Z3366,Z3366⟩⟩,⟨⟨Z611,(R (R Z5027 u62 62) u126 126),Z611,Z611⟩,⟨(R u24 Z1623 24),Z6064,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2526 49),(R Z7010 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3637,Z7723,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R (R Z7831 u44 44) u64 64),(R u1 Z89 1)⟩,⟨Z1042,(R Z5465 u103 103),Z1042,Z1042⟩,⟨(R u45 Z1886 45),Z6416,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u63 Z2792 63),(R Z7305 u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z4414 u62 62) u126 126),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1321,(R (R Z5596 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2162 u44 44),Z6692,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7444 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z534,(R (R Z4688 u62 62) u126 126),Z534,Z534⟩,⟨(R u84 Z1453 84),(R (R Z5777 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6849 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3460,Z7554,Z3460,Z3460⟩⟩,⟨⟨Z724,Z5224,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z7086,Z2574,Z2574⟩,⟨Z3680,(R Z7746 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R Z7851 u64 64),(R u65 Z127 65)⟩,⟨Z1131,(R (R Z5497 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1967,Z6524,Z1967,Z1967⟩,⟨Z2841,(R Z7354 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z331 72),Z4476,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1357,(R Z5655 u103 103),Z1357,Z1357⟩,⟨Z2224,(R Z6764 u80 80),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7461 u44 44) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z556,(R (R Z4964 u62 62) u126 126),Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R (R Z5833 u62 62) u103 103) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,(R Z6866 u44 44),Z2473,Z2473⟩,⟨Z3503,(R Z7606 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z5256 u62 62) u126 126),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1761,Z6228,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z7138 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,(R Z7770 u104 104),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R (R Z7775 u64 64) u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5264,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z6256,Z1772,Z1772⟩,⟨(R u113 Z2617 113),(R Z7148 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z141,Z4200,Z141,Z141⟩,⟨(R Z1144 u88 88),(R (R Z5519 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6540 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u24 Z2850 24),(R Z7362 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4507 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,Z5667,Z1368,Z1368⟩,⟨Z2237,(R Z6771 u104 104),Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7466 u80 80) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z561,Z4970,Z561,Z561⟩,⟨(R u29 Z1502 29),(R (R (R Z5848 u62 62) u106 106) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6876,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3546,(R Z7614 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R (R Z7797 u44 44) u104 104),(R u65 Z28 65)⟩,⟨(R Z958 u20 20),(R (R Z5308 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1825,(R (R Z6317 u80 80) u104 104),Z1825,Z1825⟩,⟨(R u49 Z2688 49),(R Z7197 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z4245 u62 62) u126 126),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1195 u88 88),(R (R Z5540 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2033,Z6596,Z2033,Z2033⟩,⟨(R Z2916 u61 61),(R Z7391 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z459,(R Z4563 u106 106),Z459,Z459⟩,⟨Z1406,Z5712,Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z6789 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R (R Z7487 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z589 u44 44),Z4992,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6001 u44 44),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2514 113),(R Z6952 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,Z7700,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R (R Z7814 u64 64) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z1024 84),Z5445,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1860,(R Z6369 u104 104),Z1860,Z1860⟩,⟨Z2772,(R Z7268 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z270 u8 8),Z4374,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5566 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R Z6652 u44 44) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7419 u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z512,(R Z4636 u103 103),Z512,Z512⟩,⟨(R u60 Z1429 60),(R (R Z5741 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6835,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3382,Z7536,Z3382,Z3382⟩⟩,⟨⟨(R Z617 u80 80),Z5043,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1654 u88 88),Z6088,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),(R Z7020 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,Z7735,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4065,(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R Z5474 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,Z6436,Z1925,Z1925⟩,⟨(R u63 Z2807 63),(R Z7324 u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z293 78),Z4431,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1331,(R (R Z5615 u62 62) u126 126),Z1331,Z1331⟩,⟨Z2209,(R Z6712 u64 64),Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R Z7449 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z542,(R (R Z4716 u62 62) u126 126),Z542,Z542⟩,⟨(R u29 Z1475 29),(R Z5796 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),Z6854,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3469,(R Z7580 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z767,(R (R Z5233 u62 62) u126 126),Z767,Z767⟩,⟨Z1727,Z6172,Z1727,Z1727⟩,⟨(R u49 Z2579 49),(R Z7099 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3690,(R Z7751 u44 44),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R Z7780 u44 44),(R u1 Z13 1)⟩,⟨(R Z905 u20 20),(R (R Z5275 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1799,Z6272,Z1799,Z1799⟩,⟨(R Z2651 u20 20),Z7165,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4208,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1149 24),(R Z5524 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1978,Z6552,Z1978,Z1978⟩,⟨(R u24 Z2859 24),(R (R Z7370 u44 44) u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4524 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1377,(R (R Z5678 u62 62) u126 126),Z1377,Z1377⟩,⟨Z2275,Z6776,Z2275,Z2275⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7471 u44 44) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z565,Z4975,Z565,Z565⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5956,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2494 49),(R Z6882 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3564,(R Z7626 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R (R Z7801 u44 44) u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z967 84),(R Z5424 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R Z6332 u80 80),Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R Z7219 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4314,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1199 u88 88),Z5546,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,(R Z6612 u104 104),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R Z7397 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z479,(R (R Z4583 u62 62) u126 126),Z479,Z479⟩,⟨Z1410,(R Z5718 u106 106),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6797,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R Z7494 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z595,(R Z5004 u103 103),Z595,Z595⟩,⟨(R u93 Z1582 93),Z6016,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R Z6994 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,(R Z7707 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7819 u44 44),(R u65 Z66 65)⟩,⟨(R u84 Z1031 84),Z5455,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1867 u104 104),Z6384,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2782 u126 126),(R Z7286 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z276 72),Z4380,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,Z6668,Z2145,Z2145⟩,⟨(R u60 Z3003 60),(R (R Z7436 u80 80) u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z519,(R Z4652 u106 106),Z519,Z519⟩,⟨(R u84 Z1441 84),Z5756,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6842,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3417,(R Z7542 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z715 78),Z5210,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6108,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z7067 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3652,Z7739,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,Z7844,(R u1 Z104 1)⟩,⟨(R u24 Z1106 24),(R (R Z5481 u103 103) u106 106),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1943,Z6496,Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7345 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z320,(R Z4440 u103 103),Z320,Z320⟩,⟨Z1347,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1347,Z1347⟩,⟨(R Z2214 u44 44),Z6754,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z3067 60),(R (R Z7453 u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z546,Z4927,Z546,Z546⟩,⟨(R u93 Z1485 93),(R (R Z5812 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2450,(R Z6858 u104 104),Z2450,Z2450⟩,⟨Z3489,(R Z7590 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5241,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1735,Z6196,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R Z7120 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3710,Z7756,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7786 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z920 84),(R (R Z5285 u103 103) u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1814 u103 103),Z6288,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,Z7183,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z172 72),Z4220,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1161,(R (R Z5530 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1989,(R Z6568 u64 64),Z1989,Z1989⟩,⟨Z2871,(R (R Z7376 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z406,Z4538,Z406,Z406⟩,⟨Z1383,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1383,Z1383⟩,⟨(R Z2290 u106 106),(R Z6780 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7477 u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z570,Z4981,Z570,Z570⟩,⟨(R u29 Z1554 29),Z5980,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R Z6938 u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,(R Z7689 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R Z7805 u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z972 84),(R (R Z5429 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1846,(R Z6341 u80 80),Z1846,Z1846⟩,⟨Z2737,Z7248,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z227 65),Z4330,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1210 24),(R Z5552 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2051,(R Z6624 u104 104),Z2051,Z2051⟩,⟨(R u60 Z2949 60),(R Z7406 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4596 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1414,(R (R Z5725 u103 103) u106 106),Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3361,(R Z7523 u104 104),Z3361,Z3361⟩⟩,⟨⟨Z605,Z5016,Z605,Z605⟩,⟨Z1606,(R Z6044 u80 80),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z7004,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3632,(R Z7715 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7828 u44 44),(R u65 Z70 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5460,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u45 Z1873 45),(R Z6400 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2786 u126 126),(R (R Z7300 u44 44) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4406,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨(R Z2158 u44 44),Z6681,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3009 60),(R Z7441 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z530,(R (R (R Z4667 u62 62) u106 106) u126 126),Z530,Z530⟩,⟨(R u84 Z1447 84),(R (R (R Z5766 u62 62) u103 103) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6846,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3432,(R Z7547 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5216,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7077 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3674,(R Z7743 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R Z7848 u64 64),(R u65 Z118 65)⟩,⟨Z1114,(R Z5490 u106 106),Z1114,Z1114⟩,⟨Z1956,Z6512,Z1956,Z1956⟩,⟨(R (R Z2838 u103 103) u127 127),Z7351,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4462 u62 62) u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1354,(R (R Z5648 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2220,Z6759,Z2220,Z2220⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z7457 u80 80),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z551,Z4931,Z551,Z551⟩,⟨(R u93 Z1490 93),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6862 u64 64) u104 104),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3498,(R Z7598 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z796,(R Z5250 u103 103),Z796,Z796⟩,⟨Z1754,Z6216,Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z7132,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3718,Z7764,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7790 u64 64),(R u65 Z24 65)⟩,⟨(R u84 Z925 84),(R (R (R Z5296 u62 62) u106 106) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1819,(R Z6309 u80 80),Z1819,Z1819⟩,⟨(R Z2675 u124 124),(R Z7192 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R Z4228 u106 106),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1191,(R Z5535 u106 106),Z1191,Z1191⟩,⟨Z2001,Z6580,Z2001,Z2001⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7387 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4554,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R (R Z5700 u62 62) u126 126),Z1391,Z1391⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6785 u80 80) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3320,(R (R Z7482 u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z577,Z4986,Z577,Z577⟩,⟨(R u29 Z1564 29),Z5993,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6948,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,Z7694,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R Z7810 u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z5437,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,Z6352,Z1853,Z1853⟩,⟨(R Z2755 u62 62),(R Z7257 u104 104),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z247,(R (R Z4362 u62 62) u126 126),Z247,Z247⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5560 u103 103),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R Z2056 u8 8),(R Z6640 u44 44),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7414 u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4615 u62 62) u126 126),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u60 Z1420 60),(R Z5732 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),Z6830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3368,(R Z7531 u104 104),Z3368,Z3368⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5029 u103 103) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1629 u64 64),Z6068,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2528 49),(R Z7011 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,Z7725,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R (R Z7832 u44 44) u64 64),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5467,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z6420 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2795 63),(R (R Z7306 u64 64) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4415 u62 62) u126 126),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1322,Z5598,Z1322,Z1322⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7445 u80 80) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z536,(R (R Z4703 u62 62) u126 126),Z536,Z536⟩,⟨(R u84 Z1456 84),(R (R Z5781 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2395 45),Z6850,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,Z7559,Z3462,Z3462⟩⟩,⟨⟨Z729,(R Z5227 u103 103),Z729,Z729⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z7087 u104 104),Z2575,Z2575⟩,⟨Z3682,(R (R Z7747 u64 64) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4114 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z5501 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1968,Z6528,Z1968,Z1968⟩,⟨Z2843,Z7356,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z332 72),(R Z4488 u106 106),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1358,(R Z5656 u106 106),Z1358,Z1358⟩,⟨Z2225,Z6766,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7462 u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z557,Z4966,Z557,Z557⟩,⟨(R u93 Z1497 93),(R Z5839 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6869,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3505,(R Z7607 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5259,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),(R Z6236 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2613 113),Z7140,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,(R Z7771 u104 104),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R Z7776 u44 44),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5266 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1788,Z6260,Z1788,Z1788⟩,⟨Z2628,(R (R Z7151 u64 64) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z150,Z4202,Z150,Z150⟩,⟨(R Z1145 u88 88),Z5521,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6541 u44 44),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2852,Z7364,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4508 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1369,Z5668,Z1369,Z1369⟩,⟨Z2238,(R Z6772 u44 44),Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7467 u64 64) u80 80) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z562,(R Z4971 u103 103),Z562,Z562⟩,⟨(R u29 Z1505 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R Z6877 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3547,(R Z7616 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R (R Z7798 u44 44) u104 104),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),Z5419,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1828,(R (R Z6320 u80 80) u104 104),Z1828,Z1828⟩,⟨(R Z2705 u61 61),(R Z7198 u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4246 u62 62) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1196 u88 88),Z5542,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2035,(R Z6600 u64 64),Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R Z7394 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z469,(R Z4564 u106 106),Z469,Z469⟩,⟨Z1407,Z5713,Z1407,Z1407⟩,⟨(R u45 Z2305 45),(R Z6791 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R (R Z7488 u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5000 u62 62) u126 126),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6004 u44 44),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z6982,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z7701,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R (R Z7816 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z1025 84),(R Z5446 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1864,(R Z6372 u104 104),Z1864,Z1864⟩,⟨Z2773,Z7278,Z2773,Z2773⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4375,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1278,(R Z5568 u106 106),Z1278,Z1278⟩,⟨(R u109 Z2128 109),Z6656,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R Z7421 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z513,(R (R (R Z4643 u62 62) u103 103) u126 126),Z513,Z513⟩,⟨(R u60 Z1432 60),Z5743,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z6839,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R (R Z7539 u44 44) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5045 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1655 u80 80),Z6092,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z7022,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,Z7736,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4068,Z7838,(R u1 Z101 1)⟩,⟨Z1091,Z5475,Z1091,Z1091⟩,⟨Z1936,Z6440,Z1936,Z1936⟩,⟨Z2810,(R Z7331 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z300,Z4432,Z300,Z300⟩,⟨Z1333,(R Z5618 u106 106),Z1333,Z1333⟩,⟨(R Z2210 u44 44),(R Z6723 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3054 60),(R Z7450 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z543,Z4923,Z543,Z543⟩,⟨(R u29 Z1477 29),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R Z6855 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3471,(R Z7581 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5236,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1729,Z6180,Z1729,Z1729⟩,⟨(R u49 Z2586 49),(R Z7100 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,(R Z7752 u44 44),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R (R Z7781 u44 44) u64 64),(R u1 Z16 1)⟩,⟨(R Z906 u20 20),(R Z5277 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,Z6276,Z1800,Z1800⟩,⟨Z2660,Z7179,Z2660,Z2660⟩⟩,⟨⟨(R Z165 u20 20),Z4210,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u24 Z1154 24),(R Z5525 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1983,Z6556,Z1983,Z1983⟩,⟨(R Z2861 u64 64),(R Z7371 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z4527 u106 106),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1380,(R Z5681 u103 103),Z1380,Z1380⟩,⟨Z2277,Z6777,Z2277,Z2277⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7472 u44 44) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z566,(R (R Z4977 u62 62) u126 126),Z566,Z566⟩,⟨(R u93 Z1531 93),Z5960,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R Z6931 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3572,Z7630,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R (R (R Z7802 u44 44) u64 64) u104 104),Z35⟩,⟨(R u84 Z968 84),Z5425,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1837,(R Z6333 u80 80),Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R Z7240 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z218,Z4318,Z218,Z218⟩,⟨Z1200,Z5547,Z1200,Z1200⟩,⟨Z2042,(R Z6613 u104 104),Z2042,Z2042⟩,⟨(R u113 Z2934 113),(R Z7401 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4584 u62 62) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1411,Z5719,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z6798 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,(R Z7514 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨(R u93 Z1590 93),Z6020,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6996,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,(R Z7708 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7823 u44 44),(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),(R Z5457 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1869 u104 104),Z6388,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2783,(R Z7297 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z277 72),Z4382,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),Z5577,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,(R Z6672 u64 64),Z2154,Z2154⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7437 u44 44) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z522,(R Z4655 u106 106),Z522,Z522⟩,⟨Z1442,Z5757,Z1442,Z1442⟩,⟨Z2382,Z6843,Z2382,Z2382⟩,⟨Z3422,(R Z7543 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z717 78),Z5211,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6112 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7072 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3653,(R Z7740 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R Z7845 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1107 24),(R Z5482 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1945,Z6500,Z1945,Z1945⟩,⟨(R Z2835 u127 127),(R Z7346 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4443 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1348,Z1348⟩,⟨Z2217,Z6755,Z2217,Z2217⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7454 u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z547,Z4928,Z547,Z547⟩,⟨(R u93 Z1486 93),(R (R Z5819 u103 103) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6859 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3491,Z7592,Z3491,Z3491⟩⟩,⟨⟨Z783,(R (R Z5245 u62 62) u126 126),Z783,Z783⟩,⟨Z1736,Z6200,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z7124,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3712,Z7760,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z7787,(R u65 Z21 65)⟩,⟨(R u84 Z921 84),(R Z5288 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1815,(R Z6292 u64 64),Z1815,Z1815⟩,⟨(R u84 Z2667 84),Z7184,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R Z4224 u103 103),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1167,Z5532,Z1167,Z1167⟩,⟨Z1996,(R Z6572 u104 104),Z1996,Z1996⟩,⟨Z2877,(R Z7381 u44 44),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4546 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6782 u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3317,(R Z7479 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z571,(R Z4983 u103 103),Z571,Z571⟩,⟨(R u29 Z1555 29),Z5988,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6941 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R Z7690 u44 44),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7807 u64 64) u104 104),(R u1 Z39 1)⟩,⟨Z979,Z5432,Z979,Z979⟩,⟨Z1847,(R Z6344 u80 80),Z1847,Z1847⟩,⟨Z2744,(R Z7249 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1216 24),Z5553,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2052 u8 8),(R (R Z6628 u64 64) u104 104),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u60 Z2950 60),(R Z7408 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z488,Z4600,Z488,Z488⟩,⟨Z1416,(R Z5726 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R Z6810 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3363,(R Z7524 u44 44),Z3363,Z3363⟩⟩,⟨⟨Z606,(R (R Z5019 u62 62) u126 126),Z606,Z606⟩,⟨(R u24 Z1611 24),Z6048,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2524 49),Z7006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,Z7718,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R (R Z7829 u44 44) u64 64),(R u65 Z71 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5462 u62 62) u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u45 Z1879 45),Z6408,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2787,(R Z7302 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z285 72),Z4408,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1309,Z5588,Z1309,Z1309⟩,⟨(R Z2159 u44 44),Z6684,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3015,(R Z7442 u80 80),Z3015,Z3015⟩⟩,⟨⟨Z531,(R (R (R Z4668 u62 62) u106 106) u126 126),Z531,Z531⟩,⟨(R u84 Z1450 84),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2386 45),(R Z6847 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,(R Z7548 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z5220 u62 62) u126 126),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6136,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7078 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,(R Z7744 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,Z7849,(R u65 Z125 65)⟩,⟨Z1120,(R (R (R Z5492 u62 62) u106 106) u126 126),Z1120,Z1120⟩,⟨Z1957,Z6516,Z1957,Z1957⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7352 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4463 u62 62) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1355,Z5653,Z1355,Z1355⟩,⟨Z2222,Z6760,Z2222,Z2222⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7459 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4935 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1492 93),(R Z5828 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6863 u44 44),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3500,Z7600,Z3500,Z3500⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5252,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1759 u106 106),Z6220,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2604 113),Z7133,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,(R Z7767 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7792,(R u65 Z25 65)⟩,⟨Z934,Z5299,Z934,Z934⟩,⟨Z1821,(R Z6312 u80 80),Z1821,Z1821⟩,⟨Z2681,(R Z7193 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z181 84),Z4231,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1192,Z5536,Z1192,Z1192⟩,⟨Z2003,Z6584,Z2003,Z2003⟩,⟨(R (R Z2892 u88 88) u104 104),Z7388,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5703 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R (R Z6786 u44 44) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R Z7484 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z579,Z4987,Z579,Z579⟩,⟨(R u29 Z1565 29),Z5996,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6949,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R Z7697 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R (R Z7811 u64 64) u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),(R (R Z5441 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1854,Z6360,Z1854,Z1854⟩,⟨Z2757,Z7259,Z2757,Z2757⟩⟩,⟨⟨Z257,(R (R Z4363 u62 62) u126 126),Z257,Z257⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R Z5561 u103 103),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u45 Z2084 45),(R Z6644 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7415 u80 80) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z499,(R (R Z4616 u62 62) u126 126),Z499,Z499⟩,⟨(R u60 Z1423 60),(R Z5734 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6831 u104 104),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3370,(R Z7532 u44 44),Z3370,Z3370⟩⟩,⟨⟨(R Z613 u80 80),(R Z5030 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1639,(R Z6072 u104 104),Z1639,Z1639⟩,⟨(R u49 Z2529 49),(R Z7012 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,(R Z7731 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3946 u106 106),Z7833,(R u1 Z91 1)⟩,⟨(R u29 Z1056 29),Z5468,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),(R Z6424 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2796 63),(R Z7312 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u72 Z289 72),Z4422,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1323,(R (R Z5606 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2203,(R Z6700 u64 64),Z2203,Z2203⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7446 u44 44) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z538,(R (R Z4704 u62 62) u126 126),Z538,Z538⟩,⟨(R Z1462 u124 124),(R (R Z5784 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6851,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3463,(R Z7560 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z747,(R Z5228 u106 106),Z747,Z747⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z7088 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,(R Z7748 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4115 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5510,Z1140,Z1140⟩,⟨Z1969,(R Z6532 u64 64),Z1969,Z1969⟩,⟨(R u24 Z2844 24),Z7357,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z334 72),Z4491,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1359,Z5657,Z1359,Z1359⟩,⟨Z2233,Z6768,Z2233,Z2233⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7463 u80 80) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z558,Z4967,Z558,Z558⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6873 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3506,(R Z7608 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),Z6240,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2614 113),(R (R Z7145 u44 44) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R Z7772 u104 104),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33320 ok33320)
