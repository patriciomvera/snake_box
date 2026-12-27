import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s24064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568603549726) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 1071941933532561430) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 140748494503968) (lf 1777753) (lf 1777753)) (lf 141304224686273)) (node (node (lf 13624270987) (lf 138553498501216) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 130854233006190) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 8707755005684329529380) (lf 843877) (lf 843877)) (lf 3490145)) (node (node (lf 1220629) (lf 8264961099116549947444) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 8707538817509052563464) (lf 141300197744825) (lf 141300197744825)) (lf 68726792478797) (lf 13690830915)) (node (node (lf 3557138469) (lf 698139315498287116) (lf 3557138469) (lf 3557138469)) (node (lf 990904631520952460) (lf 7969732108252646506510) (lf 990904631520952460) (lf 990904631520952460)) (lf 140753663541480) (lf 1135023665269669972))) (node (node (node (lf 1597579) (lf 11543363628) (lf 1597579) (lf 1597579)) (node (lf 4362444817) (lf 138005219033120) (lf 4362444817) (lf 4362444817)) (node (lf 1810643) (lf 17181376544) (lf 1810643) (lf 1810643)) (lf 3244301)) (node (node (lf 918828891447050372) (lf 8855256897381701435422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11584834534455200006170) (lf 1130537660042870852) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990851) (lf 8560262118987189125158) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 10671546503) (lf 918839882334961728) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 7969741112153366380552) (lf 1613893) (lf 1613893)) (lf 139104396091621) (lf 16913031292)) (node (node (lf 8486322024707295297670) (lf 1062934733606715404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583948817) (lf 882786895388737556) (lf 7583948817) (lf 7583948817)) (lf 139104664576181) (lf 6420178585559972954128))) (node (node (node (lf 13221601413) (lf 112162266251316) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950764785700) (lf 1130537657895387172) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510321741) (lf 1062968266563715104) (lf 6510321741) (lf 6510321741)) (lf 3359035)) (node (node (lf 96217938911371) (lf 783720898397323308) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548349) (lf 1130533263338471512) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 1062977067757174888) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 253979) (lf 9298240000213807661152) (lf 253979) (lf 253979)) (node (lf 1468229558381068294) (lf 891789696731185164) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 7584211023) (lf 1135001675037114412)) (node (node (lf 8633859947400709554314) (lf 1130512367651176462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 9002983966861419020308) (lf 48933972254741) (lf 48933972254741)) (lf 135805928259766) (lf 7084333429808762830864))) (node (node (node (lf 10134610055) (lf 123158187999296) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 1071947981182058534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6375989279) (lf 140753863868448) (lf 6375989279) (lf 6375989279)) (lf 3457359)) (node (node (lf 2214731789) (lf 7527091332868290822190) (lf 2214731789) (lf 2214731789)) (node (lf 4362592287) (lf 1130537662861443182) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 9076861061328427384936) (lf 16040911047) (lf 16040911047)) (lf 13087522846)) (node (node (lf 4362346527) (lf 891797947497889800) (lf 4362346527) (lf 4362346527)) (node (lf 1044953874094915720) (lf 9076861010750892507148) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 62129856946281) (lf 1135007169977540662)) (node (node (lf 1062952877763625100) (lf 1130512368053829652) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 9076545764274534137878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436585126035516) (lf 7527136352371890192400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563719991326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362461229) (lf 90170355646496) (lf 4362461229) (lf 4362461229)) (node (lf 794713) (lf 1062940778772611104) (lf 794713) (lf 794713)) (lf 141304157569216)) (node (node (lf 81000834017446539126980612) (lf 774706002561171486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653868811560468630) (lf 17181376667) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 1153040262869221412) (lf 1892581) (lf 1892581)) (lf 3195235)) (node (node (lf 98966046916740) (lf 1008905279020580916) (lf 98966046916740) (lf 98966046916740)) (node (lf 1153027620231151800) (lf 882780298318970888) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129722466349) (lf 1597518)) (node (node (lf 1026919682631049378) (lf 738675560435449868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062970472097415308) (lf 891813890819145742) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577896691) (lf 94567664025616))) (node (node (node (lf 1089541) (lf 138550008840236) (lf 1089541) (lf 1089541)) (node (lf 925713) (lf 1130494776941264932) (lf 925713) (lf 925713)) (node (lf 1827027) (lf 1071964470836232224) (lf 1827027) (lf 1827027)) (lf 3359007)) (node (node (lf 43432789811215) (lf 8265006123018195828766) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548443) (lf 1130522267014070342) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 9003056034351061729318) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 2214780949) (lf 8855392024062220468288) (lf 2214780949) (lf 2214780949)) (node (lf 11953940561512599404548) (lf 972878683709308936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132507057627309) (lf 918841536971112478)) (node (node (lf 860199) (lf 1130537656284774412) (lf 860199) (lf 860199)) (node (lf 7584096273) (lf 1098959680723746836) (lf 7584096273) (lf 7584096273)) (lf 139104664330421) (lf 7526983229984559317008))) (node (node (node (lf 7231862348606289805445) (lf 131953475846196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740181) (lf 101166211096614) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305045) (lf 140751984590880) (lf 15101305045) (lf 15101305045)) (lf 3375425)) (node (node (lf 783705509597364358) (lf 918828887218683948) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4094074925) (lf 1130533264412213352) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 1099008063799459948) (lf 1892455) (lf 1892455)) (lf 3506559)) (node (node (lf 1302559) (lf 1130481580922486792) (lf 1302559) (lf 1302559)) (node (lf 15637995717) (lf 1107962482066194444) (lf 15637995717) (lf 15637995717)) (lf 7449927759) (lf 918841538044854318)) (node (node (lf 7315234829) (lf 1071941932995690510) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726248130400632852) (lf 1153055654958497812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852597337) (lf 8855220860888101011472))) (node (node (node (lf 13355901063) (lf 116561923440716) (lf 13355901063) (lf 13355901063)) (node (lf 11437512784544503578662) (lf 1130538757541249062) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826975) (lf 8781397866791225835556) (lf 1826975) (lf 1826975)) (lf 3293521)) (node (node (lf 270353) (lf 7822284274044454305838) (lf 270353) (lf 270353)) (node (lf 516151) (lf 140754334679156) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1153055660864077932) (lf 15503777959) (lf 15503777959)) (lf 11678277678)) (node (node (lf 53330676293663) (lf 1044920334828765192) (lf 53330676293663) (lf 53330676293663)) (node (lf 15772262603) (lf 747675606019473422) (lf 15772262603) (lf 15772262603)) (lf 7584211049) (lf 112161125417036)) (node (node (lf 7449468943) (lf 1071941933398343700) (lf 7449468943) (lf 7449468943)) (node (lf 16577667271) (lf 1098979474215436310) (lf 16577667271) (lf 16577667271)) (lf 141304224653533) (lf 8855301925681393827856)))) (node (node (node (node (lf 1335429) (lf 123155906297886) (lf 1335429) (lf 1335429)) (node (lf 385041) (lf 107762541953056) (lf 385041) (lf 385041)) (node (lf 15101272277) (lf 107764488110112) (lf 15101272277) (lf 15101272277)) (lf 3293443)) (node (node (lf 112711552835723) (lf 8264925058224903012382) (lf 112711552835723) (lf 112711552835723)) (node (lf 12886417590) (lf 1130522266879852612) (lf 12886417590) (lf 12886417590)) (node (lf 1876131) (lf 8781713118765142343716) (lf 1876131) (lf 1876131)) (lf 3244397)) (node (node (lf 1237015) (lf 918834384776822838) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 1107960283042938888) (lf 565315) (lf 565315)) (lf 110016382146554406048989228) (lf 15033720928)) (node (node (lf 3691372583) (lf 138001058463756) (lf 3691372583) (lf 3691372583)) (node (lf 61028197556239) (lf 1153052356020912142) (lf 61028197556239) (lf 61028197556239)) (lf 2007157) (lf 105562780467216))) (node (node (node (lf 4630683653) (lf 112161863598126) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 1130512369127571492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728715) (lf 972886377069330464) (lf 1728715) (lf 1728715)) (lf 3277107)) (node (node (lf 81605370723237347941498886) (lf 9298077834343338311710) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1564827) (lf 1130533262130511942) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 1153052357631524902) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 5972959255) (lf 1135019264605536332) (lf 5972959255) (lf 5972959255)) (node (lf 13758931077) (lf 1153049057083326472) (lf 13758931077) (lf 13758931077)) (lf 139104127393965) (lf 1080950779504255006)) (node (node (lf 860169) (lf 85221680873486) (lf 860169) (lf 860169)) (node (lf 12470512450370236071954) (lf 1153011674492731412) (lf 12470512450370236071954) (lf 12470512450370236071954)) (lf 1135041812513849524) (lf 8855148803294062952464))) (node (node (node (lf 4764803079) (lf 12214452278) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447573) (lf 891803996086911014) (lf 103916265447573) (lf 103916265447573)) (node (lf 16980353237) (lf 1108013059601661984) (lf 16980353237) (lf 16980353237)) (lf 3178821)) (node (node (lf 1187857) (lf 954857684640317484) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 1130538761970434152) (lf 12953559213) (lf 12953559213)) (node (lf 7449927751) (lf 8707836088069808390212) (lf 7449927751) (lf 7449927751)) (lf 711647910458277904)) (node (node (lf 86441664369572064459407374) (lf 137997836353544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15637995657) (lf 8781388846397831544844) (lf 15637995657) (lf 15637995657)) (lf 132507192058031) (lf 1135002771931029550)) (node (node (lf 103915460010125) (lf 140754333843470) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007239381) (lf 972859988789952534) (lf 134705007239381) (lf 134705007239381)) (lf 206715971502168) (lf 8264952072126085890064))) (node (node (node (lf 139273) (lf 14227767374) (lf 139273) (lf 139273)) (node (lf 101717107957927) (lf 138001864130628) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345490649) (lf 972878685588357156) (lf 141302345490649) (lf 141302345490649)) (lf 3391829)) (node (node (lf 9731948684) (lf 8855355985369596788782) (lf 9731948684) (lf 9731948684)) (node (lf 12953575607) (lf 5534689829625983565832) (lf 12953575607) (lf 12953575607)) (lf 16175145191) (lf 12080930868)) (node (node (lf 319523) (lf 1071941932593037320) (lf 319523) (lf 319523)) (node (lf 7315497029) (lf 972855590743441422) (lf 7315497029) (lf 7315497029)) (lf 925801) (lf 116553870327875)) (node (node (lf 131403384971407) (lf 1130493676490096662) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577618071) (lf 747687700647411744) (lf 16577618071) (lf 16577618071)) (lf 9335178535360133824700) (lf 9298077826646756917264)))) (node (node (node (node (lf 1335431) (lf 98967589650476) (lf 1335431) (lf 1335431)) (node (lf 7583686673) (lf 138004682096672) (lf 7583686673) (lf 7583686673)) (node (lf 778323) (lf 129754720993312) (lf 778323) (lf 778323)) (lf 3482023)) (node (node (lf 112711552835717) (lf 9297969747952281223198) (lf 112711552835717) (lf 112711552835717)) (node (lf 499739) (lf 1130533261996294212) (lf 499739) (lf 499739)) (node (lf 1892515) (lf 972878685722574886) (lf 1892515) (lf 1892515)) (lf 3244399)) (node (node (lf 100615985488019) (lf 1008906378532208694) (lf 100615985488019) (lf 100615985488019)) (node (lf 1614019) (lf 8781388844198808289288) (lf 1614019) (lf 1614019)) (lf 132507057873069) (lf 16107044931)) (node (node (lf 819750800901554310) (lf 972862741059141644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583948877) (lf 8707538824106122330132) (lf 7583948877) (lf 7583948877)) (lf 8389566517) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 131953073193006) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1062939682415673380) (lf 12282388627) (lf 12282388627)) (node (lf 1663131) (lf 1098987168514752544) (lf 1663131) (lf 1663131)) (lf 3522869)) (node (node (lf 96216999387275) (lf 8855392005370522796062) (lf 96216999387275) (lf 96216999387275)) (node (lf 1400987) (lf 1130538759688732742) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 1044953873154637912) (lf 15638241477) (lf 15638241477)) (lf 3441021)) (node (node (lf 5972860937) (lf 9298167931624653324364) (lf 5972860937) (lf 5972860937)) (node (lf 1630279) (lf 738667307118886924) (lf 1630279) (lf 1630279)) (lf 9298240007368015970476) (lf 918841537910636588)) (node (node (lf 11611234443) (lf 101165472792590) (lf 11611234443) (lf 11611234443)) (node (lf 1990867) (lf 1044936278552674324) (lf 1990867) (lf 1990867)) (lf 974963) (lf 8855211853688846254096))) (node (node (node (lf 9597689991) (lf 138550679928886) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 1044926383417786406) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338127) (lf 140753326932000) (lf 6510338127) (lf 6510338127)) (lf 3162439)) (node (node (lf 2214731791) (lf 8855446056262632734764) (lf 2214731791) (lf 2214731791)) (node (lf 16980091053) (lf 1130537662727225452) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 9076861042636729712710) (lf 16577798375) (lf 16577798375)) (lf 107212048023568)) (node (node (lf 999903581552459926) (lf 101165472743432) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15638143113) (lf 7969876222341210996748) (lf 15638143113) (lf 15638143113)) (lf 131957436268718) (lf 1008905283517022260)) (node (node (lf 1062952877763674276) (lf 747682760227078164) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 8781388851895389683734) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2072701) (lf 819734302253563920))) (node (node (node (lf 1006739467) (lf 123159530176596) (lf 1006739467) (lf 1006739467)) (node (lf 135802505339063) (lf 127555698122856) (lf 135802505339063) (lf 135802505339063)) (node (lf 1153045214564942040) (lf 1107986674409717796) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3318163)) (node (node (lf 14161191059) (lf 1135002771931119662) (lf 14161191059) (lf 14161191059)) (node (lf 12819292319) (lf 8707529810309797806088) (lf 12819292319) (lf 12819292319)) (lf 16040960235) (lf 12886237248)) (node (node (lf 1368227) (lf 140747891343368) (lf 1368227) (lf 1368227)) (node (lf 112713566560397) (lf 1107963581577822222) (lf 112713566560397) (lf 112713566560397)) (lf 141303419347177) (lf 131954482479182)) (node (node (lf 131404458745999) (lf 972862741730230294) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568621060246) (lf 1044925280483049504) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 210014640521278) (lf 1134986279256702992))))) (node (node (node (node (node (lf 90117) (lf 95668115193886) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 1130534358420930582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288981) (lf 101166210138144) (lf 6510288981) (lf 6510288981)) (lf 141304224555201)) (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 138004682702958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 8560262117887677497380) (lf 876645) (lf 876645)) (lf 3514795)) (node (node (lf 5704687637) (lf 7822284277342989189172) (lf 5704687637) (lf 5704687637)) (node (lf 141300197728441) (lf 738665108095631368) (lf 141300197728441) (lf 141300197728441)) (lf 68726792478765) (lf 13691805772)) (node (node (lf 99517413499013) (lf 1130484879725854732) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062962225558880396) (lf 9002749776382260445198) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140753663525096) (lf 1135030262339436640))) (node (node (node (lf 1335443) (lf 116559775957036) (lf 1335443) (lf 1335443)) (node (lf 7583834157) (lf 17181138976) (lf 7583834157) (lf 7583834157)) (node (lf 1810635) (lf 891820483057057824) (lf 1810635) (lf 1810635)) (lf 3162383)) (node (node (lf 918828891648401540) (lf 9297978755151535980574) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564861) (lf 1107993270875504708) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 8707836071577133973542) (lf 1990819) (lf 1990819)) (lf 3375481)) (node (node (lf 12282224791) (lf 954868679756595264) (lf 12282224791) (lf 12282224791)) (node (lf 55531042086981) (lf 8781397851398063046664) (lf 55531042086981) (lf 55531042086981)) (lf 132507057823917) (lf 774708756708950046)) (node (node (lf 319525) (lf 1130533258238197772) (lf 319525) (lf 319525)) (node (lf 7584096333) (lf 891794094777696276) (lf 7584096333) (lf 7584096333)) (lf 134706483601589) (lf 6641539514444890226704))) (node (node (node (lf 11074183301) (lf 12080234548) (lf 11074183301) (lf 11074183301)) (node (lf 11363716799950764785684) (lf 1130538757407031332) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8389402717) (lf 1071975465952673824) (lf 8389402717) (lf 8389402717)) (lf 3391803)) (node (node (lf 96217938911367) (lf 7527091331768779194412) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575925) (lf 1130537661385048152) (lf 4362575925) (lf 4362575925)) (node (lf 16443547845) (lf 1099005864776204392) (lf 16443547845) (lf 16443547845)) (lf 3408255)) (node (node (lf 1302683) (lf 698134917183275016) (lf 1302683) (lf 1302683)) (node (lf 1892551) (lf 1044912086343483404) (lf 1892551) (lf 1892551)) (lf 7584210991) (lf 819750800632234030)) (node (node (lf 1417261) (lf 1044920335231418382) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 9003056024455457079316) (lf 64327403610133) (lf 64327403610133)) (lf 7986913385) (lf 783705505234534416))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 1130534359494672422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778271) (lf 828753601907441700) (lf 778271) (lf 778271)) (lf 3178833)) (node (node (lf 139277) (lf 819750794927980590) (lf 139277) (lf 139277)) (node (lf 532543) (lf 1130538762373087342) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 9003083092232709718120) (lf 16040911015) (lf 16040911015)) (lf 11543085091)) (node (node (lf 6509830175) (lf 1130512367248523272) (lf 6509830175) (lf 6509830175)) (node (lf 127557845958792) (lf 6051198666989325418510) (lf 127557845958792) (lf 127557845958792)) (lf 7584211053) (lf 1008913531800387648)) (node (node (lf 1433647) (lf 1044920335634071572) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 882806692101259286) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14020088509751603462204) (lf 864770298527350800)))) (node (node (node (node (lf 1106053) (lf 112160789856286) (lf 1106053) (lf 1106053)) (node (lf 3154485265) (lf 137999715434528) (lf 3154485265) (lf 3154485265)) (node (lf 15101272277) (lf 1071947978161569824) (lf 15101272277) (lf 15101272277)) (lf 141304157438144)) (node (node (lf 9887797121270329483268) (lf 9297933719155262193694) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106115288719541) (lf 891820488761327684) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 8781695104366632828964) (lf 1925349) (lf 1925349)) (lf 3260771)) (node (node (lf 116558232961156) (lf 9298167918430513791028) (lf 116558232961156) (lf 116558232961156)) (node (lf 140750441922748) (lf 972852292208558088) (lf 140750441922748) (lf 140750441922748)) (lf 68726792429613) (lf 14228414548)) (node (node (lf 1026915284114751620) (lf 747682759690207244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 1071957875914293262) (lf 7449731143) (lf 7449731143)) (lf 16577880275) (lf 95667175669776))) (node (node (node (lf 872488965) (lf 98967723868206) (lf 872488965) (lf 872488965)) (node (lf 7583834129) (lf 101166076878884) (lf 7583834129) (lf 7583834129)) (node (lf 1827019) (lf 1098986069003108384) (lf 1827019) (lf 1827019)) (lf 3408159)) (node (node (lf 43433863553039) (lf 9298023791147809767454) (lf 43433863553039) (lf 43433863553039)) (node (lf 2056381) (lf 1044943975603830854) (lf 2056381) (lf 2056381)) (node (lf 7047258181) (lf 1153049059096592422) (lf 7047258181) (lf 7047258181)) (lf 3506553)) (node (node (lf 1543675913) (lf 9298113881832055013440) (lf 1543675913) (lf 1543675913)) (node (lf 11953940565910645915652) (lf 1044936277747367944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104127590605) (lf 86866653634590)) (node (node (lf 303113) (lf 1130538755796418572) (lf 303113) (lf 303113)) (node (lf 1513271052682756112) (lf 1107966880112705556) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 134705544077493) (lf 711647911196475408))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (node (lf 134702591025331) (lf 138001058676774) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101305037) (lf 1062977062656868384) (lf 15101305037) (lf 15101305037)) (lf 3408193)) (node (node (lf 783713206245908618) (lf 7822338316140471222316) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 1071984265065775208) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 1108015263054217324) (lf 7449944167) (lf 7449944167)) (lf 10939924496)) (node (node (lf 18144022421519) (lf 698139315229851656) (lf 18144022421519) (lf 18144022421519)) (node (lf 13356277897) (lf 140746883858444) (lf 13356277897) (lf 13356277897)) (lf 7449731119) (lf 107214061289518)) (node (node (lf 95119232770189) (lf 1130534357884059662) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 738672804677025814) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 206716105818216) (lf 9297942718657935556624))) (node (node (node (lf 13356032135) (lf 123158993305676) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503578646) (lf 140748629696550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 9002758795676143108132) (lf 1843297) (lf 1843297)) (lf 3293523)) (node (node (lf 79724190736521) (lf 8855301942174068244526) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228243487) (lf 630578716770140168) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 1153056760509939822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 11677491246)) (node (node (lf 4362346513) (lf 1130531058946473992) (lf 4362346513) (lf 4362346513)) (node (lf 13758980235) (lf 101164599476238) (lf 13758980235) (lf 13758980235)) (lf 925807) (lf 112163272900684)) (node (node (lf 61026049810471) (lf 1130534358286712852) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564253847) (lf 140749837615126) (lf 14564253847) (lf 14564253847)) (lf 9445872513900345131196) (lf 918813494055895056)))) (node (node (node (node (lf 1597573) (lf 131951999451166) (lf 1597573) (lf 1597573)) (node (lf 925743) (lf 138001997414432) (lf 925743) (lf 925743)) (node (lf 778333) (lf 108863999754272) (lf 778333) (lf 778333)) (lf 3326211)) (node (node (lf 95117487743109) (lf 8855220868584682405918) (lf 95117487743109) (lf 95117487743109)) (node (lf 12886417588) (lf 1044942876092203076) (lf 12886417588) (lf 12886417588)) (node (lf 1925351) (lf 9076861023945032040484) (lf 1925351) (lf 1925351)) (lf 3309933)) (node (node (lf 2080563219) (lf 8265060179407863906358) (lf 2080563219) (lf 2080563219)) (node (lf 581699) (lf 140746615422984) (lf 581699) (lf 581699)) (lf 110016824881924623630434348) (lf 15033172035)) (node (node (lf 100617059360903) (lf 882790748511567884) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 675621310113693716) (lf 61028197523471) (lf 61028197523471)) (lf 68727329415253) (lf 112159850332176))) (node (node (node (lf 4630814725) (lf 11677581358) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 972867689868099620) (lf 12282405043) (lf 12282405043)) (node (lf 2056403) (lf 1044943972181000224) (lf 2056403) (lf 2056403)) (lf 3375413)) (node (node (lf 81605370723245044590043146) (lf 954849988058923038) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 2056383) (lf 1071965573368102982) (lf 2056383) (lf 2056383)) (node (lf 6778560549) (lf 972885284000301124) (lf 6778560549) (lf 6778560549)) (lf 3375485)) (node (node (lf 5972877321) (lf 8265096220299510841420) (lf 5972877321) (lf 5972877321)) (node (lf 14295801989) (lf 9076861008551869251592) (lf 14295801989) (lf 14295801989)) (lf 9298240007368016167116) (lf 810742501865848876)) (node (node (lf 1400875) (lf 738675560569667598) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 828753600833699860) (lf 1745107) (lf 1745107)) (lf 1103514964915290292) (lf 9297870661063897497616))) (node (node (node (lf 4764852231) (lf 116560447045686) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 1130512369261789222) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353229) (lf 140753058463776) (lf 16980353229) (lf 16980353229)) (lf 3195205)) (node (node (lf 1140973581) (lf 1008900880974069804) (lf 1140973581) (lf 1140973581)) (node (lf 16980123837) (lf 140754334580840) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 9076861041537218084932) (lf 7986798663) (lf 7986798663)) (lf 810737552788455440)) (node (node (lf 105014031999119) (lf 738675560167014408) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638143173) (lf 882806691430170636) (lf 15638143173) (lf 15638143173)) (lf 131957436268774) (lf 918833290969448500)) (node (node (lf 130304812884133) (lf 698140415546802196) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771141) (lf 1044917583901622294) (lf 134704738771141) (lf 134704738771141)) (lf 2072827) (lf 9297969740255699828752))) (node (node (node (lf 9731907719) (lf 15033172046) (lf 9731907719) (lf 9731907719)) (node (lf 101717107957911) (lf 108864000450630) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345474265) (lf 1044936279626416164) (lf 141302345474265) (lf 141302345474265)) (lf 3424597)) (node (node (lf 9731948680) (lf 954858784151945262) (lf 9731948680) (lf 9731948680)) (node (lf 12953575599) (lf 666607513789169672) (lf 12953575599) (lf 12953575599)) (lf 16175145189) (lf 12215148598)) (node (node (lf 352291) (lf 1130534357481406472) (lf 352291) (lf 352291)) (node (lf 5167947789) (lf 1044913185855111182) (lf 5167947789) (lf 5167947789)) (lf 132507192107241) (lf 116561319460942)) (node (node (lf 105015105872015) (lf 747682760361295894) (lf 105015105872015) (lf 105015105872015)) (node (lf 16577519767) (lf 101166075904032) (lf 16577519767) (lf 16577519767)) (lf 7986864191) (lf 954842291477528592)))) (node (node (node (node (lf 1597575) (lf 100067101294636) (lf 1597575) (lf 1597575)) (node (lf 532525) (lf 134150821412896) (lf 532525) (lf 532525)) (node (lf 778267) (lf 130854232637472) (lf 778267) (lf 778267)) (lf 3547567)) (node (node (lf 774698310208405636) (lf 7527091324072197799966) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 516147) (lf 1071964473856475204) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 1044936279760633894) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 10671546515) (lf 1080963973643878454) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 9002749773083725561864) (lf 1630403) (lf 1630403)) (lf 139104127639757) (lf 16107724912)) (node (node (lf 1035927981531652258) (lf 1130522263121756172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302231057) (lf 9002686729286012026900) (lf 5302231057) (lf 5302231057)) (lf 7852433461) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 138550143057966) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 1130533259848810532) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956932425629850) (lf 1107994367903711264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359031)) (node (node (lf 87420906365063) (lf 9298113863140357341214) (lf 87420906365063) (lf 87420906365063)) (node (lf 2056363) (lf 140754334302278) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 1062968271664152664) (lf 15638241445) (lf 15638241445)) (lf 3506557)) (node (node (lf 5972959241) (lf 1080980466318344270) (lf 5972959241) (lf 5972959241)) (node (lf 1468229558850871362) (lf 747674506507845644) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 9298226494919463764140) (lf 94568939372588)) (node (node (lf 15772000427) (lf 138001058480142) (lf 15772000427) (lf 15772000427)) (node (lf 1728659) (lf 1098979474081218580) (lf 1728659) (lf 1728659)) (lf 974903) (lf 9297933711458680799248))) (node (node (node (lf 10134560903) (lf 112163071557696) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 1130531060959739942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794719) (lf 1108016358136594464) (lf 794719) (lf 794719)) (lf 3211591)) (node (node (lf 139279) (lf 9298167914032467279916) (lf 139279) (lf 139279)) (node (lf 1564735) (lf 1108015261108060268) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 8781713147352444665944) (lf 15638257863) (lf 15638257863)) (lf 1134996725959720976)) (node (node (lf 999903581552459918) (lf 138001058430984) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127557845958852) (lf 8707754992490189996044) (lf 127557845958852) (lf 127557845958852)) (lf 131957436235950) (lf 1080962877555081268)) (node (node (lf 1062944631225090188) (lf 1130494775867523092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 9076536757075279380502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711436585663037532) (lf 8264961079325340647440))) (node (node (node (lf 9597722763) (lf 131955623329876) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 138004280049768) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668572) (lf 140749837729828) (lf 140752589668572) (lf 140752589668572)) (lf 3375457)) (node (node (lf 12013723795) (lf 8265096203806836424750) (lf 12013723795) (lf 12013723795)) (node (lf 12819226783) (lf 675614713043927048) (lf 12819226783) (lf 12819226783)) (lf 15906726059) (lf 12885450816)) (node (node (lf 1400995) (lf 140754333794312) (lf 1400995) (lf 1400995)) (node (lf 130306960629957) (lf 140747018076174) (lf 130306960629957) (lf 130306960629957)) (lf 1153054011731837160) (lf 138549404860494)) (node (node (lf 855780147877691534) (lf 1044920335768289302) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108004269683425430) (lf 1062939679260966944) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 210014103650366) (lf 9298113855443775946768))))) (node (node (node (node (node (lf 286725) (lf 98966650126366) (lf 286725) (lf 286725)) (node (lf 8781505959233624260750) (lf 1098963531296833558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288981) (lf 972868784883023904) (lf 6510288981) (lf 6510288981)) (lf 141303419248833)) (node (node (lf 1155085) (lf 6420241643651337650206) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 138005085356148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 8707836070477622345764) (lf 876647) (lf 876647)) (lf 3539297)) (node (node (lf 117110136283283) (lf 9298023803242437673012) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115624304824) (lf 747672307484590088) (lf 106115624304824) (lf 106115624304824)) (lf 68727060930637) (lf 1335374)) (node (node (lf 125906229502117) (lf 698140415009931276) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097464460) (lf 1153011674090078222) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986913395) (lf 1135039058432458864))) (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (node (lf 532497) (lf 17181925408) (lf 532497) (lf 532497)) (node (lf 2056413) (lf 972885277557686304) (lf 2056413) (lf 2056413)) (lf 3244303)) (node (node (lf 1171471) (lf 864777995108745246) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 1130538759554515012) (lf 1548467) (lf 1548467)) (node (lf 1597603) (lf 1153040263003439142) (lf 1597603) (lf 1597603)) (lf 3408249)) (node (node (lf 12282159239) (lf 1008911876090347584) (lf 12282159239) (lf 12282159239)) (node (lf 46734412128261) (lf 9002758780282980319240) (lf 46734412128261) (lf 46734412128261)) (lf 139104396091597) (lf 783715955963707422)) (node (node (lf 7046750245) (lf 1071941932861472780) (lf 7046750245) (lf 7046750245)) (node (lf 6510190609) (lf 972858889278324756) (lf 6510190609) (lf 6510190609)) (lf 139104664461525) (lf 6715326490739862650896))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764670996) (lf 140748495478820) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8389369941) (lf 1098997064119549984) (lf 8389369941) (lf 8389369941)) (lf 3506491)) (node (node (lf 6420178585566483398790) (lf 864785691690139692) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362575917) (lf 1130538760896692312) (lf 4362575917) (lf 4362575917)) (node (lf 16443547813) (lf 1108013064030961768) (lf 16443547813) (lf 16443547813)) (lf 3441023)) (node (node (lf 1269907) (lf 1130480481410842632) (lf 1269907) (lf 1269907)) (node (lf 1630343) (lf 1062926485121400844) (lf 1630343) (lf 1630343)) (lf 62129856700463) (lf 819750794189783086)) (node (node (lf 3020201997) (lf 1130531059349127182) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 9076861015148939018260) (lf 64327135043605) (lf 64327135043605)) (lf 7986913369) (lf 7822203192758487072784))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 1130537658029604902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843423) (lf 7969741127546529169444) (lf 1843423) (lf 1843423)) (lf 3211601)) (node (node (lf 2214731785) (lf 8264961095818015064110) (lf 2214731785) (lf 2214731785)) (node (lf 4228309039) (lf 140754334629998) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 9076870070726705397868) (lf 16577781959) (lf 16577781959)) (lf 11544059948)) (node (node (lf 35736342749201) (lf 972862740790706184) (lf 35736342749201) (lf 35736342749201)) (node (lf 127557845942408) (lf 828744804337893390) (lf 127557845942408) (lf 127557845942408)) (lf 7584211053) (lf 1080969474624847936)) (node (node (lf 3154436111) (lf 1130531059751780372) (lf 3154436111) (lf 3154436111)) (node (lf 14564352151) (lf 972878684648833046) (lf 14564352151) (lf 14564352151)) (lf 141304224719085) (lf 7822284257551779889168)))) (node (node (node (node (lf 1138821) (lf 10603839518) (lf 1138821) (lf 1138821)) (node (lf 7583686701) (lf 91269867290656) (lf 7583686701) (lf 7583686701)) (node (lf 1777877) (lf 1107976775717404704) (lf 1777877) (lf 1777877)) (lf 141303352131776)) (node (node (lf 95117487743115) (lf 6641611579735509680158) (lf 95117487743115) (lf 95117487743115)) (node (lf 105565532897460) (lf 1130512371275055172) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 9003056033251550101540) (lf 1990885) (lf 1990885)) (lf 3309923)) (node (node (lf 116560313360530) (lf 864791189248278582) (lf 116560313360530) (lf 116560313360530)) (node (lf 140750441922744) (lf 1044909887320227848) (lf 140750441922744) (lf 140750441922744)) (lf 68726792233005) (lf 14227767363)) (node (node (lf 1026919682161262724) (lf 1130494775330652172) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302181903) (lf 1153040261392826382) (lf 5302181903) (lf 5302181903)) (lf 16309182643) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 100067235512366) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 882795697320525860) (lf 1466419) (lf 1466419)) (node (lf 2056415) (lf 1107993268392067104) (lf 2056415) (lf 2056415)) (lf 3440927)) (node (node (lf 43432789794827) (lf 918821190637289502) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564851) (lf 1130531063107223622) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 8781713119864653971494) (lf 7852630117) (lf 7852630117)) (lf 3539321)) (node (node (lf 5972877333) (lf 954875276826361932) (lf 5972877333) (lf 5972877333)) (node (lf 14295867589) (lf 1062950676256882696) (lf 14295867589) (lf 14295867589)) (lf 139104127590573) (lf 107212987547678)) (node (node (lf 860197) (lf 140754333827084) (lf 860197) (lf 860197)) (node (lf 1513271053890732048) (lf 140747420729364) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 1135041812513980628) (lf 7822131135164449013776))) (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (node (lf 134702322573477) (lf 882796796832153638) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980386013) (lf 1071984262045827104) (lf 16980386013) (lf 16980386013)) (lf 3506497)) (node (node (lf 783713206245908614) (lf 8265060173910305767468) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389107757) (lf 1130534363923857512) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 1108019661100728436) (lf 7047274567) (lf 7047274567)) (lf 9664225296)) (node (node (lf 86441664369572614550798358) (lf 698140414741495816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15638143175) (lf 828752500785184780) (lf 15638143175) (lf 15638143175)) (lf 110620845065368920025317422) (lf 1008901984982138926)) (node (node (lf 130303739125925) (lf 1130537656418992142) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400518164) (lf 101165136347158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 206716105818200) (lf 810727102998806544))) (node (node (node (lf 7305658333200028598407) (lf 131955086458956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512780695877238806) (lf 140754334040102) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288929) (lf 1153012775078117412) (lf 6510288929) (lf 6510288929)) (lf 3342675)) (node (node (lf 79724123619464) (lf 918829986730311726) (lf 79724123619464) (lf 79724123619464)) (node (lf 516143) (lf 828739306377019400) (lf 516143) (lf 516143)) (lf 1908841) (lf 13087653934)) (node (node (lf 6509830161) (lf 1062934733338279944) (lf 6509830161) (lf 6509830161)) (node (lf 1053954476615417994) (lf 882783596853854222) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7584194665) (lf 1080976073842098252)) (node (node (lf 96218744414351) (lf 85222217744406) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577667223) (lf 8560262110191096102934) (lf 16577667223) (lf 16577667223)) (lf 9445872513900345000124) (lf 7822338300747308433424)))) (node (node (node (node (lf 1138823) (lf 138549069316126) (lf 1138823) (lf 1138823)) (node (lf 4362461201) (lf 127553751547936) (lf 4362461201) (lf 4362461201)) (node (lf 761939) (lf 118759604551712) (lf 761939) (lf 761939)) (lf 3416479)) (node (node (lf 112709673787525) (lf 9297942726354516951070) (lf 112709673787525) (lf 112709673787525)) (node (lf 516157) (lf 1130531062973005892) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 1153052357497307172) (lf 1990887) (lf 1990887)) (lf 3162479)) (node (node (lf 2080563207) (lf 9298077847537477845046) (lf 2080563207) (lf 2080563207)) (node (lf 614467) (lf 828752500516749320) (lf 614467) (lf 614467)) (lf 110016824881924623227781164) (lf 15033983072)) (node (node (lf 127005875364007) (lf 1130511268005314572) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644899552838074382) (lf 828744804740546580) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389566565) (lf 9664315408))) (node (node (node (lf 9463472261) (lf 116559910174766) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 1044925283906158628) (lf 12148170899) (lf 12148170899)) (node (lf 1728667) (lf 1062958370958917664) (lf 1728667) (lf 1728667)) (lf 3391797)) (node (node (lf 81605370723245044590043142) (lf 1080950779504345118) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466539) (lf 1130534361642156102) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 1062957276547874884) (lf 15906709733) (lf 15906709733)) (lf 3391869)) (node (node (lf 2214764553) (lf 8855392030659290234956) (lf 2214764553) (lf 2214764553)) (node (lf 117111747289221) (lf 639588115048153100) (lf 117111747289221) (lf 117111747289221)) (lf 9298240007368016167084) (lf 819749701120606252)) (node (node (lf 3154485291) (lf 747682759824424974) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 8781397857995132813332) (lf 16309199059) (lf 16309199059)) (lf 1135041811574325428) (lf 7527046280379342618640))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 972868789379727398) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135030266232471756) (lf 1071986461069115424) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3227973)) (node (node (lf 1140973581) (lf 1080958476085739564) (lf 1140973581) (lf 1140973581)) (node (lf 12685058221) (lf 1071986464089030764) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 1153055658179723332) (lf 6912794663) (lf 6912794663)) (lf 864780748316999696)) (node (node (lf 855771350710796430) (lf 747682759421771784) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14564237449) (lf 972878683977744396) (lf 14564237449) (lf 14564237449)) (lf 1080995317913796782) (lf 107214463942708)) (node (node (lf 130303739076749) (lf 85222083526676) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771093) (lf 1062931982679539734) (lf 134704738771093) (lf 134704738771093)) (lf 2056435) (lf 7084369458605781860368))) (node (node (node (lf 9731907717) (lf 16107044942) (lf 9731907717) (lf 9731907717)) (node (lf 135802102669491) (lf 138001998348358) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564942040) (lf 1062950678135930916) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359067)) (node (node (lf 9731932296) (lf 1008901980485697582) (lf 9731932296) (lf 9731932296)) (node (lf 12953575583) (lf 828743704423596040) (lf 12953575583) (lf 12953575583)) (lf 131957033582820) (lf 12214362166)) (node (node (lf 417827) (lf 1130537656016338952) (lf 417827) (lf 417827)) (node (lf 7315496973) (lf 1062927584633028622) (lf 7315496973) (lf 7315496973)) (lf 141303419363565) (lf 123156241842254)) (node (node (lf 131404458746023) (lf 882790749182656534) (lf 131404458746023) (lf 131404458746023)) (node (lf 1108007568621060294) (lf 891802890870751264) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 210014640652382) (lf 1008885487811280912)))) (node (node (node (node (lf 1204363) (lf 105564659515436) (lf 1204363) (lf 1204363)) (node (lf 368657) (lf 138005084799008) (lf 368657) (lf 368657)) (node (lf 12765570287955020955674) (lf 134152767569952) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3383707)) (node (node (lf 918813498284261508) (lf 7822239229252087496734) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 516123) (lf 1130534361507938372) (lf 516123) (lf 516123)) (node (lf 1925315) (lf 1062950678270148646) (lf 1925315) (lf 1925315)) (lf 3309935)) (node (node (lf 12282159251) (lf 8855446061760190873654) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 1153011673687425032) (lf 1663171) (lf 1663171)) (lf 139104127639725) (lf 16912769148)) (node (node (lf 1035923583015338118) (lf 1044920335097200652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7584096335) (lf 747678904554356756) (lf 7584096335) (lf 7584096335)) (lf 68727329169461) (lf 138548129792016))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 1071946881670430756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 140750776483872) (lf 1810525) (lf 1810525)) (lf 3408183)) (node (node (lf 96216999387271) (lf 9298239963929923944478) (lf 96216999387271) (lf 96216999387271)) (node (lf 2056347) (lf 1044953871208480856) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 1098997068683182168) (lf 16443613413) (lf 16443613413)) (lf 3539325)) (node (node (lf 1261056276323024916) (lf 1080987063388209230) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1468216364241534982) (lf 101164465258508) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 9298240007367613317292) (lf 107213927071788)) (node (node (lf 11745452171) (lf 882790748645785614) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1107986673335975956) (lf 1744981) (lf 1744981)) (lf 16577880247) (lf 6641611572038928285712))) (node (node (node (lf 11208302727) (lf 12885540928) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 1062940781927301158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338079) (lf 140753461166112) (lf 6510338079) (lf 6510338079)) (lf 3227975)) (node (node (lf 1140957193) (lf 7527082325669036064814) (lf 1140957193) (lf 1140957193)) (node (lf 4362592311) (lf 1130538762238869612) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 9076861052532334362712) (lf 15638257831) (lf 15638257831)) (lf 10940039198)) (node (node (lf 8191210140077751713934) (lf 882790748243132424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 118760544960648) (lf 8707836057283482812428) (lf 118760544960648) (lf 118760544960648)) (lf 131407344877742) (lf 1135006073083625524)) (node (node (lf 1062952877763674252) (lf 882790749048438804) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 1153011674626949142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436585663037500) (lf 8855256889685120040976))) (node (node (node (lf 11476770955) (lf 138552693194836) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 129754721378412) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589668568) (lf 1153029267752779812) (lf 140752589668568) (lf 140752589668568)) (lf 3408225)) (node (node (lf 14161207443) (lf 8855392014166615818286) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 828744803935240200) (lf 1581121) (lf 1581121)) (lf 9224444023324234301610) (lf 13087801408)) (node (node (lf 1466531) (lf 698136016963354636) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 6125057700878335901710) (lf 130305886822541) (lf 130305886822541)) (lf 132507124990184) (lf 138546787237955)) (node (node (lf 1071961176664260774) (lf 1130531059885998102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568620961942) (lf 1071946878649925664) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1720439936224313406) (lf 9298167898639304491024))))) (node (node (node (node (node (lf 90119) (lf 100066161770526) (lf 90119) (lf 90119)) (node (lf 385069) (lf 1130537656955863062) (lf 385069) (lf 385069)) (node (lf 729173) (lf 1044926379994693664) (lf 729173) (lf 729173)) (lf 141304157569248)) (node (node (lf 9887797105876965343236) (lf 7527046288075924013086) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 138005219573878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 8781623046772594769956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162467)) (node (node (lf 117110136283269) (lf 918833285265195060) (lf 117110136283269) (lf 117110136283269)) (node (lf 1153027620231151800) (lf 101164196823048) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68727060930605) (lf 639043)) (node (node (lf 810742502000967812) (lf 85221546655756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854107422429315212) (lf 1153012773601722382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986896979) (lf 86871082516496))) (node (node (node (lf 7158066364012550996100) (lf 131952938975276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 925761) (lf 747687708499165220) (lf 925761) (lf 925761)) (node (lf 1810587) (lf 1062957271447273504) (lf 1810587) (lf 1810587)) (lf 3424537)) (node (node (lf 25840603766799) (lf 7822284265248361283614) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548459) (lf 140754334285892) (lf 1548459) (lf 1548459)) (node (lf 8929278100447367282850) (lf 8781695105466144456742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424633)) (node (node (lf 819742003734659206) (lf 1080969471202017344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953940565911115702338) (lf 1153012773199069192) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 139104396091565) (lf 864780749256523806)) (node (node (lf 319497) (lf 1130534357749841932) (lf 319497) (lf 319497)) (node (lf 7583932433) (lf 1062930883167911956) (lf 7583932433) (lf 7583932433)) (lf 139104664461493) (lf 7084261372214724771856))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 140754334023716) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369933) (lf 1108004263508508704) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 711647915559436422) (lf 8265006130714777223212) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8389140541) (lf 1062977065811017832) (lf 8389140541) (lf 8389140541)) (node (lf 15369543845) (lf 140753059119208) (lf 15369543845) (lf 15369543845)) (lf 3473791)) (node (node (lf 1269899) (lf 698136016694919176) (lf 1269899) (lf 1269899)) (node (lf 14564253893) (lf 1071933684510359564) (lf 14564253893) (lf 14564253893)) (lf 7449960527) (lf 864786796906020910)) (node (node (lf 7315234853) (lf 1062934733740933134) (lf 7315234853) (lf 7315234853)) (node (lf 102762974726248130400632900) (lf 9076897043945958047764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986815065) (lf 8264925050528321617936))) (node (node (node (lf 11208417415) (lf 13690847308) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 1107976778201088038) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 8560036937906308562980) (lf 15101321375) (lf 15101321375)) (lf 3244369)) (node (node (lf 139273) (lf 864786791201767470) (lf 139273) (lf 139273)) (node (lf 4228309023) (lf 1130538762775740532) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 9076897092324469669996) (lf 16577781927) (lf 16577781927)) (lf 13087637548)) (node (node (lf 53328528793617) (lf 1130522262853320712) (lf 53328528793617) (lf 53328528793617)) (node (lf 5302231115) (lf 738668406630514702) (lf 5302231115) (lf 5302231115)) (lf 7584211049) (lf 112155421147171)) (node (node (lf 7449468967) (lf 1130533258775068692) (lf 7449468967) (lf 7449468967)) (node (lf 14967054487) (lf 1044936278686892054) (lf 14967054487) (lf 14967054487)) (lf 141304224719069) (lf 8265006115321614434320)))) (node (node (node (node (lf 1204357) (lf 116558836432926) (lf 1204357) (lf 1204357)) (node (lf 532527) (lf 12349300768) (lf 532527) (lf 532527)) (node (lf 1843417) (lf 140748628738080) (lf 1843417) (lf 1843417)) (lf 3187075)) (node (node (lf 112709673787531) (lf 7084333437505344225310) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416630964) (lf 972885282054144068) (lf 12416630964) (lf 12416630964)) (node (lf 1876163) (lf 1153049058962374692) (lf 1876163) (lf 1876163)) (lf 3195245)) (node (node (lf 116560313360516) (lf 8265006136212335362102) (lf 116560313360516) (lf 116560313360516)) (node (lf 140750441906360) (lf 1062924286098145288) (lf 140750441906360) (lf 140750441906360)) (lf 110016824881924623630630988) (lf 14228676692)) (node (node (lf 1368103) (lf 101165472776204) (lf 1368103) (lf 1368103)) (node (lf 7449731087) (lf 9076861011850404134926) (lf 7449731087) (lf 7449731087)) (lf 9224480056519836713138) (lf 100065222246416))) (node (node (node (lf 4630618117) (lf 105564793733166) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 891802896575283236) (lf 3691421747) (lf 3691421747)) (node (lf 1826971) (lf 140750642249760) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 43433863667727) (lf 8265060166213724373022) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564843) (lf 1062958374113345606) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 9076861025044543668262) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 2214780937) (lf 1080976068271784012) (lf 2214780937) (lf 2214780937)) (node (lf 15369609413) (lf 140749837500424) (lf 15369609413) (lf 15369609413)) (lf 130307497500845) (lf 1008895937332641822)) (node (node (lf 7046733833) (lf 698140415144149006) (lf 7046733833) (lf 7046733833)) (node (lf 1513271053890715664) (lf 828752501322055700) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 1135041812513980596) (lf 8264852992934283558928))) (node (node (node (lf 2617319431) (lf 112162400469046) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447589) (lf 1130511269750145062) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804045) (lf 1099005860212703264) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 783713206178758790) (lf 8855355984270085161004) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953559221) (lf 1130537662458789992) (lf 12953559221) (lf 12953559221)) (node (lf 7986864231) (lf 140753998643318) (lf 7986864231) (lf 7986864231)) (lf 13087408144)) (node (node (lf 86441664369572614550798350) (lf 85221278220296) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564253833) (lf 7305649320498383061004) (lf 14564253833) (lf 14564253833)) (lf 132507192090799) (lf 1080959579020197934)) (node (node (lf 130303739125901) (lf 1130538755930636302) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771155) (lf 882787994900365334) (lf 134704738771155) (lf 134704738771155)) (lf 206716105719896) (lf 7822230214356251344912))) (node (node (node (lf 1122313) (lf 138552156323916) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503480342) (lf 107764488822852) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12986944728738600517664) (lf 891813892295540772) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375445)) (node (node (lf 79724123619464) (lf 7822338317239982850094) (lf 79724123619464) (lf 79724123619464)) (node (lf 516127) (lf 639585916024897544) (lf 516127) (lf 516127)) (lf 925801) (lf 12080021539)) (node (node (lf 6510092321) (lf 1130533257969762312) (lf 6510092321) (lf 6510092321)) (node (lf 1679437) (lf 891790796242812942) (lf 1679437) (lf 1679437)) (lf 925805) (lf 1135019267223158860)) (node (node (lf 131403384971431) (lf 738675561106538518) (lf 131403384971431) (lf 131403384971431)) (node (lf 14161600663) (lf 9076861016248450646038) (lf 14161600663) (lf 14161600663)) (lf 9445872513899808129212) (lf 8855355968876922372112)))) (node (node (node (node (lf 1204359) (lf 95669054717996) (lf 1204359) (lf 1204359)) (node (lf 7583834159) (lf 138004279394336) (lf 7583834159) (lf 7583834159)) (node (lf 761883) (lf 127555697704992) (lf 761883) (lf 761883)) (lf 3449251)) (node (node (lf 112711552868493) (lf 7822230222052832739358) (lf 112711552868493) (lf 112711552868493)) (node (lf 499763) (lf 1062957274601717828) (lf 499763) (lf 499763)) (node (lf 1892547) (lf 1153055656032239652) (lf 1892547) (lf 1892547)) (lf 3211631)) (node (node (lf 3691241495) (lf 954863182198456374) (lf 3691241495) (lf 3691241495)) (node (lf 680003) (lf 7969732104954111623176) (lf 680003) (lf 680003)) (lf 139104396091627) (lf 16107462768)) (node (node (lf 127005338427527) (lf 891797947766325260) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510207053) (lf 7969669061156398088212) (lf 6510207053) (lf 6510207053)) (lf 8389566549) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 123156980039726) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 1130531060825522212) (lf 16308936883) (lf 16308936883)) (node (lf 2056395) (lf 1071965570347876384) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 87420906365067) (lf 1134993975838097438) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466523) (lf 1130537660177088582) (lf 1466523) (lf 1466523)) (node (lf 16443580645) (lf 1071965575314260038) (lf 16443580645) (lf 16443580645)) (lf 3416479)) (node (node (lf 5972959253) (lf 8855446073854818779212) (lf 5972959253) (lf 5972959253)) (node (lf 8412670172895966150788) (lf 828744804203675660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8855504637150434525356) (lf 918828892922937388)) (node (node (lf 11745468587) (lf 1130494775464869902) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 972878684514615316) (lf 14295916691) (lf 14295916691)) (lf 2023543) (lf 774698305979777040))) (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 1130522264866586662) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 1108015258624950304) (lf 1826911) (lf 1826911)) (lf 3293509)) (node (node (lf 2214731791) (lf 1135001672419491884) (lf 2214731791) (lf 2214731791)) (node (lf 16980091061) (lf 1130534364192292972) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 8707836089169320017990) (lf 16040927463) (lf 16040927463)) (lf 918841536031588368)) (node (node (lf 999886538786652302) (lf 1130494775062216712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15637979273) (lf 1062950676525318156) (lf 15637979273) (lf 15637979273)) (lf 1080995317913796782) (lf 954862087988478004)) (node (node (lf 846771849111306380) (lf 738675560972320788) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 1107967979624333334) (lf 134704470204565) (lf 134704470204565)) (lf 2056427) (lf 7527091316375616405520))) (node (node (node (lf 79174032212100) (lf 16912449614) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015777091751) (lf 138003206307928) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709958095064) (lf 1098979475154960420) (lf 123709958095064) (lf 123709958095064)) (lf 3391835)) (node (node (lf 10134659219) (lf 1080959575597367342) (lf 10134659219) (lf 10134659219)) (node (lf 12819292335) (lf 7969660047360073564168) (lf 12819292335) (lf 12819292335)) (lf 7449976939) (lf 13087719478)) (node (node (lf 1351843) (lf 1130538755527983112) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 1071934784021987342) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363561) (lf 131948912164899)) (node (node (lf 131403384938639) (lf 891797948437413910) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917878626533526) (lf 972867685371379744) (lf 999917878626533526) (lf 999917878626533526)) (lf 210014640652350) (lf 1080943082922950672)))) (node (node (node (node (lf 1335435) (lf 112161729380396) (lf 1335435) (lf 1335435)) (node (lf 925741) (lf 135250333057056) (lf 925741) (lf 925741)) (node (lf 1827037) (lf 135252279214112) (lf 1827037) (lf 1827037)) (lf 3195149)) (node (node (lf 918828891648401546) (lf 8264961087021922041886) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 417835) (lf 1098986071620747332) (lf 417835) (lf 417835)) (node (lf 1925283) (lf 140749837746214) (lf 1925283) (lf 1925283)) (lf 3482023)) (node (node (lf 100615985488007) (lf 9298167919530025418806) (lf 100615985488007) (lf 100615985488007)) (node (lf 1728707) (lf 828753600028393480) (lf 1728707) (lf 1728707)) (lf 130307900154029) (lf 16912449603)) (node (node (lf 1035927981061849222) (lf 1130531059214909452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510206993) (lf 101165002129428) (lf 6510206993) (lf 6510206993)) (lf 139104664576213) (lf 6346391609265000529936))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1130534359360454692) (lf 1482805) (lf 1482805)) (node (lf 6510321749) (lf 1044953867785797664) (lf 6510321749) (lf 6510321749)) (lf 3424567)) (node (node (lf 96217938927759) (lf 7527055302971760164908) (lf 96217938927759) (lf 96217938927759)) (node (lf 9224227824150015983770) (lf 1130531064315183192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 1108004267937939544) (lf 15906676933) (lf 15906676933)) (lf 3359103)) (node (node (lf 1261056276323008520) (lf 9298239993616737894484) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12027736546106338197510) (lf 882782497342226444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1957999) (lf 1008913530458210348)) (node (node (lf 15772016811) (lf 1130511268139532302) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610181) (lf 140749837598740) (lf 64327403610181) (lf 64327403610181)) (lf 16577781943) (lf 6715398548333900709904))) (node (node (node (lf 13355786375) (lf 116561118134336) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 1130533259983028262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778319) (lf 1108019656671526944) (lf 778319) (lf 778319)) (lf 3293511)) (node (node (lf 2214731789) (lf 8264952088618760306734) (lf 2214731789) (lf 2214731789)) (node (lf 4362592303) (lf 140754334613612) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 8781713156148537688168) (lf 16577847527) (lf 16577847527)) (lf 10603749406)) (node (node (lf 2214846481) (lf 1130511267736879112) (lf 2214846481) (lf 2214846481)) (node (lf 127556637982856) (lf 8781713105571002810380) (lf 127556637982856) (lf 127556637982856)) (lf 1974385) (lf 918834384642424867)) (node (node (lf 8707709974640019669132) (lf 891797948303196180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 828753600967917590) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711436585662906428) (lf 9297978747454954586128))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669463) (lf 138004548485228) (lf 135802102669463) (lf 135802102669463)) (node (lf 140752589652184) (lf 7969885242734605287460) (lf 140752589652184) (lf 140752589652184)) (lf 3440993)) (node (node (lf 7748434236364146507923) (lf 8855446057362144362542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187619047702560) (lf 7969669054559328321544) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1941613) (lf 13691543628)) (node (node (lf 1351717) (lf 1130481581190922252) (lf 1351717) (lf 1351717)) (node (lf 1062970472097464516) (lf 828752500919402510) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140753663541484) (lf 138551552344142)) (node (node (lf 1071952929991475342) (lf 1062934734277804054) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108007568218308758) (lf 1107975676205760544) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 141304224686305) (lf 9298239956233342550032))))))
set_option maxRecDepth 524288 in
private def p24064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66a1b6c31d06d906360bb818c831305dc0c4418b82ee062a0ccc17903310cde18c833689fb175c27e45ed8ba617b22f5c5d30bd508f60be823c830f05dc0c341578286055a0aec14302b905560a181548be3174c2f8428180ce0a026ebc0671bad353e0358d4e9a3b114c68e4b7d80a6015c5be4e13856a0abc14241e1890615320edc1db054e0782708c4f90a65363603b803b06b5344e17b8d12833f01740bc8d8d09c607bc0fa819e84a30c0c1284e0f80ba1aba0cfc19f1c1b09c415f4d5b80ee0034064428182f20a046ad4e0b82f209f4273819a8d5f05e435746718d6e19c2195c3110655378616b82be8343019c0bc82810341351e0bc827b1a8d1abe2738de08d2f011405146898a9a121c34b86b10d111a3e358868e8c471abc31146998d421a62704c1c9095e0ddc6f94e078392022a320c6c10c820a82702c4b509f215cc29b4e0389a20e4c19f43e382f2351a1efc3df08420f8a700c4b70aee1ad26ffc33f1bfb02c4312865c9bf7136427a4df9856a07ea6fbc4f5094e06fc2a7820084a309441494df584ae0a4a124c25104920afa6f9c4f70a2137c612b810c9bdf12e41ae4ded892e1264013427384e60afa6f5c6b10d12121a6f4c179033d379e32f854d0cf21a726f2c01d0141378e0f3854c9bc309f40cf4ddf862200b41954d5d8ae635726eecdcf0a65376e0df82be9bb3157c27a4dd789ba35926eac4d70ab9374e215837e9ba3126c2ae43e787ce0f9421d4dcf893616b21fec31109620efc19543fb87f610a41fe4dcd87660fe26e5c4d306811896350862484cb003c005812684c3099415282609b9311246e3c46508ed351e0358d469b8b2e7c09c8c149b8705dc01f81869b8330545cf812d179936fe07b81088b6b11242d8c41108ed14f62da848d0b6114e629e848b0a7136f622685ff08f524ae2cc859b125536ee27c85549b7301ec04d415b85520a8c233815a9b6f11343044db58ba6182a6d9c5310c0d068627381a09b630bcc6a94dad86321124225833688ff05b46d6447d88fe107c23e4daf84d61b1431fc6a90c7d36b60af88109b57057c0b6816b115136a613f83f69ad705b46b54da788ce11da6d2c16b02be20226d1c07b013936860a3809c876b0ed42c74d9f80f6031a6cec17b0372009a6cdc4d70aa5366617983049b2f00642534ccd89aa0cfe189833e997f33342e48cbe9b2b0c4c02b83409b2708cc15f4d918b8a32e26c7c17909c6129a6c6c4e300ba06723e9c1e50f851f3e6c687d30b2e1f3a6c6c5990b361fea334c6790cd1362e32c86629b13005c00e80c69b0f06dc0fd4d85878e1ae4339c6a90ce52fe625385d50b1610ea35ac4d709e9185635a86150cfa11ba353c6b90b9a185e30b86a686530c44194433b86260cea32cc6af0cb12fc65f88c0703462fe25f8c1ad03522fc26c1c42708720e026c0ca1513c604d4094896900b627ea6bfcd7f129a04a44a54d7f826a04bc4e94d79859617720e7c1cf0aea12f42f286071a5e35e26bec17909c6129c00d819e9af310442d641cf8aea12f42f285350a66182430382d1089635e423b81cf085a10bc2ac8d2f1a0e34942d7824b057d35ee18884ab065135e630482d10ab234bc6838d25036e16bc12a81d6966b038c06d8b349aef16a42f640a381ee042a04fc09f001a028a6bac44f065a0e026b9c14105ce045c0a64d7182820bac057814e8b3f16942cf84a69adf0b3428685e09adb1a04341864c82b3050c0ac4d6b82d621822f7c4530bdd043e2e985ed0bde162425e84a6821b0434007810e810f0dcc043430f82ee00e4262825503190c3618782a3061935a62fd8d678d7e19ea313c6a90c4d35960bc827b033d358e03f81ed0189358611d82be9abf0c640bb8047004d0dee25f837b066d35560db81d68d2b1abc34a49c99396272421d46578cf2195a041c14701050d860bc819f09ba13a41b046299aaa18a234fc53f0401198634f86609abb13e42a94d5b89ce067a6acc179034103ee07d81269aaf03dc0934d558d8219ea6a9c1b70401354622783da9a9f05e427481a09a9b14a41c14d4b8caa188635086208d230b4c18546398d421a4230dc61b0c7135262e985ee8ca71ac43294d4789d2067a6a2c6910d42195230cc6190cc1350e67f867c9a830b446904d3f8286051c0634d3d8b320b2c2ef4d3b89f214d269cc6370d521ae269bc4df0aa534d60db81fc9a6712242e04d31982e172460a4d2f892a126c2a94d2d8912122c2a94d2b88be3422694c4df0b81349e35f86b28beb117c2a085f49a4b0b44182420585120ad41024d2382f605f415f4d1f9a3e0bfa690c1b703b9347e67885fa9a3b174c16c85310be1346e2e285c3187d187630e863b04d5343e68782fe9a33030c0ad46358d6e18d268bc31d063e10ea68ac2471a21344e1198d11836e0b5415f4d0f99fe192a2adc2d503b9151605785448ab31564249855a8a8b15145bb40cd815233e2065c0cb002a0332327c61b0c9d1a1e2a0845f0b7617d2307c60f0d0e121a34fc69f0d8d34362a18d0b88c617ea684c5410bf5341e17986089a0b03dc0134d0381320772680c14302b533fe35b86b499fb192467dc6c10c5133e623081410a820bbc2fd814f19ef1b24317c6830c5d1afe36086be99eb0b3c1824cf385aa0762678c6bf0d821922677c36906fd33b627e82b90875) (q (ReplayFast.packedGroup 6 0x59c4044ebb8a7615f2101c2ef1d7507fe10182af03fd3b5e292837e9c27384c0fe4ed58896371a761c44d1d853b4e273819a9da3110c69e4ecf877603fa766c2d31a913b2e169860306153b26031819887930f2435c4d0b85de342a30dc61b0ba13b1e2af86069a1b0bac6864ec5859206041224ec38c063522760c4470bc13afe0c9828e9d7b0b3c7324bc982062f22733c5cd1cce17e275dccf702a11a7e052869e9d7313040c44d399a72090272ec4491cb935be0c484c5098217c2356c4471add19ce232847a8c37186c35643c98ce60f2275bc5231d6b14642534eb385c617e2355c6470d553ac622d8e5e9d5f16ec2e64ead889611da754c0931d51342623082ef1a113aae2a185fa9d5302340134ea788560e12752c4631cbd390e22285cd1c86177a749c2cb1d253a8e271819a9d43018c1004e9f9bd6196a74ec193017a07ea74dc5ff08f93a663598d3c9d2f118405781509d2b075c260818c9d27090c31b86b90bbd3a461688e649d1f0ecc1fb4e8d9aee0e122e5c4ef0b953a2e03180269ab312346ac4e898b7639a472f4e878b76397c2cb84071cd13a162948e83812e0772740c4451a7939fe0348d569cfb0b4c7324e5b85f6396a73dc2ef0bf239e667b814e9cef152c2fd4e758d8639ce67f8d3c9cd739ac43a4e7184c639be15a81d89cdb11142cb85de99d716ec6754e6b8a9620e2734c5cd1ccf185c3624e6585e60c2a731c2f304010f3e1e7843a9cc3117c72fc2e90b7617e272ec4651ca9396e05f868c9cab102c23c4e4f817e0802725c4dd0335390e30b86b89c6314344414de18d72185c2e84d6586da10ea6acc49b0a6533d6178828b19e90f561ea853c9a0b04442db828699cf12ec0c44ce58976338601c818a99b301846824cd384663782665c46902b112c61e284b08d17018c3454b6180862d82657c4691a01324e0ce8d131bd1315e0338d6497df010c262825903192f162638047066d2e3e0238e4296c312ec599c25303192b7625983288c4b0da427e438984660a1a059c62515ba33840598b33034e06ac6578ccb1926375c021838917dd2b7605981b116652b6e274819c8c4b02cc59986250356324a312c0b31666332c31281a7195d18960598b330362338425d8dd7031a2fbc129838982562f12059cadd15b60e246658b61006a0d6467081ad0352324c65781d1033e02ca0e8c24f03a102ce1c4834f19b22d8401a835919c206a4657805d00ee03ac5c78053099a0e3419f865d0c4a03443588c5719ca07a40b180b296c30e241aa8b6101c635645f78cd3005e0dcc1c4834f06b2336467080550ae206a43608ce7195d35665b08ccb0712016c1aa8cd3069e0d6466c8ce101c60dcc35485710caa199c0d483ab195e0e2c1c6827b19ca35645c74ce780ba0e2c1c68ce50d162e3a66ec4c503190e2656e8adb19ba392c649803919ce017c72a8ce11c6232bc1f1838909d206746898e4e871339546708e4b192600e466e8389031938c672a8e3119c1396620f83f89caf0b546904e5586a2339a729c0970705394625d818a9c9f062c1c4c4c50711339e6738e4b192600e41ad84bb031a332c7258c9319ba094c5e2813718ad339e1ab8ce11c96324c6738cdc8d630e343584e4b9c962fbc66e813118ad10a621484769c9b351c6eb835a9c9706b40d18ce1195e375c66541d183a2061a724c03500ed391e02c80769c8b052c3c34e4389ba12ec720cde9033a0634689818a9c7f131c0c64e3d85a20c1471dc2af03b938e6263818a9c6f016c03b4e358072061a719c0eb00ed38c666e81a51926339e665830f0713172467343838706108c1c44e2f8a5215f26acc1f709c63562345c1f70d1538b617883069c5700bc1b986c09bfb11bc321867c8d830eac33286630ca619643604dc980a637240f48dfc9c5308cc12d4e2789ce0672712c23b076902d60df84a6816702d400380b287af0f5c19b4e23892614ca710c07d0381387e69886a89a9712bc03c802f039202246a583289c3b34b435a4c838352320a6aec4d71ab9386e1de8031065535ee1b88d7a810f00c406c8079010d386625a84f49c2f095c1ec4e1585e60c22704c44907b5380e225837e9b97041407f46a9805e1aa2258c4b10655364617a81549b1731cc0d48c629aef10ac23b4d318cce195268cc46702ad33b61c68794983b0dac0414a31945e28c421d420585ee0812360c32909020cfa35bc4cd067d1ac62668571067e362c1d646a986e635ea350c2f705091a6e302830c8d1b119c680468b89c606720e7c4f9039d1a0e2eb8cec8d0334c460e46798aca382233bc3131b9519d62e18d908cdb174c6bb414f8282053a193c311064d05460a08150829b05040a6434186260d02335c2fb1a310cf6189833c8c8f1a0c34046138c8e184a318c6790c61002633c80088cbf19e432f46378d5218da321c6b70c85184635b8610883b1b0420e463b8d8218ea118c69b0461199e35086668c3f1ac430f44878d1a121a322c68b090d107633a841c8c8719dc20e43b18cda0ec2318c66b07610a8632282a08c23190c15042318c6208c2004c6110011184e30980089b93014c7014ccd881637221dac5d50769015e02b8ccc8bdf174c2f74d7188c235c2692c2f31a490dee18c837a9ac7018c6b140ff828a03fa2c7c5d50b1d07060bd81c0833b05e40ce419b82f2) (ReplayFast.packedGroup 6 0x126c35784810cee2a8a24dc9d9025604e44f98a5507da299c26983408903014425a84dd1bae12041c58ef30ae63c3c4f444819bb21b02027c051028e05146af802b14de069c524804f0cca120432a8621093626e43458a811e0f15ac1c583aa8903051c0a28d5f14de0ca42408340809f194c30f8329093612044dc833f0d160e2c540404d9a7e23bc7778f0700a2013c0268a5113ee375c5394f07838a34fc4778eef034e3c1c5288a2f13bf29cc6eb8b6113ee04ac4ef4f07843e086c10381c501ce34fc4778eef031205140a38f070756198c32c833f09a23c546af8d5d14793c1e10f821b040e069c0e28145028e0e2c1c68f151abe289c51e8f0703ee26ca78ac1c5038634fc4778eef031210e421383811c0a3c544f4ca3d15022d844f44f1585720aa4158812b1062216c43685790ae60c1c0fe8dd714013bbe4b48145028e06ac7778a34951306ac51a48ef9a7e2a244b48147028a0c6c4778179004e06ac51a804313c63c5409589fa9e2b351c53c408b8c3e022a544c8ef085e10d45448d47069a3c2e35783f895130624785857915113c2e47784e91c3206224b2c4f5129715e44bc48ef9e2a25544a18f0b031210e415c81450562109c21a81471dee25646af8b61069a0e044ae894b07b625941b983c11aba07f44b881e711dd3c567858439028a109c21a814701ce069c77b898b1492357c5b0834d070229341ed89d914aa0dcc1e080f50fd93c3e0958a009e1734fc4b481a714b13c0e0fe8efe9e0300ac01689929de7137427a4ef1835628aa69fc1b11a7d3bbe6af835e9a7f3bc44b885691dde25744a186a906e6038c32a866707560e3c4a380f51a7d372603c80d307263722778c18909f225e42ba81a912aa138c2a94eef828a051c6af8e17835a254a1a0c051068137de27c8d8e9bdb051421384350216385c0844acb8306075a53ec3730e0528460a281471bd922fe26d835c870f0f04434432180ea038c53e418986420aa415c81dd1de222fc54b818912da00e4777842708720e1c4d08a11138e034c03a8a7d86e61ed2508c147028601d4063418986420aa415c81dd1de200440098189119706c45634189835628e425d843905720ac40d38a5d14fa13740ce8189094e13f43458df6917f00ec4b68047035628e224dc07901a60222190c2a90572077477883210936072421c842711960e141ba80e3117d232e24d803b006e232c78789dd1422068c0d68129149a29bc5498dd713e9232e213843900760e1c781449b8872109c4a1803b007200dc1c38eef131206b44ce8ef306b226044c98427086a26641ed83c111950c8656583211a9606c44ce84d7133a3bc4008801305520ae40ee82b1034e06ac4c589891e02067425d849a9a97051c0a180cf03ee069c4c54acb86ea10e4213838501ba072403782a90572077445fc0f50f69126e24d8df68d070ddc6a54189856e10d4357818886433bc4008801305520ae40ee8439085e0ac421384350d0622fc0fe8321035606c45658f01856e10d44c4899d131e12ec26e86af1e012b2e21384391de20ae415888bf03fa0c840d58acb070e0aa40ee8ef31e153c46349865706513c0625381898312163a565c047008a2b2c4eb432185720ac445f81fd085e10d47788f111e020c8478781ad12d225646eb83491e270d4c1fb4f019e22250c0e482a90572077421c8427070e3c044ae4f1185520ae40ee8ef10872109c01d8039070e3bbc779881e9e1f3c3c023803b12a53c3e4ae803914593c1613d8264959705140a1812b145627bc13d8126917f3c1445f8acb1e0d3c3622e8eda9e0f254c77b81b1033a137451a4acb917e3c1477b81ab035a067426e8968917f3c1445f8989035a068c4ce8f09131522fe21384391de200ec1c382a9057207747828acb1dde00ec45f8f07145922fe01d81ad034622fc1bb8a931e122932565ca3d035a068c5654f0585520ae40ee8439028a109c0a38d5f070e3c1454d8f0313493c2e0e4881e959729845658f0989ba0672782c4270872051c0a28d5f070e3bc401c82a9057207747828943034e262c0ce84dd03622672782c1c91e0a3c1e1bb88bf917e152c4644f0592ba069c526819d09ba06c45494f0383923c061bb881e9ddf3c0477789a09e0307140e48a38939327240f481e514c1272621c842f084e10d44da81e713913bfe0a38143019d3bee0a281471dfd3bc677882a9057207740a281471df6071c0e489891dff062c0bb848f004d3bee15482b903ba3bea77ec2e105fd1cde0a281470e6e1ce40134efb828a051c37286e7004d3be677a83571def3bdc0d181ab12a93bde51381a712a53bd677a81ad0352289a77aca3503462962778c145028e2684778802702ee28e40e282a9057207743724ef185520ae40ee8ef114ba3bd40d18a389deb123c0c54ef1828a051c0bc8027091e3bc44d08ef5031628e277ac1c50dcd3bc6778842708720c641c381c70e723bce1ba837113253bc62478ef103921b9a778c18b13113bbe0e389888cdb114416b866c831309540c44eed823604840134cef8a4a114c1d9840d065a3b741ec8cef0b3d3bae0de82009dd30c6418e837e8a43148428b84a69dcf16842d384a69dcb116c7588d6708dd3b8e17c846902460562770c495091216ca76fc2f9023e055276ec4f106860d6a76dc14f0c5318a42374ed98f22))) (q (ReplayFast.packedGroup 6 0x25b40c48a5d01120e34557831b00be0d445638959004e05dc4a149598072250a044c95512da035404480730f2902264aa896d0872109c042838501122a5c1b9886681131c14044418992aa25b4042805d0311255606a80a5010a01bc4a6802b01de01ac6768aae92a7019c13d8198929b069c52e494b8286251e42e81611019250e0d28a3891df118c0a748d380b20622468c00b019d0c86698832880f3050c190814300f11da60d3838b14a11d260d38a6a8e7f069c530473b99fa0bfa39bc0f501951a561c7838d156519de0a2814700ea009c30fc6f902de1c422abc06b15b514de4e181a9136912060d88a1486431e1c0bfc1690f31039650a81a91419037e0d381b114b1035e2318ea519ee35ca045c02b0016022c4a3806301be0aa415c80d703ba394477b40d781be00ac045894700ca018425a80d709b2259206fc02b0116251c03180dd92aa06a44b440d7885e10d41ff408b8056022c033894d014a021c0a180ed1c8a253a045c0a505720ac44aa81fb03ca021c076878a810f021c01580e501be035c4a1805912f9021e015898701a603744d88059129d01e676c87e6809b33d46f4402b810e0c84026808b09c606740f1817f01c614fc01581790112063c29b8a8b090213340298079071a37fa29bc147028a01340bc8537004e022c345817f01c610e4213802b01120e041b980f10dad14de04383210ae20624026802b02f202240458d5d0d1605fc07180390a6e0dcc35486550cce0eac0d689b3071a28ba043c3210312013401581790112022c6ae868b02fe05140a3831b004e00e401b85370d52195431081ad1366275c0438a088a6f00e434a43218312013421c8427005605e4044838101163574345817f01c60ae40a282a9028e2a4c1b983210636009c01c81d7146a071440f4321938605140a38aab071a1dac3f58075004d05fe045818902fe35744ce417f809a022c345897d01b600ac0bc8145028e05fc01c80270636265c1c680f10db105fe0d68988811700ac0268179011205140a3817f0072009c18d83210a6e0dcc04587088a6f0c6c30f8708864310e421383810e0505fe015804d0aae05fc21c842702f202241c0818905720aa40eb85370cee0c8434aca93035a28b230fca8b07162a6a29bc145028e009c39b848f093a14ec29b873d0b020e5c2ff873e82ff070c0bf81e180723bea0bfc179085e10d40bf81e10cee07145158d470d5e0d3c1fc417f811205fc30f8677931206b44ce461f81c607141b98a35147a387c783417f82fe264a2abc2b90562013426e802b033a080421c842702f202241c08145085e051c0a180c700ea0d6401384770935001e1b9800689a715e427a449b8e061c541cb870883c310e42178427086a265c0e28a30811305140a383190076009a026c089009a00ac21c842f084e10d477a835114a2068c5184089809a078415882b9093607ec21c8089055201340eb802b084e3be41c084d306e6155c30f81c50641187e0718a2716fa26cc26a838d00f207946ff4557828a051c01387370ed207141c689b289a728b44de8a4d038a0e340f288c08937013424d8ef503120aa415c804d03ae00ac70283571b05126e15c82b11e0507864c581a31311022604482a9057201340eb81890872109c18c838105623bfc0f081fc82ff0714516408985520ae402681d7031210e4213831907020ac40fd808902fe27240f0ce051de905fe3a4874b06e60e344de4089931625f4027c38d03ca1d2a026c147028a357c21c8427070205dc0158039004e0624026898b009e0d640d4899c809f261c2178427133211dc2368714809b051c0a281770072009c6af84c114fa293401c8427086a29bc1878a9f031a094c4ee83e10e1e06a41e18a9306b22a3a015c04d005634fc4778eef031202240bf81e106e6265c027808a83c32a2c1c5838d153626f427c857309ae155c0fb81a7149905fe015804d01120dbc69f88ef1dde062421c82b9028a0aa42178427086a051c6af81d71c0a05fc0d58a3082ff0e2c0bf408b8116265a044c04d11de022469f8eef034e06ac4c58989131e2d846eb898102562612044c04d005634fc4778eef06e602240d381ab149a28b45378b611bae126a044c04d00560dbc69f88ef1dde062415c81450552051c6af81d71c0a022443a856b02ff06ac51e40898af2051c0a28d5f011207145224089828e05146af8319085e109c39d802706a60ccc23a88d10356234c2018a32809b00ac1b78d3f11de3bbc0c482b9028a0aa40a3894312c20dcc4ae8d5f03ae254c70281c512e215ac1c5894b11a900ae0c48d3f11de3bbc0a281470056250c02689531abe25746ae817e800f00bc1d58e2b0cca001c30f808882ff258401780e3028e050c4b8856b071613446e48f07128e199433180cf0ca61a540f181e10651013601588ef1a7e3bbc217843502fe3bdc02689588057039c0c48d3f11de3bbc25a8145028e00ac4cb8051034e06ac4c589891abe3bcc78089930abe15cc360808b87162692027c38d1a9625f2015c1ab1a7e23bc777842f086a00ac77b8ef1009b375c35783fe805734fc4778eef0056069c4ef8a508057013401580e7009e022c32d4481953612044de404f809a039c69f88ef1dde013c0c444818d162932027c02b0902013a24dc9dd025627d2240cb6100a2051c0a28d5f034e) (q (ReplayFast.packedGroup 6 0x532524c17d13fd1a7e685869f11dd291620f8ea693b3175c0dd82be853f118c4ec41eb853e07ac1344a3d828a08d46884a118186284251cc597080e390a492c0a9124928d60c888369467060c6d149d79a0201ec4eb4a318b5a097a517cd450a2128b622789bc94570cb41c14a279dda056250ac2b5054e0ae405a4a118182009a507c2370b1d281612e825f0086062a466c50711992806223886a93ff08d401349fb85aa34446918237094d2666227832d13320f621b4c1fd13d208020e0c36906d607023e9c42708721f4c1c249f980820d9205acd23016a0afa4fbc2e105ba227a4fac03f1ca1278e16f89e293e7018c35749e980c637a24f1c2dd11c9277e11b82be93bb0c6418d835a93b3029c0a749b185aa26c239dc73b1ae5275e0ac8d0100c203224e9c041066d27262d68c60938f01740cc49c3836e0b540278d1503ad26f6196837e937301fc0e049b5815211840a749b38306076a4d8c1d9135f091c15f49a5837618924d0c64f05fd267617c82be933310c41bf49978a0a3b024c9c1b719e5263e4b8818b00720d920efc2b503bd164e2c98dea93170b540c28989836e07624c3c54f0aa2129a358c0db0d611a561768eaa8d07057c34a40d381a61a0a4c2c4631cf518c618b863087630c5c1d8423182ea08c24b0c46312c126060198adc896300c4258497d897606320e8c03f03a1159617a868c87270e4c2b284d103d213dc2a64979997e170c2e38cbc8cd7050c3354045898601124b8c0471c7125b61698ec292d30bbc67d86bf08c625840a685b702220fe24b2c1e91a15258617785f892bb116c23749558cf611ba4a5c2af05460762348c6010d21250e233860508f5234e2378d670bf11da60fe820100f63a2a3a4c2d51cde097239fc2c71cd909be29885ee84db09bc14d826c87af13040e9818a808b01141eb4079828a051c03c4737897a377234ac1630f3119de03080ce89a701644694435812e14ca15bc52901390ac600d8d9683ab040c3c6407982ee00fc013404f809e01a6034807901be134c0e7802b00d601a403c84d3039e00ac15880df00ce10bc21a82b703aa0ffa269c1b1151101e60348079011625a40e78e16856f01a406f84e30562315c0d881ab13f628d426081cf0056002c0c682530256278a158c1b114f101a66ae8069150201e426981cf011601a4015867700d629cc03189b90726134c0e7802b00f2022c034867700c6021c077879480d30ac403484b509a6073c015804b00f2022c043842f086a35746fd81d50e7e157c1a283f70ed20d4c0d3898b14a238ac52642b1856e01a603c84d3039e022c015806700d201846ae873f0d2a0ac40d38a508d2b069c4da42b1805601841588067057207ec0438393139203b43e142b789a6073c015807905720ac40a182b709b6137426b806d03fa1cda33bc1a714910ade26981cf0056002c72884b5031a006c03c808b05620adc33b82870d2a13d42bc87488d2b0ae4158806303363574100467782ee12d415b843504aa163c75a84f4839f00fc0e744d380f23bdc26e84d303c225e2269c0791dee06ac26e8a4503c312d426941d585720ac47058ea10d5d073e26081d5031501e64a182b103c20aa4182842f0cee017c02c894b0286369402e800b028a109c15b807300f211ec23b841106b2042c77a85370982063434a81cf04bd19de4a182b103c20aa4182842f084e00ac01a80770cee103c23b46778cee25543b1c16302c21d8a4aac1430dc1250e0f08a0e91e7250c51948d381d600aa0f0c2b90562109c21a88d303c2016402e805f00b607ec4f989af13ee06a40d181e513f627bc6ae8b61061e28041ab89d3140a0f841c989f5078a23ca0f0c8d3028a050c0158035142207844ae835706b237b44b0812704fe25524b0c9ed13f204dc4e9495d9dea315c4f781ad13f507860ea81e092ab10bc21a8351129b0d641fa48d391a6002c01a802a92872af40d28a5491a7234c4a1805d00be3bd41ac8111085e10d41fb494391a60444217843512863bd41a8835907ed250e0888145085e10d40a381790d5e009c18d83fe91a713040c6818b03aa00ac02c82b1057201740fd808704a6234c6ae89c900e61e2a469c02b00ba03946c0812903522762465cf051c6d022615c82a9028e027404f803f03b1013e04488cb009e28e41ab81ad158d0226469804f0112268415c82a903b203cc3e948cb809e28e404489a10872109c1bf88cb05720aa40a3803503b20282469c04f147202244d082b9055207643e980eb119706ac4b647d38872109c0a3809f013601041bf404f8112268421c8145084e051c01f88cb14ba1f4c6af837f1b42013c0758942809f02244d08147007e05143e98177004e0c6c55788cb14ba0ae415889c703f6013a3e9c7d312ba27fa3e9c94d155e232c52e82b90562044446989c7071a07ec06d89550fa5234e02c88d292bb232c52e805b12852556052807300d9253602f88d392da2534465c8d300c601740358067119625544acc42f086a3c4a4aac089134210e401f842706fe03cc6d048cb919625b2469c8d3028e05140bb8089134200fc013831b155e271c1c6870891a702244d08147007e05140bb802706362abc3458ad503130e2c3844089810a02244e388d30312250e0d3896c91a72974031802a831302244e3808511a502260a2814712aa) (ReplayFast.packedGroup 6 0x13142d740c5818a0b92667c059199e031a676c00d19d92ee6006800b018d08f60c68017091a08f25d9c03900ed031600e801701892ebe5d98bb9034a2eba20dc41b1d31289e2348a26853f0bb414f4dd188d237325fcc2f71d692bb66e1818700722bb249cc5071271090e161824288370b2c0f5c6bf03d6106c72f4a7389ca2fe2245c489091529be5398a6e8c5b18b431f893694e718b431f8a72836b06d4164861094e716ec49b4941888e34f249cc5990bb924de1178a728bc70b2c2f148db892a374246cc101048508160528204919b233449c88db0a122502466c8d90a0a233246cc93711b109be16c826e9e5f0b6415f4f2d898214ca795c01d002e0322794c4131ce516362c683bb04793c9e16c85311cf23472792c5271cf217aa791c2f71a69347e1718d1e9e43038c59e4f1f85f6126424f85531acd3c7606d8b7a9e37126424f85529e330074007809c9e2f007404e4f1599f61afc34f4e938b3a11140818e929e27181c7484f0f85863b820f5c22f03d53c1e0818878932f0b2c4cb448b8916157249ec93d11fe150447a493d8a8624f2782c2f51e070b4418541eb8b7607aa770c2e305fd29661468a58840b04442db853f0409136e26d84a695270be454945898b123b842e04f0185ea1a4277fc0a503f53bee15383049deb040c5dd4ef189823b02777c19303f53b6611c82be9d8706dc69081d9007e25f2760c03903193ad667d86bf149a0ad434f4eab8976076a4f4c4dd13d13a9e16e82fe8d3f0bbc34f4ea3845e1b0c36286350c7e185c121826b025a1732750cda303ad06be0d78cc69c7f011c71f4e8b896e16ba73dc00f002e01da73cc1dd03b239de01f8cdc9cdf007c008809c9c8b18ec306426784ce305a721c03f007a096a71cc87f074221ca70fc2f30d21385e1718d2a9c17367c032805906bd3816005810a9bff0b5c12e85f09bdb08040fe80631b3d37ae01080130135378623182ef0299377616b85a908a217c2477c2ef11dd354619a81071aa1065e10e81969ab7356c01c825a9b7313bc6dc8e6c9bb712dc2d6849509e937661678d989b73101c2cb8de0926f143449b4da186860d8a6cbc53f014a07fa6c1c32d07c1360620683b31afb0cb46a84d6782f605e40fe4d5f9a160bbc2318e789ab7096c502818a9a97175c6ed4d458766103469fc44f065a0f62249c4b509ea124c29a411f823e04640134d1599fa019c0fd49df8baa277a682c03d007e098267ec20103f6138c6f44ced801603220cbc1971049333e006807696fb162469985ac96070ecc20683dc827b18b4313813c95bb33fc7364a4d88c60bbc5264ad58b7628e2526ccfb0d7e2932502c25b098a097a4cec2331339097612e84c114092b1e1668e6c8bfb1b242fe41c183820afa559c037021518ee22985250be10b960308126827f01c409f41eb85ca1afc31d81eb0c812aae0208db895470dc44c04a97889e0dfa549c46902460572544c433084a0f6a4c2c60d1a91254671b8e4900ba0a2244fc4f10af9099e0d28c02849b016402e81fa832f065c5be4229856a09340ec4197832e099c11482f3036e145428e852d09fe3a44300828b0ba6013c6888247046e227c35a8d7d17e1227e0cb826704520bcc0db851509fe013c2e989c31d22180414580d103fa36c444f80631c922c0a28ac5d305aa26c40ec842704aa17c2114c5150451091e16a824715b9145628a8691032d14561338197055e0c0428a85270451249619b8bc50082075a28ac2d50a2a17aa133cd2504cd239624b849d0aa5227e0db84dd113e0da2454c2d503062a5a44fc2d50d6a35740c281d8804b004c012810a84cf0b545498266860f00540cc426784ce0c1c67a889e860f065c16a8601060e0bc410888e484cf099c4a8819703363a8c26e82290c02149c2bd489189b22aac2e04229842208a447f4197844a065c44882f305f622a417b890f0b7624944c24a518b76333a448cb7d032e0bc417a821111ca035c448495181b62acc5514197844a065c430448185de118c5288d0a832f33b45638ad5036e0344240819709ba33f4038894f12a1120616a8ad519da0c2c1458ac702f206dc6f48369003601743038a890aee12044a74b0380e225464a88b0d1a2206b41238b0299fb0b547248cfc958f0b541858ac715aa06dc0fd8d3505aa034430385750aee395c0ec8d9f02ee006c0728a8894fb0bbc53e4b31964e06a45984cfd959601da563cced15aa06dc0fd80c3028634d416a830b0c0e06dc06885751cae26c47248ac699db349456a4cbf84660a0a5bec22510c12b760e682be856f0adc0eb4adb82b201846804ad5842220da563c0e712a12af602d8126956716ec4c24aa39546224244fc89f11c92abe1328e36913f2474540889e9557123427a493d8a9624f2551c19118052a7e02c8d5a95030bac5404a9b8c7e09b254bc03503ad29f60db81fb1a6a029429f8a7d11dd2a4e17a8304951f08040fd84e3151701746f44a899316153c2a889870baa27ea540c543053e29f667b8d0a94f30bec688498b8a46262a539c11704d529be2318d7294d7002c0cc4a678242055a530cdb5144917de0db82d70a4e17c428ac25503b1144e28a84830a2507ae0f585f683bf0b540ef825a94bb14a40ed4a598c1a30822f7c5250bdd295622f8e76936b0b844da4a5199ee0532526c9611a0a)))) (q (q (ReplayFast.packedGroup 6 0xc3c1f089e713520f143b9404b87260e2c0e78fad0bae174c260853b038613440258373036206a44c88945131a0c3c27389a90b8626aa025c3930716073c7d685d70ba6130429d81c309a212ac19c835f09060ca4329804a89a3267c0718006890713040e78031005e260c599899080970e2c268865b0cca0cfc1d5804b01a22eca1e8cfad072615f4158c38b09a2175c15d85d5056605dc25d8a71094e0ac43b5837106e62a642af85010e9606740f1820106760dc4009818d0baa174c32d865d0ca61a642a6848307a22b645f785ad1c36279a1e8c37106e6268c2e9877f0962165c4f38ddf0ee625bc07583d08e970aec1598a5f03fa079c3a54a998ad61de2538c4bb0716175c2e984dd09e214cc34e865f85760acc0fe865e8d3b0dc42b1892e8cbf297c2b581e711ed14060e78fb487273eb42eb85d314e22a5425d8393153214cc2bc8aa6872729c454a85d70726157c2b18d9b15390e4e5528a9d07162a9454e84d1072629c454a84bb1f5a175c2ea8177137e14041ba869d132a197c19f804b00a2257c6f1c0eb17652a961c984ff14e22a5425d85d705761754155817709ae129c009818b03ba29c454a84bb02ee17542eb84d7094e004c0c6818b0d16293c7d682bb034e257c0758a328a0329c454a84bb1f5a175c2ea8177137e140426484d709ba2a7452784f71bc514062eb85d50ba6129c158877f0ef214045538577153a13442a681e303ce3c2452749bf925e1dac27884a6872729c454a89bf071a2a941c9865c954b014c19e43938bae1a641c98a9d09ae154c2bb8aa694e306c40d48a7112be293c02e86af15491ade029838d0d6d2a965508aa486ef00bc1bb4fb58af226b24f3c37106e6279c0e789829f6706c44b74fb1952a12c432886591f66139c7d84fb38baa170413e8fb189aa296a544c4c515112cce0218b3295d3170c5448ac295a72b4c2e18ae8951317542e98bef15113ebe0d38a6c95132a242d64fad886e10941c081cf06fd3eae23f8f5f0f3135ae6b58f3f0f31061e15d82ab030e063426081dc9f53136c0bb84c70b263e9e0d38a5a9543170c5388eb515412b8e57185c315c1158627b85610a210f4e1e98fa58b8625d27bfc1a912ad136e0bb84bb09b5164e2eb85d506363dfa287c68f0b26143a7d1c4e30bae0e342ae81f712912a4655085c915213e8655b85c315713ad62ea85d31d693e7e4eb8aea9d6b095475a420388c6080a26dc5d70baa0c6c26d4f9d8bae10dc15e842d084a2a94546831b14e50dde1bb83289f373d047ccc81102c22182543c5d70baa05dc18c84c7094d1ffe2e38a8686430dc42578321075d1fc63f887ff0a1a1fba3f8c5090a0e1fc2000c371095e0cfc00083289f2f1ee410d87e88bfb118c1768d710a9618bc2fe4f7185c6110c7b84f118a5215fa73bc46705ea056209ec117027a35ca6cac2551ced135626a8d948cf30ddc0178f110cf1325e5948c8982622bf263ecc7d192e0efc6444f9580ba0672702c0171c093e4e04b81da944f0bd45134f91822e0b9c0a64f71858e25744d0c9a10d09189616986010bdd1696235860c8b3b1e6c1ce8794876b1e5421f87970d961b3c7b883b5073a33bc3cd451b8a361892295c52b0b4a17c21e4ce810b3a0f227c7c0631e113e3617781509de70bb44694b3581d22cd2358c0530d6128062218a0094ab0bb452a44b7896e3bca7c5c2b9009e13fc15481dc8ed3359c3b443338666372c0134f8982c61b826b4c45b1ad211ba7c2cf8501413e1e16685de9f0b0074085476388d61d8a00ac015001602823b1c7630dc13e0e38785970e41130e26183369db7029c76d4f81802a002c04d4f7f89d2129a4e9c37d13a53df614083f49ef7036c0738aee9ef30b5c2f84f7788b63aca7bac0e7129d03e607c810a9ed305dc7b44a3385aa076451981dc9a0b34146d14f7380fe0afa7b8c4430f393dbe15a823306d11e9677287a49ebf11ac7af4dcb876e372a1dac4410f2508de11b83b4933b050c4ce4f6d8a4e37724adc95b036229ea7b5c31f0942125c2e083f49ed305ec0ec4f67898214ea6e7c4050fc91f5e77287d6897b12f46e7853a9ecb04441fb4f639a86177a7b0c441087e21a27afc68308d611fc3c3422985aa08a27aecee50f1d3d6e16b8ee70be1234e22d88d295d703a45754b2188a60dfa58bcf5b1642068c58b4f5b8356069c6324f5985d605327abc34f01e53d5604a80269b9708d46e54f53820a0f827a8c491093e14ea7a7c4c119c13d36221844110dd0ed62d183b49e97110c22087f084cf099c5f943d1820e01da1e7c3d1079d3d2625f857c9e8f110c21f887c9e8b0ab407f4f4390b605a44054e7185aa39c27a0c16302de20224e9c4bf13a526be11a82628c530b141638828829b1174314814c849f093c4d74f3f88d605bc6b587909e7b130c2d64aeb81c6039c5754f3b856a0a9c1314f3987e6056265fc06100c632fa4ffcd2313fe0afa687c1e903ca302a24ac495091216b2442cd0f044a2212687c7a1041e1e9a442c211111d1e7e39f82c71a1d08861108885042a1e7a110c20904421e8276dc2eb1e1928c622e82e11db528165028a309e6f13b42be469f8d7e33ec0db82f70d3d3cd64b88eb91b860e0a2f6c4510b3e17b24b4c3b312d13cce69385e091b3164446c41b5845e06d2798c18118ed18b6173862c9d6b) (q (ReplayFast.packedGroup 6 0xfd206ac1a714c500be59983dc800f000c543800709c60d4c017404b8ada158c566400780060d1c1a9806f09fe2a1c264897105760aac0ee857d0ade06c40d38a5b09ce256c6ca8aad159e2b34568831300a212b41c584f70b0a0cfc3bb8e9e8007000c26d800700de012c1b283eb13fa04bc50b404b8362001a017c1b11f4d000e003806f06be001c0018a8d005a3eb40bb84bb00962ac425783710652195431c802f0386035455a819d0abe1ad206ac5631be500be0018a8d00962ac41b88007005a12bc194865109760c442eb85d502ee339c7288013094e035455b825514e9001e7d680030bae0aec2ea82ab02ee001c25d84db151a258c672802f00962ac40ee8371033a2ad44df848302e106762eb85d509ae129c3b685771575012e00184db1f5a0f442bc8aba805f000c00384db1f5a157c2b783d11561001e001800712c6000c556804b005d05c61c789c08097000c5568a750006012a017c1a914a5001e0bb802f02e2001c4b784c1030f164c7bf4007869e0c6c7d685d502ee2a240c385c90b8e2b6457383d1000e139475b41878636175c21b82bd085a10940bb8ac1158613042e18a73158905c6017831b0bae17540bb8ac909820d0c253402f86363eb42eb85d5084a10cc0bb802f02e2061c54a8acd06e2138425384c5159e0d3c55f83d9077e2afc2168425142e11dc2368932830f061c54e834f02ee17542eb831b09c2129c2628a90830f0d3c0bb81870b2613141b8819d15c21a2c0bb8593098a27345618fad085a0acc2128477143a340423688af02962a146a38a06833b061c02f819d0b9229da0cec42d0866351c78541878636175c2ea8177030e138425384c5035229941a785c914ad061e0d48a6282e300bc18d85d70baa05dc4b5897309c2129c26289750163170c2e4897707d2259a017c02f12be0dc44b585630a7e13fc7d682bb056602c42be88f1033a07f44ad80650d5e3ad47d28976805f158c29f84ff1f5a00e40b884a90afa061c1b88679069e0674158802f133613142e489a8833b14fc15d82b30402155c47881e90339061e2b1853f05760acc0c382b10402155c0d48a4e830f13fc15d82ab03ba26541ba81c9119d00be0018177005e00e40c581c3085a0c6c0bb84250bae10dc15e8a7309520dc42b086930cae1aa44d585c7069e2ba20b8c56309fe2a541b88a950a7e3eb421284330afa0d3c55f8171098a2b3c1ec83bf126905c67d6853f056605dc2c9898f14b634d40f388f081ab132426b84d909ba2ad455c8a5309ee16140b8860e8163078c0f3855712ad012e707830f1f4100be5508f9c800f175c2e98f6680070e4c7d685d70baa05dc003802f0976135c25380131ca2012c2a9801305760aac2af857703ba02c41b8800313a21a2c7d782b112f502c62bb8ade8097175c2e985730a6500be1c9802f06e20dcc0258ac9039e267a025c007072600bc1b88373009602c40e78575135902c61c9802f06e23ecc0d48a7f14be383c18780b30b862b62025cfad07a22b2406a804a805f001c1c98fad067200bc1e880b1009602941af8059176603ac1bb899e81633eb401783d1000e0ce415d82ab0096035404281dd06be00e4696818a8097175c15d82b30aa6156427181fa805f001c2af802f0162073c2ba899f009603544bf40b1805e157c003839309aa2b244cf8003138a1a2c52d81a7030e25aa001c4af00a60e3406d83ab0d82199433180030d1e194c32c8623000202c424282070a211356003802f0abe035426a838d0d6e197433380db075513560ce81b1129226ec707830f139e170c4e640d58d1603540d481b112ae061e02c8de281ab06a44c6404b871a1adc32e866707560364512402f80960e4c2af80d5005e021400380e30b060ddc0d886a903521954310866707560ebc2358db509aa1a2c2718fa313762a2c01c828b030d13567038a5e86ef2b244e284af06ee1a2c3288a5b0683196426a404b800e15d47d684c1000e012c53681a714da06a44b581a914f60c3c5998acf15a627947d88ad081ab014c1c680d51c5506764e281a9136d012e2ea868b1bee1dac1c689d0800f0e4c7d685d70ba6012c0ce855f06822b5c0e784c10a76269c0e180e3000e0e344e5850112e6153456681a91506298c1878e0f15c515362bc8ae48a030ce421684330362069c5668a8314c6375c4f983fe8683012c1c984af06e214044b9802d0652194432c8341034e2a0c5318b611bae27ac0958a02868325cc56684cd068114061c9837109fe06740258fad0afa157c2eb82bb0baa0aac0bb84bb19ca26fc1c689cb03ba120e01c82b181d6368a0cec04b06720e4c7d685d70baa10b4219817707a22b5c1b8819d159a12ec2b7876d094e136426e8a63034e25344b9419d8726012c7d683d115ae0dc419c84ed0ada24bc1c6835f139600e40ce84890316016415d82ab1bc607720cec4ed06720d7c216843303522a0c5318c571c1e0ffa025c3931f5a0e2c158804b0d3a0f445648567125e3eb41c9833905620e2c025869d07a22b242b3835f06e6268c241848905760acc32f805d033a0804268c0eb1c91120e1c983731f5a0f444d18425086629fc5998d9507c2279c56c83c512750f462eb85d31e59012e7d6839306720ac41c585d70baa10942e9843302ee157c1e881cf098214ec0258eb70ed60d7c1b989911666) (ReplayFast.packedGroup 6 0x129424e848f094217ac4df83a50db1195662b83048bd70e5c1cf86d688231dfc3b5850d0e790fae15d85ea87d3103c1f4437780060c6c5b7838f186d0ac604b838080070ac438a8003089623941bb85750ce5000e381865507d623941588715000618141f48411091e128418c85ad1f0633a41b88cd48cab0fac47282b10e2a000c302849d092e123c29d8e910ab90fae47282b10e2a000c302849d092e0b4c32a40038d32197c1f580030d31009600381d680070ac438a800307d2104401288e5056203442af831b063230bc61e8bad00620c8462c857318a61ac45bd868b0352303a001c2b10e2a23942ff80028d3b318c0d38b148d331b3c381839b0e11170e16885c28d1f02fc549466580260084050461185f632ba158c2b10c22197e24b849d0aba195e17d80bf195d18467c486110a7e102432b82ef0a9a35a232bc72d072e1ca2158c61105621b5c1cb86d8856318441d282b0853f059c14f44c5859e131232ace650ab918e664781a918d9188627f8a971f05184624e8497063a0c64308837f152e107c2b08e530e1e1b9c310855d063e3e22310c43d083e1882311c0a51abd188629f849d092e157410d86fd05e6100c6b482ef0c421b8218fc0bf063d188605f8d008c231844472852909fe11b429f87210dce1b8422182cd1e66342a308c8e50a5213fc236853f093a125c2b087210dce157422d8443059a02fc2f086b30d7e17ec17183c10df9183e1b98371168917ae00381d88b870efc0cf8d248b27001c15d82ab03b115b60b686ce8ac739cc33e413d820604f22b0c6cf073e1c22184c28b0611153622087028a671aac2e84511800e39021f0c10907c1140616c85270bd511b6229846c89cb02c45d244db88a2135630085271d9913262938988898b0a2c71644a998d6069c58d448582de1bf2241c2ed1ad111c6023871a88db0c7418c8ed687d30fa423e85ff08da000e001872088db0c6c1f4847d0c0a371c1f5841f1dc63daa1f5c6e102c21bf21f4c9dd091e125c27a43dd88ca0fd21e9c1ad034632821e8c46507ed0f0e1738a6e87830bd465743bf85e6361a1b0c4530e410ca6200843d08de1164384431f85f63402023c39d0e11000e001804708961c0c38d83990e11011e2ec8361008e123c2508dc7065210442d68f831439011e23e848f0942104418f40038bb2123c25080470006112418fcf831391000e00185d906c20c7418f846508750e4e1c58d5e808f17641b08003008e0ca4302848f0636004c18c835d06b633940c687090dfa0b1c17182ff0c921afc52a8e610dda344c37b437788963ba2023c3290c0a157c235831b0632011c1ad85790aee30a462a8bfd00660c8411286fc808f0ca418d83190312308c5fa89dd0966157c2bc8c35038e0dc455184f7145d000e2ec848f0636128418c842d000628945098a0b008e28641c585b50ee616b42cb8a1c808f15dc0234361885e123c25085b51f0616b450d417382e605d430843478d7e295219fc2fb02b10ca623984711a2d0af6167830a85630e7c3b5427786ea309a0cec19d0ed60e8c3bc419d872e0e743b64187806a27e20b8c2771c1903561b082f71e1102c60588ba1077e2ea2058c3c3078230aa02bc44908ed012e0d68c16808f06b450b402f8eea1cbc057874c800f000c0238355000e000c543802f00ae139c0254057800e00bc3ff8a77005f015c0238003098e1094219830f005d015e2168003008e0d2c1aa8433150e015c0018971000e13b45e280b11c5e15c4263804706960d540d4804b14a6295c531830f16660e2c53282bd13b502c62168003008e0d2c1aa843302e22a1a025c1a91495001e023800700062a1c2638971085a1094219832906ae0d545648abf00960c3c5998acf07ba27945e283c30a5202c406a817189be0fd206aca5b05760acc0fe8acd0ad6079c47e40b1885a10cc02bc4e707e9012e023800306ae29ea023c0030096011c02b8fa900062a1c55684dd034e294a02bc1b1008f000c71f804704aa012c4b1897509b602c44b540478096000c263817700ae258c26d804680af012c00180571f5229d202bc4ed12b5012e0018a87009613744ad8003098e2ccc02b804b150e137406a89e5026a285a06ac1b100af0ce42eb800306321754263804b1b1e2a1c27384dd000e25c44b7896b12e625dc0e785710716251407180570a522f141e9836280af03d43fb404b80062a1c02580570ae215ac4b584d712e5015e02585710ad603540018187150d012e0018a87009605c402b418789ae3e9a0b8c003034e296c5258b6113b604e41a98a5680af0aec159895712d6135c0fe89730716079c27888f6809706c47bf4047830e25aa003c00700ae011c4b58f7f00ae001c023896b000625c427f82bb0556077454384e712ee256c6ca8fa4808f000c543804709be0ca4216843306aa0fd2023c00312e213fc15d82ab03ba015c025857d0562011c0b88874808f000c023819c85630ca41588ab486530d2c00142b180ae13fc2be804b000625c415d82ab03ba131c212843306960d5455482b114ea0c3c5998ab713c20f7415ec3c312750ac6001834b008e0e3c4e0819d80b238ca02bc003000e2a1c26484db09ae13742b7835700ad05c61c6838b1395015e4b1897312ae13dc1c581e71bce015a003c00700de000c54381b11f520d8c26c842d0866))) (q (ReplayFast.packedGroup 6 0x1ddc3728779059e0c0c2d781090e820d5c1ac87830f761bc23a0c4ff0b061d0438b478386ae0d641ef47798ec605ec0be82bf09fe10e400c802b084e004400f80a106fe05e40bb8ef88213004401181088eef1b9418282cf02f2128c0bb83611d161bc40c081770ee631da397c17702f20d84254c499092213d21f0c76307c21cbc1678777092205e425181770b5e12a23bbc17902ee1ccc0e38b1d034e31b2397c30b07c31d8c0bd817d07c20afc369c17702f23bda1f0c77706060b3c27f8179094605dc1b08e8b02ee05e42548011003e1b4c07a80a107c21cb6396872e87c30044011844f065a0dfc21883e08e5b16643964763809e348c3bc878289531d8c25447b5817e07ea3c1c4a309220b3c2d786e50f061dcc0bc8177030212a23bcc04f1a460b3c24880110046128c3bc83030f6a16bc1ab835902121e0c37283df0f7705dc385818118f91ed60278d230ef20c0c3c187b50dc91ee66418c648f6b06043d4c17902ee18e23c1c2cf0de11e0664681a918d51dfe63a81c516ad1de6186849f092205e40bb8361093631d40d18c9c8eef004400f80d101362baa3bac0c716691dce2cc871c8edb004400c801f013600aa3b5c17b02fa0b447b48069057d1d6e3ad85990f091b6e3ac85990f051b4e36d85990da51da629882d91ed11d8e0d581a316491d763ae813702762bd23aecb29026a2eda3abc7570eba04bc09a8b968ebb1d5c57b812915fd1d5e09b813b02622bc23aac12f17c90ade168801102f605dc00f82b71ed11d36324846512d11d2e2258e8c8d4305e40be86a08e831c7428386e48e7b1be40b286ca8e671ccc2cc87408e7307240e28bfa8e5f1d742cd87808e5b165c3ab426b845e09aa394c5bb0fb519e665d85c5199114163f887b50f7214143dd4201840219e40fd472587520e7c45a47238f560e5c3d447218402359c35a43eb800e0aec1f581d70aea1a5238dc2f51d951c5660f8c150b8e305a28dc1bf0a351c3e17d80bf02a91c261dd811b07f1185622d843f0c2a3a021f4c1b707d11c0e0db8d5307d307ec69083e903ad19ae233866a8dfb0b8c46946f784f6271a0e9c1cd03a60afa376c07b007a000a373c5a916051b864b88f4f0705043e26f8d4909f2043a36cc43f08dd000e0018cd88daf000c513433380060cca367c0031eb51b060018a488d6f000c4ff45ed800617b208fc003023d1ad60018a108d57000c4fd40b5800602d234cc00314291a5600187688cf3000c6fb466580063ada32fc003130d19560018eec8a43000c2904621800633ba2f5c0031dcd167e0018ea88adb000c6ce45618006167a087c003021d129e00184a6804f000c01342958886116c469846f052a3d8a24ec44308b612721e4c445079115367138287033112be0038a0a894b349c4b044a1896a126e2bc8534892f001c0d681a91451123e0d681a314b5121639282070e4511b600182f7036e08cc6898a3d028e3e2c7218027197e3bba22bc003011e3d521f4c003098237da03cc00300f200aa194c32906ea0dc45ac432996ba0dcc668431b9e8621aa18cc319161a069c6034319836206a4582418982c62002028ca5519ee35c2023c2331499000e02386fd044a000c367402185860bfa00dc2ed0a9635a2009c2fb1c9d000e1f4804700a2183400d8715008e0144305846d091e06241ac84011b6a11b42a68003002600842be84ff0bd2149c0278d170142115c078846f014a19ec67d88ef08d21b820c4c31b06320d6c2bc800306360c642048c43184a30c4620838b06e21daa028c7150652062200dc3e90e2a0ca41f4801b008e0344001831b063230446098b071842306c01680510c1a157c1af8579071630641b886c08037011c18d831905260a44242835f06ba125c2bc80f501e6103c023801b00260084305846d01423b8c06781b705ee145224bc31906360d7402382911dc6103c38a87630311123e19487148313000c18d8c5d031230f2242c497091e0c6c18c84f506bd0ca62428047808e0ca21c0c2f1070111c622d8694863b0bcc69a4047808e0fa42b08714808f0fa4023849b063a0c6404b8d4c87030a2c1c4437798ea06ac59643619b1606b40d18c9a809b069c60640478dce011c02683e90ada1c52026c04d06530fa42388714809b01341f48715008e3e2418e83190c4a1c84166836108860ca435f86b3094218842ef436185ea000c24b80bf040236440ff82a70ca90ca63848a550dd9011e02683e90e2a0c7418c804707020e0c6ba843d08a613fc22d870f0806129423740479bd6011c38d831b06321c24194835d01d60d82194c3e90e2a0134384832906c3000c1bb838b071a2dda194c31b063a0c64075835f095e15e47748a9706c20ca4387867d059a2b72257c003063630f41c58c5c808f0fa40238714894b19f467f87210943178416686e6893b18542f04411881211ba0cec4af0cf101361f48715009a17ac36c83a50ed501361f48715033a013420883590cca03d2208c003093a123c2c0857d0c0214ea026c3e90e2a0c6c009831900420d6c02682d3033a128430080a101e2006c0108e6506160bd4067404d893a123c29d831906360d741ad8ce507d21c540018409009a10441cb8739094a0e2c0e38c7e894b071c643404d8006125c18d801b19b6335c642838b0e7a06040d18755009a328a250c19d0abe) (q (ReplayFast.packedGroup 6 0x37c462f435581a200c4616868b01d6316c5a4856b071638aa018c03118a2159c1ab8b108063132c01887110ace2c441aa84aa8acf00c40d88c510a1f06ac5ff8b61183d13de0d18bfe89571724623403189560d5401841538192054c7b94031806231442558c4709ee2ffc60f830f0b92317a255c4ab162113de01881ad18a1132e0d68bfe895700c4193c1b118a100c65d5835706a62c4409c8c46800b1a2c62d400186e213dc2b384cb09560c441c58659000235ec4c083270cb600140188bff0a1e2eac388cbef18bd19661c586510677196419d470984aa3372382c1450b3e3e2a381ce3f07051bce17b81b703f6064c2e982d90de6167c37fc1451db11bce16c85d305ee06dc7c58d610e051bc65db812b1651074e00381d28dcf114437346e9828629e2372c05d1c911b760038b8e8d9711a4384452b88a614aa34cc4631f1905f6157817c8c3f12ec76045af8a3e2692264c00713e112a601a8950893f0ab47b7448f82d228c2173c2c91271091e0038246849f001c12742b785ce24da0bec2bb0d3105ee1788690821308ec2c7409d97de076a034c9a108dd007e16c85311d0500463728011091e01a2008c09d0dca007c00882d10e8100463a0801100461ba473282f307d61d0a00fc09d003e1b940bd873502121dac374410982121ba20bdc17902f60a8c30f86e882133c7c0be409d8dca042415b86dd0df101a616c806901390ade37282b7091f0b643ac437d812e297215bc48f0dca042437c417d8e7a123c393409d82f605f404e876c82130b447b484ff009e0adc1be857902f205ec0be817702121da415f437d82ee05ec1688f6903ae0adc2948e6f06160bc4379817902ee06443978c6d0ae606ac1be80eb164d0ade168875b0e6a0ada00fc6e5093e007c1688f69099212a21bec37d1722079465844a98b5e33d424c84a30de612a42e085bb05ea28843b145af82f605dc16881d70922128c37486f1056e1cd404b86ff0ee616bc3658711072e1c12365c60518c10ade36582b704321c5a00fc6e5003e3da416c8741891e1be200fc6e50df21d0400f848e8edb174c79747418a4e123a264c527003d127e26486e502f2127c37c831d0e860b442e985930e6a15d43a0476b82f20c7415b8f1a893f1b9424f849902f21dac18e82b70aa51dae37c84c98dca05dc24782d90992007a311c17902f607f40fd853f0c451d3e4b288ee8e8305e460781770346300239ac49f092205ec0bb81d7086a3da204dcc2906e2315200fc01f0eb61be404d84850dd21b7610b8716803f127c24c81790aa6007c0ff80a50e2e1c1467c86dc8a8b343c3a0401f8032007c067849f0932154c2a2472f82f21ea42b4c1a3035a32aa2aac6f902c21b7204ec1790932124427a872f0eb6127c04e875b0521027617b8555013a15a40d68735194d027624f84990aaa05dc0d181a9191602740f382270e9d15a624f84990aaa05e40bb8c6918ce02742b4820f0e9d1d960bc81770d3b1a740d181ab163d1d6e24c849102f205dc3ad84f50eca1da618083608ecb174c3b1c76b005d1d6e169830b1cfa0bc425184990b82127c2aa873519d61bca04dc09b0d951d662938f688137026c388839f0e091d4e16c84c88e870bcc3b5474196d2079c5bb473985ee0a2204ec7650a861d1a04dc09d0bfe026c22680d10032007c23d84670ee9027638b83a10e09026e0688011003e026c3b4809c8e6b1ba42a187168a8b1c5c37486dd0a8a1c12399c44d1b4d1c767b481e102111c2e0918dd080d301a47b4461f9e3607f2247c61f199a0b8c38e82c70e16123c51c81610b761b7477186f28c3f1c7417e861f07c21c42396c1a3035a32a236dc40f08f91b4e39c8b450392071c59c45b1845e3a4a29bc45d1ae514d62048ee48a0f23bc6cb8d0a89531b7406b86f2893733fc768449788ba1024221846e891f1c2c3cf871c890b05e40bd82fb0f6910ce20286d887c310247b8402f894600bc17884990b820f8417982f50032008c093848502f205dc2dd811717b6068c5f043e1805e0bc437943d988863e1a1bec1e903ce2e1a017c491094600bc2e98425055610dc1f085af091e125c185849b09521cb41be83d9137a1dbc1cb877a87b300bc2e982ab0616127c250810886fb00bc1f084910946174c2d7848f05560c2c25485990e5a10dc212843302ee0df41ec850714750df67a8837d1ae90f662cc85d30e5a10dc21283d90a0f14344de875287b305e40d18a5e86fb3d441be840d07b112a62e9849f02ee29040e38ad9094206b4567449b8922128c2e985af02ee1d6436d81811481125e01782ab0616123c1f08491005e174c24f86050a6a126c24b856f0f09126e24884a30ba616bc216842515b216c439644978922128c2e985af02ee141c3ad81c71481123e0bb83e10922128c01785d30b5e1ccc5208179034629921f0c02f05560c141f0828b005e128c24c85c1092213d40bc8177091e29b40d18a46891f174c24f849102f205ec0bb8577093607f42478a3f1452290c0f385bb0e85123e0bc81a314d2297c2dd81c70e690f86017810982f205dc24b848f146d00be0bc801102f600640be801f02120b4c15f804f00561db427f80a112da189425486d301d607ec00c802b01d6013c27f8439028605e4590835507c21024017853687c305e40bb88f282131244251876307c2) (ReplayFast.packedGroup 6 0x11ac6b58d2505a206dc3ca828f049e075c04c86eb872e1e4a36fc5bb1b5e3ac2344c6891e7d1b5e107878a864f0c9c63646899dc611a417a8159022205b43c5878f0b763ac40c886888dab05c430983fd03f91b460958bbe8d9f293433d46cd8466065439c46c18526293235dc59b0ba11ad66b6895c8d4310245b8468d8a5a147401742438b36040c121468995361b12337c009090d199627785d080930cc40244661859a17aa309c5d51ac107960f28612890f0794243464583ca1912004c1e5001109ce17982d1036e09cc692465f85f6050c29482d5036e262c72b89df0b2602641fe8a3d0e4117b60818bc08b0b17b42ef44ad83ca0b3433d867d0d7e33fc68589611f0e17842c284cf095a140c344465b8812255232ccbf90cf5195620484430629194e764819900ce364230dc4ef0c363b12328c485047118b605283be8c47349c75846218c5a35ca307c44b128517ae7368d430865179632482fe8b8b0ff46f6458b858e397c6788ea6808f0bc414580468acf0954679456585a612622b1c28b1bb115861dc8a0e8a4317142ef447987ee162c1fd41e583ca148214cc2f508d20a641e0431788d20d540ae41e58812079218ac56308dd0c4e2aa8156856f0adc31f8478853312ac0ac41e583ca1c4c14c84430e3e10fc38684410e021c1c1ce82470e310a660f2871308b60c5c18a82990aca0c4c36f814102c637f2189c6cd0df60794389845b06260c5423482f50e0e340432b80a50ac21baa2b2c70703ca0e7c389429983ca1c4c22d829903ca05bc38945618a96295433083948aab02ec05b8026853b02ec76f4299862e0c54237829d0cf60a6420e429d862e0c54034829d1bf914860f287128a23064413643cb82060f2a23cc6c512c11116685838f11dd104e226860308f10f2e2cd83ca879316a468e43c78896369a1dec44d0bfe11e2188c40f006636dc23e41e58792079439581e50622119c2aa85b50efa1dc4203851083cb15542b083bd08ce0c7c189831508be0f1c3a88a550a961b14363863f0c320e54052868d1a320be408887610b76079413643c7877a119c2da831f06223b8c1e386c314aa39843a243c799fe1cfc38643bd87920ef4207871f078e1b4439583a11d361cc21e3c3bd081e1ccc38f43bd881e1b34188816b05c60ef4188879f0e190ef6232831102d60b8c16383bd08260bfc32486bf1cbe3acc2db8dcd0bca15821dec31102d60b8c16382ff0c9633fc2ef859107660ef4290839b0e0d0c4637d83c906221b7c38d871e86230f2436f86fb0ace0c4418b85650d9a02fc38386eb0bd611142038597078e0d1c33745ed8b22178427f89988acf159c37d45eb88ce16d438645678ace1c1a2f2c1230de9167e3028f028acf0e842b0871912860e6c22587008ac31b7c1e4c3c90aab113401943c98db61c7c23185610c0a103c0a0871908ca155436183c9088e3ab438045618df615842228ccd0e1915860b08141062e0c5420e86490829155668487068a431c0469f870c8a230c4418b8597088a361439f4415858e3bf21e6c4691d1d0f2e1e5841507990f4e1e987b88397072c127450f8922057211cc1b7054a08e40ec8d21007e009a20cccfb0d7e1d3a1e4c315062e190a0f9c4051d020f2435d84190c8e10ca0e8c1d103e513e601e8f17021513de2218e751d61132e17182c705fd12ce2948d408023004437944b180221c12255c0110dd9043e008810e88db004423644578022115a001c0110005129e00886d68667004419944a380221b3a24cc0110bd9047e008811e8923004435a4485802219921fec0110cbd0d560088654865700442904247802218820e9c0110bd505e6008859e82ef00442b0402f8022129a013c011004d008e0b18f908033074c0c54011865600bc0bc817706c2091c24c84910032008c27a80110aee1a846b382fb024e1d941a8835907f500be0bc817706c2091c24c8491094613d42bb80111ace0bdc2e0401180220ff40e1802e86570d5419586f887fb0cac3a3820700210d561238499005e0b4438e824706021d8a1a0ca2d086235f2195c21b00210c9e0d58b2684ef069c58e4247848e00bc0e18010848f091c0bc817718f6068c64f42478022086c10e82070daa1d1c242872705220bdc2aa862283e7183c59f41d18c1e09da0cfc4491ca9067617d876c82a70f8c7be40d38b0213e42c14033881e371a018c1830d81001601f8da2800300140008b10800b00cc1934001806631442658001016600c4606805d000a316c50f8a21039e130401c8f4f1692063428883d7039a13a460f8c3b048e05c46e489c703e62de2018c03303523142002c03318a2287c51081b1035206b45888c0d17fe307c01c83d7033d00060198c51006230b40d881a9035a2c446068bff183e00045a480d3033a00145bc4001861e317c0198c51143e28840e8819f18b6000461d834f095500060198c510062000461640c58bca1cda026c2391d9d00ce0198c0d09ee01345888351187600cc6068031185a307c5b0830f1756317c25883410ca10136019804c80ab01840a980c4806701545888033175604ac60f8dd717ad015602a8bd700662eac0968359188d01566eb8c1e806700c46168c1f16c22ffc25980331bae2f5c2878b1106b2017401b8c4706a201dc61d805506aa2de41c6833d0cb6194c19583fd077a))))) (q (q (q (ReplayFast.packedGroup 6 0x37b4291857703b238fc705451d9b620efc13887428a3313a400d805f19ea3b8c328868908d6181c2e985c31772368c2fb44e98036017c32882f3036e0b44344846b1a4a13a428c83e5049e277c4c585c51aa91466692865105e606dc16886070ba6170c5dc828f049e3a82274c05f0036349432882f3036e0b441e08491000a0f941278a3313be22a44c58d550aea14642bc802f00820c74274835e87cb0a3c692400580360f04060849108d20bcc0ac81b705a211ac30385d30eda001428e852d07660fbc2c683e5124a22a41ae4005836e0b44002451d8bd214746b2474385e606dc3b687430aa2181a3a1c2f3036e0b446a582bf0aa615d42c94741836e050c248809909160a3a2e1cdb10b863dea37ec5291b6519460278087011313fc044423b8476065432845af8b3622ea245c24f03ad11e65d98bf083f309d40fc405f8036017c065846905ea2a7c7cf41cb896a3aaa072c34309b20fea02fc01b0d120b4459a8f7b07820e7c1d48741074a1d0c072830505e20b6c29486011c922abc02f848b0aee0d64279835709e216bc0e58479005d122e717853f0916103437e448b88123052072c529006a01741808e3701ca15dc1ac84f306ae13c42d7802f0772072c1a883f68397107c6e940e597e2039471781cb091606323a1c21111d91d0610888f680bb017403b4721856a03fc2b6409d8a62027468e471d85ea3b8c14783048e37123469947139dca238a388ca9314d60c5a37ecf470dd710246b443db807600dc1ed46b580b6017c7474693912a3b444464109877204220d0c1a107ed013608e804c821316f40844055856a0152002cd41000a0762007c01d001e3cac18b465f987e06a4602451f8baa147c2c944c38076130a1f3cced05ea11a40a18159094e02041f345f7836e0b4474a8d408bc7371458345a5873e0ea443a454f8912388a272c4a701950f162728c45078a30921e6c4210e4e39fc1fa429f83ba13040eb41f993b200ba0e1c2cb10c902ae69c85e28037070c3c8854f0036070c35a8689053e14a451283cd03f202aa1e6c29f0a9e0f340e187910a9e006c0e186b50d1211ac14f85290b4a02ac53081f88b4b006c14f826f1e8e070c3448ee3073e24343888ee48a9f070c3c881c30a9d02ae06580ab16f5006e35a846b00361da42d2401b8036070c35a868908d61a4c1da87e50b4a100c375865f0f4e116c30584331dca114c33d87d50bee2fe2375c1c30d261f94201846b1b6a006c2d283b50d6a0b54344860b1dca1c3429387d50112344a349c01b0d6a11ac2d2898b053e182c68e85a107fa16bc01784f11c5d0a7e0e1870480371ad42d2874103861a2414f83b50f82373c00d87e2853f070c3448409073e248c473843f08b63b94237890d0cf63b8c67d829f114919a63f4839d0fc5153e1cf83a9124d02ae0558743114902ae05480ab111d0eae1ad803b06c5070e1d5854f04de1ad40e18689144a288c6898225076a1c822c7c40d0edd11b627885808757070c11286b505aa1a2423585a514c2182c1d584530bee11b4289c409076a3d721d5c2d50e1a149c1da86890112344c2048f5c86df074c2c741c38386100411283b50d12144c771836f0d121d921b7c54f08d6182c35a836f0386100411283b50d120eac289c45b08de19ec67d87950f1635c43c343ab8a5210041da86891dc61dac37585b70e263b246b4853f0b5e1d441a184f109d50dbe0e18401044a0ed434486fd0b4a09bc20685590e423174771845b0e3a11bc33e868519fe193c38d841503d21f2a0e1c54f044a1dbc3b8846b0c161a2420485d903860dbc2af85291882144c3498669076a0b8c1d58d690a961e2a389c5290e251dc62d2876f8d121024624476b85ba0b7c3df47699eda182a3b2c29118411d067b687648dfb08940ef454f844a153a375c3b50df9153e375879483f3288c4c5857f0a9e154406d86ab03f22dea1e6c46b0d121ad45308529089e0ecc0a1846908760dac234874106aa372c0ab802700ca10341e6476588d6182a3b1ceb1122d1d8677188508ea3114c25146b58d6a1e4435a86890f2a11643a882c3076a1d6e204875985c601a23a8c78d0d6b1d3c344839f07520e94421887510ce3c3c32586b519fe21c4768824710ed1ad6201843f0d691d3e1cf885c8e8f110c4324745887e217a3a1c0a711cd1d0619a809907051c4e23481571a02046c09082a3055e340c389419d836e067239ec2c310811ce6771884c8e2f04340ea8bac8e271c4c048802683ab07543cb41df83be0e741cb87ee83bf1fdc1d187ea830b1214017818503bd066e1b1835d09720cda036c06d0e2e066c24483368e6b049408e80268e670a346104731925624142cb89028e5f1ecc3e580510ff11cae3d68e810f451c9e2108e588e43102422d846f0d0a193c77287d509961f7a38fc53f1ad11c7622d846f0cf619f467d8cff11de1c6e3d687a70e7e1eca297c2330511147e297851f005d1c4e38980268e33110c21f87fa8e2f01b4725835e8a1f0bec28741f3820607ca389c56d1839163e1dc858e8e23100c491470d8a4e3482383c40500d1124623482fb1a02056408d84908e0b0e7c1d289208e0313dc3c746fb873a1eaa344c6891ebd1be62cb8e888deb058c3d046f39d6216ec73446ed872e1f8a344cee308d2050c34482fb1a020564060835502da) (q (ReplayFast.packedGroup 6 0x116422185d9081211bc772867b0cfa238467d86bf19fe07a46f089611da204442db838111b916ce03685b31dc60bb422185650b8b14d448845b387ce01b42aec2ed0886157445685658a961baa2aec2ed0886014420480d7092e3bcc0a689110cfa16dc0888cff07023b44483401b8ff2006c16684090939145e00287b680db01b41a9c397106501b603683e7072e0d4c43b43fb80ea03d21d1c0b7094d0d4e204845b072e1104237867b0d7e0d4c7718eb110a10d4e220845b08de19f467f867b0d7e3ac47688353100e33d440243539de616dc7ac811105b721441c0884283d333fc7718cf50d25079e35f8a55101906861658804821f06841fa406d874a0e5c3ca83e7072e170c1d1860105a601b4228840d1a92145c2b2834309e2160429f810f07f60444240880c80db0f9c22083970b860e8c30082db05a6102441982ed1de635a42db853f0b0215fc27884ff0a2e0cac02783b903ce0d640f4806d05e2184c4dc8e2101dd01b6036828f06a507a60e98a0e83cf07a40f38b8d1f1e329216dc60105a6136c26a85010a4e1024213857f0b0614fc46d84f109e635a42ae85b305b608a44ec43a387460e5c22088f7116a10241768f0d03d235a22e1c3a3072e110478084091dc63b9448d400f8e0a003a260c2e90dbd006626080188b7f1d742f143cb880e0f2a24bc163092d163e0b78f0e83870b0c0e1416582ca26d2268c2d90e19122e02c84d087d734940db82f31f160b4424542b385660faa2b1c5931361144e16c85270be11396221851280d3110c03444b7872e2032034c2c700d10d7e1af84e887cf0f9c0b784e5096e15161f382e31e9a151422d84e88a8b0b1c4374513858e13a6204806889cb0f9c0b784b710ce0f9c1ce886d05c61164418854b04121bac40f8d1f1ec23db439e44b787ce0e5c107883288f30e8c1cb88748833188c35643e790b60e5c42e43e590c60e7442e436d8586347a1afc2c511810c961e58325064619ba126c59b02063b1211ec1b903760db211dce17107106361aa815880371fac28687b6801f1bb43f040058036003c0028e9080bf06dc11d400580360014300800f036e0b440c684b30a5202640ec805f1a4a33d4384835e80bf1a2402f8512831b006c007805f0d1211ac044818d047a3b8c2b182f317721c8c53e81931b3e17da11ec51d1a49063602f801b000a003c04482f3036e0b44344818d07ca37644c589df049e0ff46aa81d9063a15e403183e309a209320c6c6011b6214fc0c641df847a33f20c6cf4b081235a43eb82e9072e1f62002c01b001e017c23583e71bb20a2c002818d03bd0f9e00781b700be11ac3038f2703bd0f9600d83e5001d022602780891f1500160a1801b001e0bcc1688741000901563fc81f30f9900e63c580510f29003e00d803900aa136c02f86890832003c67a84090b7e0f9c2218ef30f4a16ec02887d8801f106400d82f5001e11a40a182d107822b6c18289d719da15b42454419803600e402a84db00be1a2425b845b09ca1024237867d19fe106423c80510ff23b443e644e588861cba23cc7cb1da21ef220cc7a31da21eca1f3c7b301ae1f7a02ac055003600e41688f03061a0abc20c83e70a4e13a40ee43e780be006c02a8f0305e20bd434483e68833015401c801b1e060abc1688f250036015478182f500be1a24204871908b61514237867b0cfa33fc20c84e4860f3b2418342958a961f3202ac05f003600e43008689052a015467a83e788121c6422d846f0cf61afc2df8ef314aa16ec3ec4055852a006c01c82d10d12050c23482f507823b8c0ac8adb060a3b241f385790b2601544d843e788f20c6214ac05f0072006c20486010e321a2422d87cf08de0a5433d867d0d7e33fc25b83e70be6139478681e90a8b1f2c3e281f30f79139639587b2896f006c168871c87cf35a468582ed0f410a5677982950f950d4e64f81a7165d00e61a980390b1d0d4e01c805f00361a241a9803900be09bc0ef435388121c6438b855918ba0c34145856b0b8501b62ab8ec9138e0664005806700d9024601d83368073017c23580910c0e0d4c02e80350072076c29881de86a711ac048860700be102425b81df0ba6017c00d868908a60ed41a983e707810d4e22d8352896f017c34481df161606c468e84b7187d0d4e23785bd0cf633ec35f84710b8902462048091153e1512048c05f00361a2423583190bd20d4c0ef86fd0706026404884e50a8917a660281a7161501de35a83db00ed0c1e54983070e2117163fb87c91ae21ec22a2c05f0d121512241c5430905170e77287dc8b7f1e8406b87be8a8b15642a285bc86bf017c3448d4503aa04341af45bd8f920e743e1435f8f9e2ea202fc01b00be3a441af458d8362069c655451f836e065428f81708a331b445f544e98a4e14046ca8cf286bf006c02f82d106160bd434480cb1e3907e62de85bf03f1039607284f4849b0d7c1b1840d124908ee0c9823b00f20afa02fc01b00be06dc168868908d613a437e8d4103b209347718cf51d8638fc7058518849b13a400d805f08d61bf46a08099036e0b440ec82f30d12349424885191b3e09341f28f75049d14661df86e51ef5063637e8d41036e0bcc6f6809905a207643038d2d0a2a0632274c01b00be0bcc0db82d108d619442748d251dc633d428c851d177236241f585f70daa) (ReplayFast.packedGroup 6 0x2984014860d08da11e417b82ef08b633ec0a780a5064a12660de830688f30bdc0db832488db006c235806d00120c6c2a243e788ba1042014c06d08d6002400d831b07ce00a405f8a930833216c427881f058a0e967588cf11dc1038e2048ee5109d00a61f3855f08d601b4004801b0636078c40580e3074a00a4324885b103e0b1477e43a590163d341d243e788d601b4004801b06360f9c26882a10126023420c80e287cf11ac036800900360c6c1f3441985f602fc18b431b8cae0c6a1f3c01b00da11ac3058a2314c2079468987648037006c004856510cd006e036801b0012106432b83e68833006c00484188773126c33e432b85de0ee200dc06d0656195c00d40e38012202c06b884e8037006c002809f00121e4c0718b4a86570024433832b10163d34177840907731bac1c78f0c803701b4004801b0cae0e0200dc60100da157c004801b1e9a11b41dc849908f2035c48a447985de078c20480d70dd6125c23c8f0c8933035c46144798ebe0e3c256446d8a6a226a1dcc1b71e9a116c1798f150cb5006e40586011e9a006c2af81e3074b0bbc20486eb1e1a0e3c1d2401b88b6006c32d43a5926222b43b388c9088612b424b401b8d3e202a007cd5302f20b6469783e8801300242368479058a11040b783ca801311b4004816d07710026236800908f20e941cb8005001e170c00d4479874a0e5c28b446d801211a418f806c8797116c3ad43b185ee364a195ce1f00d90c965118cd303c900260048397074a1e5216dc55108d9080605c80bd004d017e003805e80530b6c5fc4009840200240148324849b0b84010881904462122014c20100123d0412680290d0a193c1958efd058a0dbe11388268657207410f886284030024126820108d63d043068764840301b40048f4108d62984126860d14460802126c00906de0c941b7824d00123d04204832a86df01b40048f4106de0ec426880930a4e11e44c58f6d066e0f2c60c447980da1d4c2938c191c7e0f2e1b88c10876311ac3058c2086df0934004829086571174220802308de1a14327884d1dc20b1440d424d849a12da192cf410812116c220846f0d0a193c40482e305fe0c8e1628800849b01b4004824d08ba3d0422086590821093612680091e821024036845d088211bc33d82db85261afc67d82f71e2a37844b08507037e04442db81ed032a074c2b0832b0946108420f87271eae0ffa150c5d305ee06dc16c84d10022024c04680bd0dfe009a126c06d00123d0412682f7081211ac305845d088211bc33d8cfb0d7e3c5428381bf03de15fc2c084f30a750936235860b14462894100cd1303cb0a4c61041759dca227209ec16308ba04f2004c00908f1045642b839d10a102b651e851509fe14b402789c313be05e405e82008053058c22e855c801313ac036800902c600a2004c06d09d60024014ce1f1029002622e84eb08821044036845d05e619ec67d86bf1e2a35cc2838961056a0a9c0df81ef0b6e002442c86011c2a0a3c2c0857f09e20dbc195400980da0bcc33d8f150d7e33ec28381bf037a0a9c0d985b317f20a2c0ca81930cf633ec6f08113022a044435f89611a1623bc22e8d730cfa191c22085c50c021264086804d004e00a40568409001102b62db839705b5002626786710c6a0bbc0a0824d06ce02b42a386430b0e0c9416482a102ea00240f2848707620c8c1e543258dc60c94411424d9042093443845c5872e21da2d9c45d05e606dc78a84410cb51576220841089d701b427585b30812110422d8ee508de19f467f86ad1da2206c67a881889d716cc17981b7081213ac33d83971e2a2032275c44112b9115678a8e98860f03c4079803501410a7e0db8d551f160a7c00386d480db0c1c036883087cf05b43c9406d80da0f9c17a846902b204447718307109e219c52a86c50c7e16ec288406d860e01b420cc16310150fc60b686f487a7058c4014307860e11e21a9c16d0f150c1e183835287730e5c3ca430787ce0c1c78083b8879f180416985010a4e07746ca81d8877316cc0364307860e01b41dc839710ee208420c88508773058c77184b6860f01b41f383071e0a16ca183c06d02c600141f382d1088211ac2ae83cf08aa0f4c0a182f508d22b6c0ac83c1060a046c2aa8179051e0c1c0c181d703b60aec11e85750af210ec1dc83ef07e213ac24243d3900e2054407840908b61be21e7c3e700da11042ae800505a216cc0a182f508d22b6c0ac83c1060a046c2aa817908120a3c1838183020e075c0ed82b5057608f42bc8263079e0f4a2d9c163096d15760b18ee319ea201440a8d3d03cf079c35945098a1238c209ec405027906d617681b483d30abc348406d80da07a41c0c793073e219a14cc5b702460e020f4c1e90ab201b414c88ed073a23c214cc299087e15742b2c39d10d91576497892d09ab150c20483df881a310a14cc2ed0aca0bb449785430dd507a6036883103d201b41f382991e023b8c48a84091e9a3b9214cc86700a2202a0f4c06d07ce07a426a83e700da0bb4221855d05ea11a477181590782171408d8a550a9615543618d6919fe10047c380750b2203d414c804101620f7c43444d580da20c42d983e700da0bb426a8f0112623d342b244d58bc610f42f480511162135444345e99262135446445e385da159443345b380da0f9c2d981e991da))) (q (ReplayFast.packedGroup 6 0x1b0c67f83d9066b16446a242998812116c37c87388417027414c820b001218942ce80090c4a1692105c2990012102416b820b0cd218ec2c887e314aa1b1430b8ee31d5e1f52105c005073e082c462429985321d3c3c842998012001414c8a55064b1b0c67f8317873e1e743c482cd07b239b42c88d450f2d0a663ca840902da21dc22185351de60a6442843139cbe214217cc47110e9070621b81c08487025c2948a2a813b02744158243013a0a0e421839d1091090e04e82831086090c0ce82091031090e1cb8840813b0a0c1078009048605bc17e846b05c607a441a843f07960b1440b809d0425090e0b78242854321ec1ce8870851b10fc27441bb85aa14a47888e850b0606ec6ea4185873a21da04ec2d7012e34741be8e85013a168412a81bb030a13c4204871f1c5d0a0e107878b041e096a137c3a9073e23da12fc43f0795096e1cf883284930e7c47c424387c220ea11ec39f108508d6221884a8427114c298838283d70e7c43841e985ae16a4722866c83bf1164272419d812e14a4381837c83330bac74b41919d72339c2bd400382b2000c680415d974a2e4c0998af2823f003446840f980ea01cc0134011866a00442d9801108a60cd468e8531012e057400f81db056a0abc0c880f904b229141c28431023d064619a80110307025c29881db1c7e394a0aec335002209bc306815785b2025c2988d211d0a041e0dc80ad81ea03c403980ce80230cd416c85d303be00440a180ad036e004c05f82fb033a277c1f481fb147a024c0bc84e300ce1a342878325083e3de2056c01103be02b47808cf5020e1b9c329893d0ab2055c5da8c0b026a2c8c03a83a30781041e19a82d9015a004417a830503be33d478081430ba6092412981b902ba041c253415d927a1564702819902ae31a40d58b23006e129a0abc93d02ae14ec174845f0bf61b1430b819111fe23ec27785bb080e173a0abc9130a5a247208fc1430eda047c0dc8354823f03fc2aa815c81f3024c4d940ad83be02b43368011023e0a442a28c9f08d2353c7698199138e019c1ff800b165e03e428c411f9dc60042056c33503be18342938f6d015a0a4408f85e70452055c0c18bef002211a40ef833504520b640f482af03ba02341aa8ecf062507a60088143066a1db40dc818c82af0cd4008814303be0b642e981d903b6096c11e809301f211a421d411f866a00440ef860d015a0a4429382d90e92060c08f825f055a0ad411a81dd0aaa023418b411f83be0cd430680111eda02b414885270e92060c289841f10aa0b6408580a3002e066408f82af03ba28d45ef8c03025e055c0758b1e823f0cd4289841f02b20042056c0110286077c19a82d90ba608cc17c899d13b206e405681d303d2060c384811f0712139c14141e983be004417c833502860b6411989d9015a074c2d385d3133a06e47b6852703b6024c08f81e903d638a40fc852e83d71374271857c83d308cc12b810b071207ac14140ad8ba60b644ce81b905f208cc7b685270a26108420f80ad0306047c0ae80bb0e42094c2a68282815b076c738809301460562008c1df066a0b642e9801103d206dc6ec82f3015907a60088335079e084c43f4011902200447cd85208023077c19a801119ea07a20f5c0171c4d00462e980111a2602f425841e99f36145c40841df83be07ac25188470c020cd428084db0b12043419a84db1e0e21542dd81e9177907ae19a81df05e2128c3008f0283bf0cd40f58243054221540ef8f9b096e211a0efc4d10ea600fc15081b7028602fc17d81df0339090e0f58243051a183442a84ad1f361cca256c335036e004c6978d2914a1090e19a8011017e18347cd81e483d721844238335095a278c2e182c3106e07ac22885130b22215443985bb1d4629520f5c4ad106e0b0c42a8879045e090c0f58632895b21842568ee31f3112b6423883705c612b401045c3844e21fa2d9c531012e076c68e8e3d061e03d21b4c4891a5a0da2296c3991231084e1098836879f180418681e983d20f3a28bc83700a221ca19ac8250a5a0cd43008e7d0a2d161e05c8eea896f0f0c4084335896e218214ec4570669046617c829d02320552296c52d10fd16066e18e3501d9046608c856588ae03c22b0c4070d75157675185f88a8b28d442a453b832223d2296c21f1049148606b8854852f0a5c30e4517840e20da16ec2dd02c21cea28ac5a91a8913ae0df8d3687070b5c4c2433587060e1419a836b004d0a2615f81ef0511132e6fc8288896f086c41244ad8c921afc52a8872894721ac43f839910e5126e226860308f511e623385b4831b11a40c6446d8c0639f220ccd2f1a5200021f3c0011a3631142e38c4e870315ac6264325845239e218fc29307620a4218dc8bf06c90c2622885a91bfd0936204831484630b3c1844121807a3e12071c63f0a21009616a81b7004a1ba2036c2310c8900a61ce884280371c3c18f842d017e0bec0a183bf1aa609cc03385511bd1003e16382e31ee2132c2f2864b0d7e33fc2908f768013003c0048380801f01b4004801b0052038c23682fb017e0554090811b152611ac18d800f0831038e00d846b005201b4004831b0c1a202c236824d14b219b47b080e2849b11b400d802908d6183403680090636298423c83250c9219ec1f38f6110b619b4126432580da006c23580090636) (q (ReplayFast.packedGroup 6 0x5cc047823f008e11ac0ba81b303a6103462441b3887e086c411417581ae0bbc22e8f0d1ad213a4052853f0c520b1428d8525103607fc0ca8750813b05cc235809d03d2219204ec06d05de05cc047823f008e21943a28525029a35a446981110a7e16dc28d884d0d9a1d42036c06d02e602747b8880880db05cc04e817508d607a4455822100d905d6157880900db0b8c22d832309d1008e221845d08de19ec35f89610b7219f467f8023059a3e1c24e85950a0601b20b9c40919ea08fc02382f302ea093c22e844308de19ec35f89611a1619f467f80230b72214440d8547059a0f642ca806d8d7e33ec0a082ef1e2a378468589610366044c267817300da1902127ccf502ea110c04e8535100d05d667a8175011e189406b885882eb023c312809d04421024772825e811f0024204823f008e05d475e824f1892023c1ac834f18a630f42b881ad18021b840758b7b071a249c10d88d4811f093c07a8175162606c462989f503563002024c08301f203bc05e8049004d020e0de80b906d6023c041425781f203cc07a80bd08ad05d62358317081211ac3068cf5013a05d422e8257087e0a8212bc46f05320e74772885682eb116c15781750db20a641ce8ee5114105d61578174849f093c19a8d451b02095c6104335849e11ac18bc5150c0d093e19a823f008e0c5c17b838508d6183404e8a231772391c5898c21034e06ac6078c011ac6093a1c2c46b0c1a2dec06d8f97044e19a21a9c5690c710cd667a831686270edc7a942eb8b1a2cc2125c5ab049602d216fc39f10ed074e0f4860a813b002404e823f008e0c4c06080c305d5027611f804703a6195c00282df001218947718335073e116404e4335881218947a3829912b90b7e11f80470cae0b7a175c40d1b020bac19a431788120c5a19ac105004d0c5e22d85a5076a11bc14c839d0f350c4e1e081d28613093c5fb42998cf61afc3b1843f05310bb60db82d51595074e0e982d7847e195c02341d385be102423581d30c1631242068ee300123d1c22d846f0cf61afc1898f4708b611bc33e8cff000a0c5a0e9c00905ae18ec11f80470b4e16841fe851b03a6149444f42eb8766354216fc2df0b4a1e6a16fc39d07521e520c2c18511050a6629a8850813b1e7404e8796829f014443a409d8cc21e22023c29902c6025404e82990012053c312840905d6117417684431e1a11bc01180af0cf6011c428414f812a053c204844305d61174786846f015e19ec35f80470046343448d414f8812053c05788770012145422e820905bd053e22e82eb029e18bc364820a85db014443b42df88de19ec35f820a85330274001829584de10240048625102a33d4004829508b6201c19a8e88852b116c40786f9100d097e67a88a284870e7c40641079a9e043a04ec00900063d0404e8106841310fc028887083bf0824410416980f6009a083c107012a05a404a840903bd05a6175846b03d2090c21f840302d1090e028892283bf1d1c17581699e1a02bc42e410782d20254001846b1f36077c0834221888620520efc809052a088412182df0412222c0ef8888820f0a54404825f05aa00147428097020d097e204825f05be0a6445d81df11650a6616f829908de11643cf88b6853319f467f873f0412222a14ac29905290abe21f880e853308840ab8209100108860028220852b14946ee88a7087e0bb414a8f410dd50a562a588a484bf110c21f88ba82d3000c14a83e502d2204c1f2816904bd0a5604a829507ca085c1f08882852b0a5404a83e50532102415742f9887e21ea157c875055e02bc4368441091d0abe43a80af091e10fc104887b0792209a14cc009012a10241ce82990a2a21c214cc43f09050a56001826f9026097e1ce880c84ab1c9437d87b0845310fc41a41bb8c4a002204ac82b0006097c04a83d30012189440181bb10760bc4119828b0d9e125a04ac00304be0f4c04a846b100608a430384c5037508a62048009052a0f242988d1d003e3e4c11482af04aa09bc0dd4295852a06ec119828b06110a5620481bb05e208cc145826f88ba20d436786d88377035c4164095801206ec40183f1012a125c33d804707e20254204844300461efc1cf8712812b189404a425f800609bc004882f08d63e6c12f82f91005097e2358f9b052a20bc0ab85251bba205c41a82c504bd0a5623582951f3620bc14c82f988ba0b84272883a8533089c4494295801211ac7cd8295079234742c88299044e20e214cc40911d623a422d86d909de14ca14ac82f0447205c111883884df096c3c5424985ae17ba04ac2490f95000e0018095038320e41ce8832837709bc2de409583760a6404a41bb8006025441580090c4a0bd40a1883b06a60014167844308b6205c16684090a6a17ac24e882d106a13fc11981c114590256001809d105d000e0dd8283052a06ec001819d0011000e14a83851e020bd40dd88191096210c52a800908860b343618cff0bc2177c73684ff0b2221145168a2b08560dac17c809500050e160dd809d107d0a560dd8383047a0ed417682950dd50e0e0b6878c85f310c42278d828417295417c41bb813a082c0dd829980120bd423483c102b22b6c05b811b06aa115c1fd41bb801206ec16b840907ca18ec2c8885d14aa1b1430b8eaf0e7106ee004846b10ca182c1f281bb103a0a6442f885d14aa) (ReplayFast.packedGroup 6 0x13601c832b03bd012601c8149027e116c1778009021a3d1c237867b0d7e012417681df1a560f3a01cc13f0012001401c8625009a0ec4137404d809a04fc004803905a614ac312800505b2116c034863300da0274413406d873a053a034c2ef0ba60bdc67d86bf1e2a17e428382b5057206fc2db8195016a05dc7124039809a00e4235860d03c90136002813f00120b640348625009a195c40788011026040c2cd861a809b01a4002813f00121894169810d08a60b646b78049087e0be410f8822809301341778009000a01b40c98457009101a609f80050d1e04342e98069055e059c404406988b601a4161858f019a095c324406985de001442f8745076e01a403689d5173e0a9415a8170827f04fc221845b062904fe09f8230835f0b4428f8d2482af11ac52c413f827e001470f85a5027e06ec2ce413f827e002412385a5076a059c3c8413f88b6055c09f865510f904fe0ab8f4708b611bc33f86270c2a04fc3ce415782ae059c21f81eb0769055e22d8009036a1d141da8625035e19fc3138156836b116c004846f0cfe189c0da81c10c4a055e0ab813f820604fa0e0c45b08de19fc31383b7027d06d600487910c4a1e6c33f86170529059e161829882af0ea443d40cd85de0a32053c635012902766c08d4502020f2204acd8111b23512034c00505ee116c00384330d8219ea02fc1b705ee184c1fe81b705ee184c69a819500be12140ec400580d20254002800300aa20ea034c069037602540e0406980120254002800308b6027416182e30b1e192c3268cff0c8e10cc41a80a71076110c03484010b09029e04a8005000602742c7845b0c9a191c21988350c921afc01c8222813b20bc04ac095019a06ec002809d073e077c001409d8012116c0028003047e033404a81bb013a06741cb80a7089e055c0b38a550d8606d4237840107960ecc1e0811b03e506d620b844302ea06d4771885883e7155422b83db01e9059e0028003019a02540dd81de82af001400180cd012a06ec33d86bf14aa077a053c1bb08b63d1c208867b0d7e29540538876813b002422d83b5013a055c23784010f2a29543618cff07f61e720abc67b0d7e055a04ac0cd08b6001400180950586347c2a5816683bf015443b4167874a1d8204ac09502ce002422d840903a711bc1238746812b116c0b3843310be025443841678cf61a1435f864f14aa163c42e415794aa1e52066c559019a10240ab88750a960f7a0abc54307bd053e10f8820819b116c10586c90c8e10cc150409d8f3a07cc3cb4005800a200c0028047100a01540028047100a116c002809d10120b0c68f854b10190276002809d04dd02562a5836c800b001406683b9012903360028009019a20ec12380050381033611482ef012a117441d8835106603341ce882f037620e2002c051000a011c1ec8842814f07cc4384005800a0144053887700120144312815703be2172053c0a70ab213540a740a780a208240a780a710e103361618706814f1014241409d83762052002c00501390156221845b0499001602a825b000a01563c5804700aa0332002c0cb000a029c20686a0819b01443fc83b90f99015600280cd0073091c00440058072001402a839f03d602540f988f880ab001401c8f4707fd00163c580510fe600e40288005042a015201cc0cd001200e4002862502ce08a412a41678812074c0b3425585de11741cf835f11cd033612a83e910720fc4066883307d30fc45408403073e029c1f48409019610345b8440387e20ffe204816687f70b2c2c243f18b7a01443fb800500a208343db43e9887e24ea1e7c3cf11050f860b18804852b0a543cb43d9877220321e7c81307730ee424b43cd851e0c321e5c2f519950f262c88ec4827b2024426813d10bd0ede081885e85b3025c29882d91a410ec605f8118811f00242358f9b100a023c02343a382c62052047c08f012e0faa1cbc0bb1b220e2602d80f2870b13fc79b437d8a520df417680971cad0dae2c8859b0be2114442f433986723d9219ac16310250a76227829c82bb1d5c0ae432585ee384a176c19d1e69024e04982ec8647058c29b4279812a237a023c23f008d07e613c81f88567107c1e642ab85560aca18bc243103502ce33c80b285bf370c71a80f482cf059c76d4241908a1294736422d859206047628241020208b4767429988b61d6214ac59b0cc9097e67d86bf0889097617b858684af33ec35f88ef1a160e3c438424f8222090e11784c0847b1c043ce423b847a1e32118c2df0f39088e105823b106508861078222842b023c10a8f3f000d085611f8047011e001c23586571f3505f60be84fc811f08fc023808f03d3195c0f4408f88d6001c11f8047042a387c047800902da1e543c783251cc10856003816d0b39084e041825683d307a414a42058d4e3e1a047c2f30516023c11841e982c6001a0e9c43f0e8a08543cb41b3893e09720d7c46f07520be20bac443105105ce10d8788813b090c3c3408f9bb2182a011cb2f035e31ea003c00900460b5411f8047036e001c7428004800f008c002846b047e011c0118009011e181c74882d5036e025c7c581d7000e0ec43b2408f836e084c68e85310ace3762036cd6911a63c34102814c80470024204806d011e05cc7b880d7047e011c42682f7103a08fc0118046811f01b406b809d00da)))) (q (q (ReplayFast.packedGroup 6 0x200423383bd1d5a20a440f84471a7a1af4327802102d63b8c3c4881b1cb6106c40b41df881e0622023c04703be20a4410881d03120374400846704461e2472d881714aa1b0c67f873f042d088e0ef88291042117c023881d01ba2004771881b02d6162a10bc5b51045077e41081df0312037440085ff104e085c72d83a10f11085e40b81df008e20740c485ff042e209a0efc821045220a40c480dd1002088c3c48e5b102e011c40e846714aa1b0c67f873f03bd08a606e88010312119c226847a8447011c40e816b1042117c023881d05c603744008189044620a4314858b10360bfc3cf864910461afc75985b708161c2a111c8210742209c40c82490736207a0efc19f104505162dd82e90b2e3abc51c82970d45011e06e88010312119c2078ead103e05143028046828b1b6c0c44047808e209a06ec189081e037440e808b0312209c2328ead008e207a06ec36f02c20b840c481df028a102c2ff80dc83bf077c411808b103a05841708189044618a43a682fe844706242ff814483bf022c40e816105c20624232879f077a20a20a2c08b103a0584170818908ca39746de80dd90461e7c414408b8312181472e81890c0a03744148463011503760c480c788ca36f2045c8230bb2165c743881b098a2064086853d1791021e10f80a680f3045421d406195fa2f9409c8b948057209c284886c80170514154814305e6018410080bd09a600ac182803d00c60b94145827b0015018e6bf89d5129e04ac4f6406185520bcc182804f09fe0ae4154808701123e2c0ec848b00f2018403180650016094c04589591afe0c62045c04f09fe10e4213837e810f051c0a180c7009e13fc154806300b23e0404580dd12da037c043804f09fe1f4c28240dd82863eac0d38a0c80173bdc06e800b00f1037e3028e6481bb3bdc4be80df01b905fe6d5817f03bd08562b7856b0ae2337a001c0031e0d004600180108417000c394420980060c820f9c0031199065e001819683d7000c4fb41e980061ac20f3c0030fb5077e00187e683a7000c1d741c380060eb20e0c003120106ee00189128373000c48741b58006247a0d2c0031021066600187d0832b000c4854189800620920c2c00310d5060e001887882ef000c3cc4175800621ca0b8c003123105be00187fc82db000c484416782c2201a0b1ccb9034a32620abc86302c2204a0aac3a110cd053e43281611029053627f8523009e017a0a0c40f1da904fe364862f0d8e186423080af0a96066419c8394827b12d470841158baa175c0174113854638ea076c00310a903360018880814f000c43f409d800620da047c77f038e07245a64069982a2c1c02ac133179901260018860808f0e64410403988960ac2018c003108d00a634f8648804b009444b8597113100962cc85ae803f007c4bc8cc2803f164433a89791989003e00188c7043a1f9a004c0030f8e1ebc2fe87f4800b38e4001c00502de001400780250006007c00481e90cae0f82004c003003e195c00281630006007c00484f71da2166440386b90c6e09bc036818904260474116401f80060bcc002846b1ebe050c00f8383042a06dc6928e910ac61bf4004401f800a3d7c11f801e800700140b180290062000c0474031806200e477184f7105900e627b8ed10d661afc52a8760806300141e9800502c6079c7684029800a011c7af801f800a05b42ec8ee3003d0096002846b1e7e3e6c0128657105d009600785d9000a11ac7cd8f3f05ae20fc0e180091dc6213411785b110be21740248a54803f08f43c6400f800a05b4002800f0f3a21941d182d71dc60f2c00f884a801f003c0dd800f000a11ac3c8800908123e6c29282d71dc611a441f884d0de6090c1b5811105460562007c00f0309007e1278858801f0f942ce800f0b3a002416c821505a63664147801f0762002200fc01f0009003e0078025000600a401888568053003c0128003008e00a44168031849e0f2a014c0290796044410683168053060c0044025801e011c004800507c2058c403800502c6102437985910b363514407400f9dc600140238009066a003c10f8188803f058c137400f85e20b4c04b85311a3a0c1400f8f93061e06e466e88d101d9001e0db82d5004a00c40eb4005800e01540028039001e195c402400f8072001403480550012210c014884b046a1bbc007883f00da206416682ef0282116c20484970dd617ac469814d1e1a127433d85490a8e16e408983910a16121c318841c80db025c259400f807200a4007406980720a0a014c03900aa002400282d9103200a44248625107e0b144218ee1074a192412f883d0d1e2012014c0390051003e11a800f1095015601c823a809b13fc0364039881200e2024c0a70d8500e60248039027e001402a865700990156004800500aa189432b826e80ab001402a822f00d20bec05f815502221302034c00500120b64400880905920e9202ac055087e0024426885305c6163c32488510d7e34ac123885680ab116c23786850c9e163c29a884c809300e402480d700aa2162024c0090072012431280d7022901260a4845d007200240ab80490c9219ec2c781d30279012667d825f0646214201cc13f00720124034406d812e3502034c009000a0ec4026c0551029012609f8039000a0524004804903be0e741e7837d009a05d412f86330139) (q (ReplayFast.packedGroup 6 0x158a05ac6d3008d022e00182f303bd01b62cc859b10f901360978af8803704342df400385e6006c0018d25017e01347658cf505be1a6c666853d00d9021e2cc859b127d01b602382311e61000e00d800305e609f403682d10b3e34d41df8d2d001607e2036c0470036022c080844b010e000c13a827d003602fc67a82f301be002c05a81fd054e01b41854101809a022c2cc801b017e000c2db8cf5010e21b42238205080201b423e408b809a33d400d80bf05be000c13f82f31d9606044418605011630045ee810d02522ec2043ccf500360b7c001827d0c0a021a05fc0bf009a0bcc00d8ecb1cb6000c2db84ef102a11944b086c50c2e15842da887c816b0bcc26f8d2d1a5e19cc08a83030169037e0fd84eb03fd02fe2af800305e602fc16881b71a4a099c13e84b103fa34b40fc40bf8036000c2db8e5b009a02fc4b085f503ed02fe2cc86c50c2e172a026ccf505e6006c765884b19ea02fc42480030b6e006c72d880512c211942da804c817f006c1798ecb1cb6000c2db8cf501be0b0442588050482022e05f801a810f051c23e835906a5006e67a80310036069467a80870232067412382cb000616dc4b086c30d8a18d467f86171d02022c0c181810b3209142ee85cd020213fc20083408233061412381191281006e043800305e6006c77d814c8233000c2db82f302960a9c0a686b30d7e04620a6c70f05021ed20a5c6b30d7e021c00185b705e60c1400d811992c20692043c0870166091a043c087008d000e08c80110006033208cc2f31d96000c08c88830c0a1b6a08cc119199a087c1104119823212c42078033084a09cc3934119817a0e240f940bf8c0a3972055c44d0021006e05f80ab0036046424c414785d6339c19381a304ed02ce2ec8f1281570bdc05f8d9104f61ed2009c14700160c1a001ccf50006396c009860500da02ac02680b3034236e4407404d8d861b1467f86170296011c0a68599132e3a046bc804d10d1053642284ef080e165c2e8414b85ce2b1c42240b385de34ac4218871059636e2055cccd000501b666688490b321764086853d10f6040c2038bc108e600ca009c6db0007004c67a82f700da00c40a58f03008e060418582a700060bb41d88c01034a06f45ee827b1dfe02ca001c2f706160a9c0ba845f04ce33d40188f03008e06042cc82cb030a280428686ad01561acc14d8cfb0d7e17ec29f868f03220694052800302a1052e03680871d22011a036c5d91d8e029c009806d022207cc0a581110e1e0c0c2ec8cf505ee00c40d285990326002c05c8003008e06dc0a682390b260afa001c0310b3204442ec81bd11de000c315863519fe08b46bc8d3d09fe0a7450041bd8b3204a40988ec50c6618d431b86bf0d4a1ae468585d11af214fc1c2419399ea00c410180470b0206045c18b67025204c45b183d51701052e08881f300261c3c67a80a504aa00c40d2814b02ea080c02385810302095c1c78bfc8007043429e8003175101b6347806d014a004c67a803102ea064c0f981bd040712c428e41bd8026029412a8271060633d417b80470b02060426489ef05120e3c5ec419385ee09ec092811d03f60efc0de8565060d01b667a819303e600c40d285990d3218ac31a8cff1d0235e469e818309fe2804036829d045a011a0f9c01319ea3afc05e8254832733d4059c031034a0b2c2cc86990c560494114401399ea0bdc059832503260c346cc8d25054a0b0415382d3050e004c7318111014a011c0f982030062069434c85990c5608a667f8d3d1d021774500818309fe047414e42038c0a087c42488130d3218ac67f8e81199a21ea0f9c0cd0c0a07cc44141f7843e22220f9c1f703e6087c44541f7843e235a0f9c2031a1102ce18682f71b320a94142828703ee02cc04180f301e200d439a40b399ea0bdc6cc82a5050a07dc168858105a6096c059860503e6387413541f39b320b4c16880b30c0a00ae121802a816733d417b8d99054a0a140fb82d10b020b4c11481f304b60ddc1378e0106b202ca137c58103e609aa114cd9905a60b4412d8cf505ee0a9414281f70b0215dc114826b998206b463a422981e633d42c0822918f22dfc63981e918de171c1a78c708097012c5f9426785ee3a7212dc5750a71095e17b830304e209f42578a09051106460c88c95071e2e1212ac2f70995093e1b986a91a62074a126c3b7107d075629e810d03aa1f3c5dd42498abe0012123c0110199090e10f8046847f055c4a38399046b08d4405423d884210a20b1c267175e04dc0b18c7082572f54587812b174d08ee11d837506e22d4a11dccb506e62d5a11ac16110b505763ab815d046a04ac09c8bd0846b2c2c0968afa8457108c6bb41458456058443184c510ae045c0538465199a126c0a2422b82c2218c0af879b0456180c67a88571106118c6668e8710f508c643d85971105051643d8883080e0512081c849020621ea115c0110c0d08a60e380468447181c15e421788fa36dc23b41df857a0f320c4c04101e9037622f8e86808f011c0c481df01ba20042338217103a104c41482cb1cee04442cc8ee310360ba42dd826b1d4617e4794863c844306240ef80dd1002119c10b881d082620a40238599047e208c086853d080e17b210bc0dd1002062410b82231cb60882111c217104e08ac3c4421785c6077c023818901ba) (ReplayFast.packedGroup 6 0x325a059c2cf04c5029e27d81fc807700ec0c4405580aa04ec3aa4091897e024204ec3bb07a102561ac847c812703d44e9836480f30d5c7a4809080e3098426185be80a3155c087404d871e0e2c5b74049880e007a018c24d021a1cc45dd402986ca1a5c2df40218256008409a8129160100860268b98803f203c0b0885e802303ac0b2400f826e04a45f24009883e10846d483f4800b001400f8f9b0042007c0d28175001e00440668009008e00140248051082a00a404e4017802e15b2010c00f0022001402480cd058e03b40ba801f034a118416e401f801e195c04e800502dd003e00280be8013001410d8048800b003c0d28009013a0014076809302e9003e0028149034200140768009013a118c72f86c50c7e007c28840098012003c35986bf000a03b473081748013001400480cd00220252007c021008e00140768031003e0ba403883eb001e06940d08ea508c61b14364863f0c5e09b40a8818f0c59003e32b800f01d101c600280e6806300840598046804317641798021014e0b9c1118030804300840d2800500f100860a48021000a05e2010c00501da045c010868305e60b3c6ec801f0d5a2b1c752818503061b14364844f0c7e18bc1368699031e02940fd81ff05720aec2a880ff04260cb41894021804205dc00280ed00e2195c0ba809d0127007c73083cb0d8a04440714071800a03b406b81a480430084002c07102f6004400240719dc603340388093013a000c002409381263b8c06680710432029a049c093008e3b8c06680710301024e77180cd00e2029c0498185073205d2049c0931dc6033403880a7059636e40c18177012e078c0b84181841a029a049ccf5006101c60388003013a024c1038046812701c4001809d19ea00c40ce8a011a7a065c3594071834a05dc0498031036a11fc0388181013a01440ba418185a20bc41828a7d036e11540c0827d04e22804254894f035d06d605d8176834303b408b81a482e303c405680811ae903f61c5838d171503a60b8817681cf007c0ba80ed0062166422f82cb01f900b6073856f0059032611280c881b73b8c06d405f85aa262c02f40db8522036c07380e9160d036e06d80e9034203a479041a189162daa064c211105d018603d8d9f0922032202ac05518290116030804506c906661668046832f0d1c0ba40b181620f120b9c1730f2106563968780817f02fc024402181a20082016c02d041104f62b9813c83273a6c008419188da00420c0c2f7053d05fe08a86aa8217047c00b810a800b00140bb409382ee11fc049417981da0694018801f056d05c60c2839b02e905be107804882db36b40194165895616fa041cda501061e420afc20f044e23f20acc1790aaa03c20a9c5710701018603086f1025a04cc57a4017803a005c06740ab815600cc008414d8ae2312a0a3c56f06e221b2080cc1303d22daa04cc605011501e632b81010041003e0a683450cae39240a9800f028e0d0c23481430896103c365818706ca143c197837907de01e2007c153029a0d3432b800f0c1e051a007c4690cae12447568099001e05da0a9c14d08d20bec79c41018cae04020a6c65705f611a40a6849102b20cc41ae840f07da051e0bb801f028d053601a84908297011c0a58b4f038e2d6a0a5c1c5039232020a3c0e90001023e0478046825f101c73340fd85d21572033c38d186d017613d806700ba37a2041c1610f0d017602e8dd71b41017613d80670dee315c02e8153085a10bc2328469157a232c07d8d571c9a0a3c1488011003a122417982cf147a0afc67081ed1e761254196830680bb09ec03380fd024e0ecc62b84890dee351c6eb83ab1c9a0d5402e8083066d046620387ec820303a40bb4095849205da010c0ed012a05dc002855f00121764305802102ed02560bb81970062007c174810102ea117c2fc86c31d46166431a800902ea08bc174811907323a8c0c2859b012a060a080c19700620b2c00481190d8a18fc08082190139046634381748203065c01882c9008e0b2c004855f045e0ba400f8269031e106418e40ff8b46092a043c0871091037e10d8046817f08940bb40bb843a011a007c0d1001d007e2dd80ec8013033400f8009044a0122007c225001d02e623480bb14cd002600480cc8127065c0bb4009814e002478081a4803f00440bb4009814e052400f824701263eac00484630172079c0cc820b0c4102e670f80090c4a02e41e185bb04f217f40b640b983760e6c0b840099c3e05240cb820b0011024e0da824702de057c0cb8092803f007c008886502c2035c0da40938786065200fc0b9003e05240bf81e70043065c399401f8292007c049817f017206e40f381eb032e0704010864919f605940b840b9829205fc06b40938022182c00fc0a70c020332009cccd05e63b2c04580130a7a181407a800300ea03c4147810d04020c1415282a7081e08f407f846502a607f470e8d2f1a52007a009c40f059e018c1798ecb0116181407a8ccd1cb6000c0788013017202f403a8465047a11dc21286b703e2024c1fb8d5707ea1c6c5be8ce11e75024e1a583510a720854436832903a2051420388b880c734940db808b0c0a0bcc765800306d20a3c03183eb0bae10d42c9406385e6000c0db808b0c0a0da46928ccd1d960a3c51e809307d6042c10080970d2a2a3c68a8e1100c6))) (q (q (ReplayFast.packedGroup 6 0x5c0a48175001e006c08b812b026e00d4029840704be192442f841510f9018602e8e0f0e4d014e02980170066109c1a8857d0292045c09580b706960344612865f182a31040de855703ea07bc1848292802f014c1a880b710ea005c0398053069605240ce81af00c20d4405b886d071e026c27085530ab206240df82f3000633f2030cb75028e2db2029c0b9014a01d40a480d10012304c1c68053067a197433381c300c202da05cc0a5006a0e3c1c68149022e30dc2bb8c331862003c00d8017090204ac0968ba3020237d42e48c38814b005c0a4800f16de02e403a800916d5005e07580d1002e02dc06c80a503a20d2c06b80f7099a03f41c580ef038503f662a8375168d03de61a83751681035e34581a916760dd460440a581d6005c05b81490302029400780d681b302dc0a48181014a003c5a18c4b06ea035e436857d003614fc6af40619c3a018200bc35101d601d40398149001e02d430f80f91cae005c2ad40b9806a0e4c00d40b78ade0532042cb0f06e22c22030c56b0ade3152007c657001e0184056855880c301840078657034204ac01b4061801e0f0405b83cb00c201d41aa4061872e0f2c32b80b9010a254c7848060817303d41e080b7079600fc1aa4085810a069c0d58c68810b2c640d18b22801f05247718085001e0a4405f400f826a02140c7855f02f2332c771811701b2065c068807501d60a440078b5501720dec2bc8cb3049e32e205ccb550226078c65d40859dc604d40c780d90842195c0cb811b0172041c148801100de01d4559855502b203c4657815b010a0ab46ad8aed06c20d4406b401181e6004407a4009833e00cc07180091122043a051c07501ee065c05140f781ee01d455e8dbf19ea02ac30440f999ca25c41ae40df833e03cc03981ff0d5e01740a883f881af06840958577052600d407e80d7196d006e0c981c11012205417181c1058e05d440785970e7e1acc35c86bf0c2e03e40198425084e101c51c85d11d5e16dc27681670e4e049408e803508be29542fd81d30a7e0bdc2c3802701be061c00d40df9a26037a07cc2e30f3d03be19d866281c3341c69a40d9829205c2038c15f125101b62778ce280d305241b2406180c22c540d88c7280c306ac0d68b2a80b32f1403840379cd615042a18832806b052408b8037006a04ac4a3885d058e05d4771887115aa214201ac035006f04dc43b403580da0b8c3cf817510e1003e07c817502820154034800f1b82067c01a815107ee157c1a5835109f23c84059400f80aa01a4098800f172a00dc07c80ef01b203845b28b3700b20182077c19f0262003c5ca80f902ea050402a811902a20fdc07784f906e62cda07cc1750282015403480d100e6067c0a8803307ee0d44212842706860d2c07c800f02622e545f18be7021a15c41278b370242324c0d48bde81f303446e08c17021a15c40598121192606a460140ef80d20d2c5f18131182101a6644806881cf061401a40e5802a09946f28126818f32f40988be8804b14f4018816b03a9006e1498149018e05d40cf801b0a7a0434012803102d6075403a807301e202dc073402582ea0434063853d0526009401840d7871e2e22059cb3d182e093c608408d81220dec4e9811f01dd02060ed8e5712f901fe432885b128220fa036c12b10b900d601a879302aa21b201ac03510ea0e9c3ca403587320e6c3cd4005801603cc01a84bb000a0d440958dfb06b2067c0714035801603cc0788097011a00d405582d100da0014095807f06b203e40ec82b50102035c0798351013b067c0dc408186b2067c1ab81b50102376c059408186b20d4404e828e80ff12d409581e680db0b440bb8305129612d40f3403980da21142cb884a8017020400580cb007201ec07580cf00ca01fc056c1490381020600580cb007201ec33b848909ae0204056814901c902b6095857e8103025c27880e880ff13d40a48dee801700e4168806305e6002c0db8ded00fe3574761407f836e0bcc6ec8d5d0ac500e6168803900c606dc5dc81d707d625f201cc2d1019602b40e580f5010201fc0ee803903ce0d640e041e781d213d201cc3570071078e0e48046804b0bf40b0801f004a3bd440241d382c2200a0dec37103790706095811682fb053c2cb801e82e71e843e087cb0f8a0b843cf410f82a2043c0cf835b02e61c6c1fa402f805e0ff40be41bd83a634c44c040b583b602d20ddc4b902d903fe062873701da03fa0a5c151031d02560ed814a800b025400240c7818e00120dcc3d1000906d67048004828305040024099813200120d7ce030009018e0318004834b3a6c0024013802600120b6c16d0009068636d8004833f08f4002419d845600120cbc4790009063e10b8004831b0f1c0024039807200120c4c311000906167568004806700cc0024183833e00120c0c74b000905ee335800480af015c00241799a3200120bbc69b000905d6666800482e736b4002415b82b600120b8cda7000905be6de800482cb16d4002415188ca00120a4c40f000904ee2248004826f17fc002413588ce0012095c605000904a63018004822f11f4002411188f60012087c477000903fe23a800481db113400240e98156153a04ec0050e6a0272073c027031a0d547a240e387ba001205dc0bb02e5035e002803d199a028a066cbed02762f4a05fc06900aa) (ReplayFast.packedGroup 6 0x140418bb91b3e02040c5800e80270014308800100060d441a4834d000a020c08b819d0aee15e40d781ff1ef61e4c03580d503a2354c04f40038292000a007c5790169000e0008003010613cc01a81170aee003c6678bb902da0d72007c04d00ce2dda001c035034215dc2bc8003052600140a184f309e204541488d13029203e40078013008e02541c5801516be071c5a840158392071464840138002122c555835c8007052400081a10af2001400780c3031a000c0098bb30029004e0078005018606340018013034215e40a1835d0dba00560ed8010800700042458f1900060d72009c1a10aee001417d81351a6a03e40c28011800215e404f808e801f18440024009800202ea002c005001204ac17a8ee303bd002606480088017000409d83b300ed002600480010f21002600086d6800b052400080cb006a045c0958137001615dc2bc8005110a054402b800916ee2dd4026835106922bbc0168b6c8017000408b81370256067c0658035110a00140a8817500a200245b981a916d1002600080af015205ca002c001022e04ac0414003808205a2000c003015a003c0008175003e000c01a80050a7e05440a48141006606940cf801b046a1094213814f02c211841b38d0b1d0e1b0c09f884d19fe20bc03f8e6d1a260662001c0050006002c2ac81410025000e00580050ab2000c6978d2900c6003c0a4819f02a2050407283f8800b001407980f500f6003c00480cf0022050400a4011800a03d404b8175000a03cc07a807b001e00240678065023e05240cd4009829200240028010801300241498149022e005c004800501e602f407a807b0032009c010803b03750086004800501e602f407a807b002e052408b80210032009c0ce819f035e0544019817502ba063c1fc842704a2048427981f8803300641b2831b03c1006619989d2802f0524004800501ea008413d8017004e0674007800104fe3c8c00c84f109e600bc14989f5046e012458b40278002003c2be804a8023004405f40218042002400280f3017a27a414880f50d3a00fc4be80ab029203cc07a807b007e009c000800f0eba004412c810502fa031a010c005003215f40ba814901250066004800b8002003c0a0823e80130014031800901e603d403d81490282061c050400980c6000c0ba808b000a03cc00c800b025604a400280f5001e00240a0802b0242008200cc00313d203ca004c14101c90016004835906a2067c00284d901c50016004835906ae0064018800f000a06740d08129092606bc01580751ca200f407880131f1e00dc01c403d80120d641ab80190062003c002819d034204a424981af005601d472880eb014201f473180371f2a00e665681a3192100c600c8009007a00640048359033a0d5c000800f035e08fa00cc00906b2067c1a881a10002003c01a81370256006c23082ef02ea038c00f817d0b6e04ba004c009069e00040078141006605d41a180ed006200e40298cf5003208540a288b5117a203c06e88a0803333d416781a101da109c0a8807500e6356407f85c10e4e0acc09380fb140a26bc180801880a7062401cc03301da10f4004834f02ea068403a8001001e00d42be812b003605f427f801f029e058423085db080e1acc1778e871cce1afc42685b714aa1c9c417825d0e6900c601980ed00120d3c0ba81a10002003c01c812b003614f41498161006100e60a08009069e0004007823f02ea043401980ed0282000401c853d00aa040c0298bc107e604c45cd4055842a14e4031803700d9014e0818bc31782171c5e34009834201d40a4814102ea067c1ad80790372038c5e2800901460a040b1404b842a055a01ece19028203a2000c001029205040d08175007a15e4095809301223b740258f9500a60a445f88f4f061e0424242405380a603c40078149007a06840258175021600042bc8141012602441ad8dc1009f0fcc38a404b80a600040a081750292068401e85790126024403a812b0abe00cc21284ff009e03440258f4f07ae073418f80b2809700040a48175034200f42bc809300662fc4030804a80a700f40a4800102ea06842bc80930aea03ac0e7805301be012a029c001029205d40d0803d0af2024c0e7814101223b747ca8bf0807b05240ba8001001e00f402980f3002e042c0ae405380020504074803d1b7605d401980ed1ab205240cf81a11f2a01540a98053018a0f9c2e08cf5010e3bc40ca4055829212d41a88dfb01c5014e01e8001028203a47ca8dbb02ea00cc007808d029203440a98bf1039e03c4085807101620c3c059403d8292000401980ed028214e4031814a801712d4007808b0132064400582f31a76029c250401781e603d403d800f0cee12ac08b8141006605d42df80ed13a601741b28579027a038429c40018002052400b8b0b188200b4612803b03562fdc263816c8003005c0a4800102ba00f4099805500a60d8c5b081ab1795014e000803d02662f540168bcf02920d240d880cc807b005c07a81490002057401e80f300f6003c583805300ca033c0a0817501420434129899280a7052404e8001802e0524029803b000206ec1b14053802e052400880f501e612ac0298139033a067c04281af161206d41c34001802e0524008805302720fcc00083490b8e2c32029c01701e603d40a4805d09562bcc0d38b9c802f)) (q (ReplayFast.packedGroup 4 0xa4c148800505ee001c0018111084e003c004400d80160a4c1488233000a0bdc216842f1a220022005c01100de001400180070016050c17d800d001e008c4b880688023001c59780050006001c005814305f6003400785831e9e331c0d68c7a801f262c16d80d302fd00360008007001604d40c1816f004a0792005c001000e020c61040078002000c0038083001a002c0a4814102ea00a40228680801700040038e7b001a020c00181510292002c5598dc100b6013c007400d8282002400082930522001404480131a26003400e82aa800f001c7718290800f00040a08137000a05ec308813502ca036c003809f0f260cfc0ea801104761a5c0a4805880230054153800502f604d419f82fb0aea004200ac001026e04d40b280db03aa0504002817b0c22001c04f8793067e00542468489002e08ec2ba84bd0365005e4b886971e7a098200ac001026e04d40b280db03aa0504002817b0c22001c19f8003000a00540df81f11d75005600282fb0286277c1fe8011802207f2003c001000a030417d8143036e004c0ea898b05aa001c4ef85ad1a09004e002829100be0a4a008c14902460f8c007c001000636341b140038342001400782fb0aee000c77183e31a6a0a441a8834d028212442df80430021003e00081a10af2000c009806509e6) (ReplayFast.packedGroup 0 0x292000c000815101cd000e056800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24064 : (runProg 6 (evenMask 217) (s24064,get4 s24064 0) p24064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h20 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5058 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1198 u88 88),Z6278,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2242,(R (R Z7410 u64 64) u80 80),Z2242,Z2242⟩,Z3305⟩,⟨⟨(R u65 Z233 65),(R (R Z5185 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,(R Z6518 u28 28),Z1406,Z1406⟩,⟨(R u49 Z2490 49),Z7534,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3762⟩,⟨⟨Z459,Z5593,Z459,Z459⟩,⟨Z1639,Z6774,Z1639,Z1639⟩,Z2742,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R u20 Z894 20),Z6034,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1972 u104 104),Z7088,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2891 u88 88) u104 104),Z4666⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1215 24),(R Z6344 u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2314 109),(R (R (R Z7443 u28 28) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3375⟩,⟨⟨(R Z298 u78 78),Z5254,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6560,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2518 113),Z7612,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3854⟩,⟨⟨(R u107 Z556 107),(R Z5717 u103 103),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1712,Z6811,Z1712,Z1712⟩,Z2771,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z988,Z6082,Z988,Z988⟩,⟨(R u40 Z2040 40),(R Z7192 u80 80),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2979,Z4770⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5118 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1329 u28 28),Z6392,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2331 45),(R Z7469 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3589⟩,⟨⟨Z340,(R Z5423 u103 103),Z340,Z340⟩,⟨Z1500,Z6636,Z1500,Z1500⟩,⟨(R u113 Z2555 113),(R Z7718 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3881⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5864,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6937 u80 80),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u63 Z2795 63),Z4362⟩,⟨⟨Z1091,Z6136,Z1091,Z1091⟩,⟨Z2151,Z7275,Z2151,Z2151⟩,(R (R Z3047 u124 124) u127 127),Z4815⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5143 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,Z6434,Z1357,Z1357⟩,⟨(R u45 Z2397 45),(R (R Z7487 u64 64) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3684⟩,⟨⟨(R u40 Z368 40),Z5523,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u29 Z1556 29),Z6692,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2613 113),Z7835,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u12 Z783 12),Z5994,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u100 Z1868 100),Z7029,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2841,Z4507⟩,⟨⟨(R Z1147 u88 88),Z6200,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2187,Z7330,Z2187,Z2187⟩,(R (R Z3182 u61 61) u64 64),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5062 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1203 24),(R Z6294 u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z7418 u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z270,(R Z5214 u103 103),Z270,Z270⟩,⟨Z1412,(R (R Z6530 u28 28) u64 64),Z1412,Z1412⟩,⟨(R u113 Z2506 113),(R Z7551 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3767⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5627 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1655 u80 80),(R Z6783 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2750,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z931 u84 84),Z6046,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1976 u104 104),(R Z7119 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2921 113),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z5100 u14 14) u78 78),Z35,Z35⟩,⟨(R u24 (R u20 Z1220 20) 24),Z6352,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R u109 Z2318 109),(R Z7449 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3460⟩,⟨⟨Z309,Z5263,Z309,Z309⟩,⟨(R u93 Z1487 93),Z6576,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),Z7620,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3861⟩,⟨⟨(R u12 Z566 12),Z5734,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1735 u36 36),(R Z6832 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2776,Z4220⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z6092,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u40 Z2050 40),(R Z7199 u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2991,Z4775⟩⟩,⟨⟨⟨Z87,(R (R Z5123 u14 14) u78 78),Z87,Z87⟩,⟨Z1336,(R Z6406 u28 28),Z1336,Z1336⟩,⟨(R u109 Z2356 109),(R (R Z7473 u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩,⟨⟨(R Z349 u103 103),(R Z5473 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1505 29),Z6656,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2575,(R Z7724 u28 28),Z2575,Z2575⟩,Z3885⟩,⟨⟨Z724,Z5960,Z724,Z724⟩,⟨(R u100 Z1847 100),(R Z6944 u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u63 Z2804 63),Z4388⟩,⟨⟨(R u24 Z1111 24),Z6154,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2159,(R Z7291 u64 64),Z2159,Z2159⟩,(R u60 Z3066 60),Z4822⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5158 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1382 u28 28),Z6444,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7497,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3694⟩,⟨⟨(R u40 (R u24 Z373 24) 40),Z5535,(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6708 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2617 113),(R Z7847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z787,Z6006,Z787,Z787⟩,⟨(R u109 Z1905 109),(R Z7069 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u24 Z2847 24),(R Z4590 u103 103)⟩,⟨⟨(R u24 Z1158 24),Z6218,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u107 Z2223 107),(R Z7350 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3198,Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5068 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z6310 u80 80),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u100 Z2279 100),(R (R Z7434 u28 28) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3325⟩,⟨⟨Z283,Z5230,Z283,Z283⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6544,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2510 113),Z7557,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3813⟩,⟨⟨Z512,(R Z5672 u103 103),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6791 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2757,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u20 Z941 20),(R Z6060 u28 28),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1993,(R Z7169 u64 64),Z1993,Z1993⟩,Z2946,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5106 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1278,Z6368,Z1278,Z1278⟩,⟨(R u109 Z2322 109),(R Z7454 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3559⟩,⟨⟨Z323,Z5283,Z323,Z323⟩,⟨(R u93 Z1491 93),Z6584,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),(R Z7629 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩,⟨⟨(R u12 Z572 12),(R Z5794 u103 103),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u100 Z1751 100),(R Z6873 u64 64),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2780,Z4239⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z6110 u80 80),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z2107 u43 43),(R Z7214 u64 64),(R Z2107 u43 43),(R Z2107 u43 43)⟩,(R Z2995 u124 124),Z4780⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1345,Z6414,Z1345,Z1345⟩,⟨(R u109 Z2361 109),(R Z7477 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3632⟩,⟨⟨Z353,(R Z5481 u103 103),Z353,Z353⟩,⟨(R u93 Z1528 93),Z6668,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2587 49),Z7749,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3983⟩,⟨⟨Z750,(R Z5972 u80 80),Z750,Z750⟩,⟨(R u100 Z1854 100),Z6955,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2820,Z4415⟩,⟨⟨Z1138,(R Z6168 u64 64),Z1138,Z1138⟩,⟨Z2174,(R Z7300 u80 80),Z2174,Z2174⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4833⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1388,(R Z6496 u28 28),Z1388,Z1388⟩,⟨Z2467,(R Z7515 u28 28),Z2467,Z2467⟩,Z3708⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5555,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1580 93),Z6748,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u100 Z2660 100),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1936 40),(R Z7075 u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u40 (R u24 Z2859 24) 40),(R Z4623 u103 103)⟩,⟨⟨Z1190,Z6240,Z1190,Z1190⟩,⟨(R u107 Z2231 107),(R Z7398 u80 80),(R u107 Z2231 107),(R u107 Z2231 107)⟩,Z3209,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5089 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1211 24),(R Z6336 u80 80),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u45 Z2302 45),(R (R Z7439 u28 28) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3335⟩,⟨⟨Z292,Z5245,Z292,Z292⟩,⟨(R u29 Z1471 29),Z6552,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2514 113),(R Z7581 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3821⟩,⟨⟨Z550,(R Z5682 u103 103),Z550,Z550⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6802,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2764,(R (R Z4175 u14 14) u78 78)⟩,⟨⟨(R Z983 u84 84),Z6074,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u40 Z2033 40),Z7183,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u60 Z2959 60),(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5111 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z6382,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2326 109),(R Z7458 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3570⟩,⟨⟨Z329,Z5294,Z329,Z329⟩,⟨(R u93 Z1496 93),Z6596,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),(R Z7712 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3876⟩,⟨⟨(R u12 Z580 12),Z5809,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1765,(R Z6932 u80 80),Z1765,Z1765⟩,Z2784,Z4336⟩,⟨⟨(R u93 Z1076 93),(R Z6126 u28 28),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z7242 u28 28),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,(R u63 (R u60 Z3000 60) 63),Z4809⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5136 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,Z6426,Z1353,Z1353⟩,⟨(R u45 Z2384 45),(R (R Z7482 u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3642⟩,⟨⟨(R u40 Z362 40),Z5499,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u93 Z1535 93),Z6680,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),Z7789,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4020 u103 103)⟩,⟨⟨(R Z773 u80 80),(R Z5986 u28 28),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1864 100),Z6994,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R Z2837 u103 103) u127 127),Z4450⟩,⟨⟨(R Z1143 u88 88),Z6182,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2183,Z7316,Z2183,Z2183⟩,Z3158,(R Z4841 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5173 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1393,(R Z6510 u28 28),Z1393,Z1393⟩,⟨(R Z2484 u80 80),(R Z7520 u28 28),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3756⟩,⟨⟨(R u65 Z441 65),(R Z5564 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1591 93),Z6759,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2708 113),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1957,(R Z7080 u80 80),Z1957,Z1957⟩,Z2877,(R Z4636 u103 103)⟩,⟨⟨Z1194,Z6266,Z1194,Z1194⟩,⟨(R u107 Z2238 107),(R Z7405 u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4881 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5059 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1199 u88 88),Z6280,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u60 Z2254 60),(R (R Z7412 u28 28) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3306⟩,⟨⟨Z244,(R (R Z5188 u14 14) u78 78),Z244,Z244⟩,⟨Z1407,(R Z6520 u28 28),Z1407,Z1407⟩,⟨(R u49 Z2491 49),Z7546,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3763⟩,⟨⟨(R u12 Z475 12),Z5601,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1645,(R Z6779 u80 80),Z1645,Z1645⟩,Z2743,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z926,Z6036,Z926,Z926⟩,⟨(R Z1973 u104 104),Z7092,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2892 u88 88) u104 104),Z4702⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5095 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1216 24),(R (R Z6346 u64 64) u80 80),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2315 109),(R Z7444 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3382⟩,⟨⟨(R Z299 u78 78),Z5256,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1484 93),Z6562,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),Z7613,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3858⟩,⟨⟨(R u107 Z557 107),(R Z5725 u103 103),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1729,Z6814,Z1729,Z1729⟩,Z2773,Z4194⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6084,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u40 Z2044 40),(R Z7193 u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2982,Z4771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1330 u28 28),Z6396,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2332 45),(R Z7470 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3591⟩,⟨⟨Z343,Z5445,Z343,Z343⟩,⟨(R u29 Z1501 29),Z6644,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2556 113),(R Z7720 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3882⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5954,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z6940 u80 80),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R u63 Z2796 63),Z4374⟩,⟨⟨Z1095,Z6146,Z1095,Z1095⟩,⟨Z2152,Z7280,Z2152,Z2152⟩,(R u60 Z3054 60),(R Z4818 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5144 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,Z6436,Z1358,Z1358⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7490 u28 28),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3689⟩,⟨⟨(R u40 (R u24 Z369 24) 40),(R Z5524 u103 103),(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6696,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2614 113),Z7837,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4129 u14 14) u78 78)⟩,⟨⟨(R u12 Z784 12),Z5996,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R (R u100 Z1869 100) u104 104),Z7039,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R u40 Z2843 40),Z4536⟩,⟨⟨Z1148,Z6210,Z1148,Z1148⟩,⟨Z2188,(R Z7343 u28 28),Z2188,Z2188⟩,(R Z3183 u61 61),(R Z4851 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5064 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1204 24),(R Z6296 u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u107 Z2269 107),(R Z7419 u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z273 u14 14),Z5220,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1440,Z6534,Z1440,Z1440⟩,⟨(R u113 Z2507 113),Z7553,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3771⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5645,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6786 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2752,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R Z932 u84 84),Z6050,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u40 Z1983 40),(R Z7124 u28 28),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u113 Z2933 113),(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5102 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1221 24),(R Z6358 u28 28),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u109 Z2319 109),(R Z7450 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3462⟩,⟨⟨Z310,Z5266,Z310,Z310⟩,⟨(R u93 Z1488 93),Z6578,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),(R Z7622 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3863⟩,⟨⟨(R u12 Z567 12),Z5736,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1736 u36 36),(R Z6833 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2777,(R Z4223 u103 103)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6096,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z7200 u80 80),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,Z2992,(R Z4776 u103 103)⟩⟩,⟨⟨⟨Z88,(R (R Z5125 u14 14) u78 78),Z88,Z88⟩,⟨Z1337,(R Z6408 u28 28),Z1337,Z1337⟩,⟨(R u109 Z2357 109),(R Z7474 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩,⟨⟨(R Z350 u103 103),Z5474,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1507 29),Z6658,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2576 49),(R Z7725 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z729,Z5962,Z729,Z729⟩,⟨(R u100 Z1848 100),(R (R Z6945 u64 64) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 Z2807 63),(R Z4392 u103 103)⟩,⟨⟨Z1127,Z6156,Z1127,Z1127⟩,⟨Z2160,(R Z7293 u80 80),Z2160,Z2160⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4824⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5160 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1383 u28 28),(R Z6446 u64 64),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2435,Z7498,Z2435,Z2435⟩,Z3704⟩,⟨⟨Z380,Z5538,Z380,Z380⟩,⟨(R u29 Z1567 29),(R Z6716 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2626,(R Z7851 u64 64),Z2626,Z2626⟩,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨(R u12 Z794 12),Z6008,(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u109 Z1906 109),(R (R Z7071 u28 28) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u40 (R u24 Z2850 24) 40),(R Z4592 u103 103)⟩,⟨⟨Z1161,Z6220,Z1161,Z1161⟩,⟨(R u107 Z2224 107),(R (R Z7352 u28 28) u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3206,(R Z4868 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5069 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z6316 u80 80),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u45 Z2297 45),(R (R Z7435 u28 28) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3327⟩,⟨⟨Z285,Z5231,Z285,Z285⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6546,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2511 113),Z7559,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3816⟩,⟨⟨(R u12 Z513 12),Z5675,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6792 u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2758,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z979,Z6062,Z979,Z979⟩,⟨Z1996,(R Z7173 u80 80),Z1996,Z1996⟩,Z2952,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z6374,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2323 109),(R Z7455 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3563⟩,⟨⟨Z324,(R Z5285 u103 103),Z324,Z324⟩,⟨(R u93 Z1492 93),Z6586,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2532 49),(R Z7690 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3873⟩,⟨⟨(R u12 Z574 12),Z5797,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u100 Z1753 100),Z6876,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2781,Z4318⟩,⟨⟨Z1042,Z6114,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z7216 u28 28),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,(R Z2996 u124 124),Z4782⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5131 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,Z6416,Z1347,Z1347⟩,⟨(R u109 Z2363 109),(R (R Z7478 u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3633⟩,⟨⟨(R u24 Z356 24),(R Z5483 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1530 93),(R Z6672 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2589 49),Z7761,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3998⟩,⟨⟨Z767,Z5974,Z767,Z767⟩,⟨(R u100 Z1858 100),(R Z6982 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R (R Z2834 u103 103) u127 127),Z4434⟩,⟨⟨Z1139,Z6170,Z1139,Z1139⟩,⟨Z2176,(R Z7301 u80 80),Z2176,Z2176⟩,(R u109 (R u93 Z3141 93) 109),Z4836⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1389,(R Z6498 u28 28),Z1389,Z1389⟩,⟨Z2473,(R Z7516 u28 28),Z2473,Z2473⟩,Z3710⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5559 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1581 93),(R Z6749 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u100 Z2666 100),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6016,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1937 40),(R Z7076 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2867,(R Z4624 u103 103)⟩,⟨⟨Z1191,Z6242,Z1191,Z1191⟩,⟨(R u107 Z2235 107),(R (R Z7400 u28 28) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u63 Z3229 63),(R Z4876 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5090 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z6338 u80 80),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u45 Z2305 45),(R (R Z7440 u28 28) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3339⟩,⟨⟨(R Z294 u78 78),Z5249,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1473 29),Z6554,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),(R Z7582 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3823⟩,⟨⟨(R u107 Z551 107),(R Z5683 u103 103),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6803,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2768,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R Z984 u84 84),Z6076,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u40 Z2034 40),Z7185,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u60 Z2962 60),(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5113 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),Z6384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2328 109),(R Z7459 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3572⟩,⟨⟨Z331,Z5296,Z331,Z331⟩,⟨(R u93 Z1497 93),(R Z6600 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R Z7713 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3878⟩,⟨⟨(R u12 Z583 12),(R Z5819 u103 103),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R (R Z1786 u36 36) u43 43),(R Z6933 u80 80),(R (R Z1786 u36 36) u43 43),(R (R Z1786 u36 36) u43 43)⟩,Z2785,(R Z4338 u103 103)⟩,⟨⟨(R u93 Z1077 93),(R Z6128 u28 28),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z7245 u28 28),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R u63 (R u60 Z3006 60) 63),Z4811⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5139 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,Z6428,Z1354,Z1354⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7484 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3644⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z5501,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1553,Z6682,Z1553,Z1553⟩,⟨(R u113 Z2604 113),Z7823,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4042⟩,⟨⟨(R Z774 u80 80),(R Z5988 u28 28),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u100 Z1865 100) u104 104),Z7004,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R (R Z2838 u103 103) u127 127),Z4454⟩,⟨⟨(R Z1144 u88 88),Z6184,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2184,Z7318,Z2184,Z2184⟩,(R (R Z3179 u61 61) u64 64),Z4844⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5174 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,(R Z6512 u28 28),Z1394,Z1394⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7521 u28 28) u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3758⟩,⟨⟨(R u65 Z446 65),Z5567,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1593 93),(R Z6764 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2714 113),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1967,(R (R Z7081 u64 64) u80 80),Z1967,Z1967⟩,(R Z2888 u88 88),(R Z4642 u103 103)⟩,⟨⟨(R Z1195 u88 88),Z6270,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u107 Z2239 107),(R Z7406 u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5060 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1200,Z6282,Z1200,Z1200⟩,⟨(R u12 Z2255 12),(R Z7416 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3310⟩,⟨⟨Z247,Z5208,Z247,Z247⟩,⟨Z1408,(R Z6524 u28 28),Z1408,Z1408⟩,⟨(R u49 Z2495 49),Z7547,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3764⟩,⟨⟨Z495,Z5606,Z495,Z495⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6780 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2748,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨Z927,Z6038,Z927,Z927⟩,⟨(R Z1974 u104 104),(R Z7094 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u49 Z2895 49),Z4714⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5097 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z6348 u64 64) u80 80),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u109 Z2316 109),(R Z7446 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3385⟩,⟨⟨Z300,(R Z5260 u103 103),Z300,Z300⟩,⟨(R u93 Z1485 93),Z6564,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2520 113),(R Z7617 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3859⟩,⟨⟨(R u107 Z558 107),(R Z5727 u103 103),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1730,Z6815,Z1730,Z1730⟩,Z2774,Z4198⟩,⟨⟨(R u20 Z993 20),Z6086,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u40 Z2045 40),(R Z7195 u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2989,Z4772⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5120 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1333 u28 28),(R Z6398 u64 64),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2335 45),(R Z7471 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3595⟩,⟨⟨Z347,(R Z5456 u103 103),Z347,Z347⟩,⟨(R u29 Z1502 29),Z6648,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2557 113),(R Z7721 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3883⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5956,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 (R u100 Z1800 100) 107),(R Z6941 u80 80),(R u107 (R u100 Z1800 100) 107),(R u107 (R u100 Z1800 100) 107)⟩,Z2797,Z4375⟩,⟨⟨(R u24 Z1107 24),Z6148,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2156,Z7285,Z2156,Z2156⟩,(R u60 Z3055 60),Z4819⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5146 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,Z6440,Z1359,Z1359⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7494,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3690⟩,⟨⟨(R u24 Z370 24),Z5527,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u29 Z1564 29),(R Z6700 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),Z7844,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z785,Z6002,Z785,Z785⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z7057 u28 28),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R u24 Z2844 24),Z4538⟩,⟨⟨(R u24 Z1154 24),Z6212,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u107 Z2219 107),(R Z7346 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3195,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1205 24),(R Z6298 u80 80),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z7421 u80 80),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z276,Z5222,Z276,Z276⟩,⟨(R (R Z1462 u76 76) u124 124),Z6536,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2508 113),Z7554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3773⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5655 u103 103),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6787 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2754,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R Z933 u84 84),Z6052,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u40 Z1984 40),(R Z7157 u64 64),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u113 Z2939 113),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5103 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z6362,Z1254,Z1254⟩,⟨(R u109 Z2320 109),(R Z7451 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3463⟩,⟨⟨Z315,(R Z5277 u103 103),Z315,Z315⟩,⟨(R u93 Z1489 93),Z6580,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),Z7623,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3864⟩,⟨⟨(R u12 Z569 12),(R Z5789 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u100 Z1749 100),(R Z6834 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2778,(R Z4224 u103 103)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z6100 u64 64),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z7201 u64 64) u80 80),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,(R Z2993 u124 124),Z4777⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5127 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1342,Z6410,Z1342,Z1342⟩,⟨(R u109 Z2358 109),(R Z7475 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3618⟩,⟨⟨(R Z351 u103 103),Z5476,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1509 29),Z6660,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),(R Z7730 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z3979 u14 14) u78 78)⟩,⟨⟨Z747,Z5966,Z747,Z747⟩,⟨(R u100 Z1852 100),(R Z6948 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2810,Z4402⟩,⟨⟨Z1128,Z6160,Z1128,Z1128⟩,⟨Z2162,(R (R Z7296 u28 28) u80 80),Z2162,Z2162⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z4830 u103 103)⟩⟩,⟨⟨⟨Z139,(R (R Z5161 u14 14) u78 78),Z139,Z139⟩,⟨(R Z1384 u28 28),(R Z6448 u64 64),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u40 Z2453 40),(R Z7500 u64 64),(R u40 Z2453 40),(R u40 Z2453 40)⟩,Z3706⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5551 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6720 u28 28),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2628,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R u12 Z795 12),Z6010,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R Z1920 u103 103),(R Z7072 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u40 Z2852 40),Z4608⟩,⟨⟨Z1186,(R Z6234 u80 80),Z1186,Z1186⟩,⟨(R u107 Z2225 107),Z7377,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3207,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5071 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1209 24),(R Z6326 u80 80),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2298 45),(R (R Z7437 u28 28) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3331⟩,⟨⟨Z286,Z5233,Z286,Z286⟩,⟨(R u29 Z1468 29),Z6548,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2512 113),(R Z7563 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3818⟩,⟨⟨(R u12 Z517 12),Z5678,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6795 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2760,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z980,Z6064,Z980,Z980⟩,⟨Z2003,(R Z7177 u28 28),Z2003,Z2003⟩,(R u60 Z2957 60),(R (R (R Z4760 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5108 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z6378,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2324 109),(R Z7456 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩,⟨⟨Z325,(R Z5288 u103 103),Z325,Z325⟩,⟨(R u93 Z1493 93),Z6588,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),(R Z7692 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3874⟩,⟨⟨(R u12 Z576 12),Z5798,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1756,(R Z6886 u80 80),Z1756,Z1756⟩,Z2782,Z4322⟩,⟨⟨(R u29 Z1044 29),Z6118,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),Z7223,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2998 u124 124),Z4804⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5133 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,Z6422,Z1348,Z1348⟩,⟨(R Z2381 u78 78),(R Z7479 u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3635⟩,⟨⟨(R u40 Z357 40),(R Z5484 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1531 93),Z6674,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2591 49),(R Z7767 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4006⟩,⟨⟨(R Z771 u80 80),Z5978,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1859 100),(R Z6985 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2835 u127 127),(R Z4440 u103 103)⟩,⟨⟨Z1140,(R Z6174 u80 80),Z1140,Z1140⟩,⟨Z2178,(R Z7302 u80 80),Z2178,Z2178⟩,(R u109 (R u93 Z3150 93) 109),Z4838⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1390,(R Z6500 u28 28),Z1390,Z1390⟩,⟨(R Z2482 u104 104),(R Z7517 u28 28),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3733⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5561 u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1582 93),(R Z6753 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2676 u84 84) u124 124),(R (R Z4143 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6020,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1940 40),(R Z7077 u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2868,(R Z4630 u103 103)⟩,⟨⟨Z1192,Z6254,Z1192,Z1192⟩,⟨(R u107 Z2236 107),(R Z7402 u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4878 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5091 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R Z6340 u80 80),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7441 u28 28) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3341⟩,⟨⟨(R Z295 u78 78),Z5251,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1475 29),Z6556,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2516 113),(R Z7583 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3824⟩,⟨⟨(R u107 Z554 107),Z5698,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6805 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2769,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R Z985 u84 84),Z6078,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z2038 40),(R Z7189 u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2965,(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5115 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,Z6386,Z1304,Z1304⟩,⟨Z2329,(R (R Z7460 u64 64) u80 80),Z2329,Z2329⟩,Z3574⟩,⟨⟨Z332,Z5308,Z332,Z332⟩,⟨(R u93 Z1498 93),Z6630,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),(R Z7715 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3879⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R Z5828 u103 103),(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z6935 u28 28) u80 80),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2786,(R Z4340 u103 103)⟩,⟨⟨(R u93 Z1082 93),Z6130,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,(R Z7246 u28 28),Z2136,Z2136⟩,(R u107 Z3041 107),Z4813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z6430,Z1355,Z1355⟩,⟨(R u45 Z2386 45),(R (R Z7485 u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3645⟩,⟨⟨(R u24 Z365 24),Z5512,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1554 29),Z6684,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),Z7825,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z776,Z5990,Z776,Z776⟩,⟨(R (R u100 Z1866 100) u104 104),Z7017,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R (R Z2839 u103 103) u127 127),Z4462⟩,⟨⟨(R Z1145 u88 88),Z6194,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2185,(R Z7319 u64 64),Z2185,Z2185⟩,(R (R Z3180 u61 61) u64 64),Z4845⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5176 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,(R Z6514 u28 28),Z1395,Z1395⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7530 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3759⟩,⟨⟨(R u65 Z447 65),Z5568,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,(R Z6768 u28 28),Z1606,Z1606⟩,Z2731,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6030,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1969,Z7082,Z1969,Z1969⟩,(R (R Z2889 u88 88) u104 104),(R Z4643 u103 103)⟩,⟨⟨(R Z1196 u88 88),Z6272,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u107 Z2240 107),(R Z7407 u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u63 (R Z3237 u61 61) 63),Z4896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5061 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z6284,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7417 u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z269 u14 14),Z5213,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1409,(R Z6528 u28 28),Z1409,Z1409⟩,⟨(R u49 Z2505 49),Z7548,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3765⟩,⟨⟨Z505,(R Z5617 u103 103),Z505,Z505⟩,⟨(R Z1654 u88 88),(R (R Z6782 u28 28) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2749,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨(R Z930 u84 84),(R Z6042 u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1975,(R Z7106 u64 64),Z1975,Z1975⟩,(R u49 Z2907 49),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5098 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z6350,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u109 Z2317 109),(R Z7448 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3434⟩,⟨⟨Z308,Z5261,Z308,Z308⟩,⟨(R u93 Z1486 93),(R Z6568 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2521 113),Z7619,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3860⟩,⟨⟨(R Z559 u76 76),(R Z5728 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1733 u36 36),(R Z6817 u64 64),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2775,Z4210⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z6088,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u40 Z2046 40),(R Z7197 u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2990,Z4773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5122 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R Z6400 u64 64),Z1335,Z1335⟩,⟨(R u45 Z2337 45),(R Z7472 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3613⟩,⟨⟨(R Z348 u103 103),Z5459,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1504 29),Z6654,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2558 113),(R (R Z7722 u28 28) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3884⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5958,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1846 100),(R Z6942 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u63 Z2801 63),Z4378⟩,⟨⟨(R u24 Z1108 24),Z6150,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2157,Z7290,Z2157,Z2157⟩,(R u60 Z3060 60),Z4821⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,Z6442,Z1360,Z1360⟩,⟨(R u109 Z2412 109),Z7495,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3691⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R Z5534 u103 103),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u29 Z1565 29),Z6704,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),Z7846,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z786,Z6004,Z786,Z786⟩,⟨(R u45 Z1873 45),(R Z7068 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u40 Z2846 40),(R Z4589 u103 103)⟩,⟨⟨(R u24 Z1155 24),Z6216,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u107 Z2222 107),(R Z7347 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3196,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5066 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z6306 u28 28) u80 80),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R Z7422 u64 64) u80 80),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3318⟩,⟨⟨Z277,Z5224,Z277,Z277⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6542,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2509 113),(R Z7556 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3811⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5658,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6788 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2755,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z936,(R Z6058 u28 28),Z936,Z936⟩,⟨(R u40 Z1987 40),Z7165,(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z2942,(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5104 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z6366,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2321 109),(R (R Z7452 u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨Z320,Z5280,Z320,Z320⟩,⟨(R u93 Z1490 93),Z6582,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),Z7625,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3866⟩,⟨⟨(R u12 Z570 12),(R Z5792 u103 103),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u100 Z1750 100),(R (R Z6838 u28 28) u64 64),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2779,Z4234⟩,⟨⟨(R u20 Z1005 20),Z6106,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 (R Z2056 u36 36) 40),(R Z7204 u28 28),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,(R Z2994 u124 124),Z4779⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5129 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1344,Z6412,Z1344,Z1344⟩,⟨(R u109 Z2360 109),(R Z7476 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩,⟨⟨(R Z352 u103 103),Z5477,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1527 93),Z6664,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2586 49),(R (R Z7732 u28 28) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z748,(R Z5970 u80 80),Z748,Z748⟩,⟨(R u100 Z1853 100),Z6950,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2817,Z4406⟩,⟨⟨Z1131,Z6164,Z1131,Z1131⟩,⟨Z2165,(R Z7297 u80 80),Z2165,Z2165⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64),Z4831⟩⟩,⟨⟨⟨Z141,(R (R Z5163 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1385 u28 28),(R Z6494 u28 28),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2458 u64 64),(R Z7513 u28 28),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3707⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5552,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6733 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u60 (R u20 Z2646 20) 60),(R (R Z4137 u14 14) u78 78)⟩,⟨⟨(R u12 Z796 12),Z6012,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨Z1924,(R Z7073 u80 80),Z1924,Z1924⟩,(R u40 (R u24 Z2856 24) 40),Z4614⟩,⟨⟨Z1187,Z6238,Z1187,Z1187⟩,⟨(R u107 Z2230 107),Z7390,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3208,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5088 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1210 24),(R Z6328 u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2301 45),(R (R Z7438 u28 28) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3333⟩,⟨⟨Z289,Z5240,Z289,Z289⟩,⟨(R u29 Z1469 29),Z6550,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2513 113),(R Z7565 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3820⟩,⟨⟨(R u12 Z518 12),(R Z5680 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6799,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2762,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨Z981,Z6066,Z981,Z981⟩,⟨(R u40 Z2032 40),Z7181,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u60 Z2958 60),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5110 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z6380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2325 109),(R Z7457 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨Z328,(R Z5290 u103 103),Z328,Z328⟩,⟨(R u93 Z1494 93),Z6592,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2550 113),(R Z7701 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3875⟩,⟨⟨(R u12 Z578 12),Z5807,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1763,(R Z6921 u28 28),Z1763,Z1763⟩,Z2783,Z4334⟩,⟨⟨(R u93 Z1070 93),Z6120,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2116 109),(R Z7241 u28 28),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2999,(R Z4805 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5134 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z6424,Z1349,Z1349⟩,⟨Z2382,(R Z7481 u80 80),Z2382,Z2382⟩,Z3639⟩,⟨⟨(R u24 Z361 24),(R Z5486 u103 103),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨(R u93 Z1533 93),Z6676,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),Z7777,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4016⟩,⟨⟨(R Z772 u80 80),Z5980,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1860 100),(R Z6987 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2836 u103 103),Z4442⟩,⟨⟨(R Z1142 u88 88),Z6178,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2182,(R Z7305 u80 80),Z2182,Z2182⟩,(R u109 (R u93 Z3151 93) 109),Z4840⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5170 u14 14) u78 78) u103 103),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1391,(R Z6508 u28 28),Z1391,Z1391⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7519 u28 28),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3735⟩,⟨⟨(R u65 Z434 65),(R Z5562 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1590 93),Z6757,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2682 49),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6024,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,(R Z7078 u80 80),Z1943,Z1943⟩,Z2871,(R Z4633 u103 103)⟩,⟨⟨Z1193,Z6258,Z1193,Z1193⟩,⟨(R u107 Z2237 107),(R Z7404 u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4879 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5093 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z6342 u80 80),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u109 Z2313 109),(R (R Z7442 u28 28) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3373⟩,⟨⟨(R Z297 u78 78),Z5253,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1477 29),Z6558,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2517 113),(R (R Z7587 u28 28) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3830⟩,⟨⟨Z555,Z5700,Z555,Z555⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6807 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2770,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨(R Z986 u84 84),Z6080,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z2039 40),(R (R Z7191 u28 28) u80 80),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2978,Z4769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5116 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z6388,Z1307,Z1307⟩,⟨(R u45 Z2330 45),(R Z7468 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3575⟩,⟨⟨Z334,Z5422,Z334,Z334⟩,⟨(R u93 Z1499 93),Z6632,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),(R Z7716 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3880⟩,⟨⟨(R (R u12 Z591 12) u28 28),Z5848,(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨(R Z1788 u36 36),(R Z6936 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2787,Z4352⟩,⟨⟨(R u93 Z1083 93),Z6132,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2150,(R (R Z7247 u28 28) u64 64),Z2150,Z2150⟩,(R u107 Z3045 107),Z4814⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5141 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z6432,Z1356,Z1356⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7486 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3649⟩,⟨⟨(R u24 Z367 24),Z5516,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u29 Z1555 29),(R Z6688 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),Z7833,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4123 u14 14) u78 78)⟩,⟨⟨(R u12 Z782 12),Z5992,(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R (R u100 Z1867 100) u104 104),Z7027,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2840,Z4477⟩,⟨⟨Z1146,Z6198,Z1146,Z1146⟩,⟨Z2186,(R Z7321 u28 28),Z2186,Z2186⟩,(R (R Z3181 u61 61) u64 64),Z4847⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5183 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1396,(R Z6516 u28 28),Z1396,Z1396⟩,⟨(R (R Z2487 u80 80) u104 104),Z7532,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3760⟩,⟨⟨Z455,Z5577,Z455,Z455⟩,⟨(R (R Z1629 u28 28) u64 64),Z6772,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2734,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z883,Z6032,Z883,Z883⟩,⟨(R Z1971 u104 104),(R Z7084 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2890 u88 88) u104 104),(R Z4644 u103 103)⟩,⟨⟨(R Z1197 u88 88),Z6274,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u107 Z2241 107),(R Z7409 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3304,Z4899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24064 ok24064)
