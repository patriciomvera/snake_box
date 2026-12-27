import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s36224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 7305739405685070168100) (lf 57349)) (node (lf 794641) (lf 783709903817916440) (lf 794641) (lf 794641)) (node (lf 8412670172895966150788) (lf 9298167931624653324364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091627) (lf 1130537662727225452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13356032135) (lf 123158389325854) (lf 1098997064119550000) (lf 13356032135)) (node (lf 1062952877763674252) (lf 819750793317302302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716473472877428752) (lf 1130537656284774412) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 139104664461525) (lf 7969732107153134878732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973581) (lf 112161125417036) (lf 9076870059731589120088) (lf 1140973581)) (node (lf 134702591025301) (lf 131953073193006) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 141303352131776) (lf 1153029266276384782) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 84023517438318590189256710) (lf 9297933711458680799248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466523) (lf 864786791201767470) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 1130531062167699512) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 8560027923010472411158) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3506559) (lf 8707755005684329529380) (lf 1597575)) (node (lf 1026919682631049378) (lf 8855256894083166552088) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638143113) (lf 698140414741495816) (lf 15638143113) (lf 15638143113)) (node (lf 9298240007368015970476) (lf 9076437670186895654920) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 684626317392527492) (lf 14228414548) (lf 8707746009480191049784) (lf 684626317392527492)) (node (lf 96218744414351) (lf 1080962874132037662) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 1130512367651176462) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1153030365653811212) (lf 7986667575) (lf 7986667575))) (node (node (lf 139273) (lf 1008922877850550356) (lf 9076897092324469669996) (lf 139273)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761933) (lf 140748495478820) (lf 761933) (lf 761933)) (node (lf 3490059) (lf 9076870019049658892302) (lf 3490059) (lf 3490059))) (node (node (lf 3825410071) (lf 8265060158517142978576) (lf 3825410071) (lf 3825410071)) (node (lf 1024061) (lf 8264961099116549947444) (lf 1024061) (lf 1024061)) (node (lf 15638241477) (lf 1130531062973005892) (lf 15638241477) (lf 15638241477)) (node (lf 3162439) (lf 1107967979624464406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 1080953530431176720) (lf 8781713118765142343716) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1134990677303214104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315497029) (lf 1130533257969762312) (lf 7315497029) (lf 7315497029)) (node (lf 131407344877742) (lf 8707538817509052563464) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81000834017446539126980612) (lf 94568939438124) (lf 9003074058645175894072) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 1135012667535654942) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 1130494775867523092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7047159865) (lf 7305586271203111387150) (lf 7047159865) (lf 7047159865))) (node (node (lf 14161436819) (lf 684626313432203280) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 16107044950) (lf 1515577) (lf 1515577)) (node (lf 6375989279) (lf 1130534359494672422) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 7305649324896429572116) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462613) (lf 819738698689265688) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575599) (lf 8855301946572114755638) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 1071965573368102982) (lf 7986798663) (lf 7986798663)) (node (lf 3539285) (lf 1153040261929697302) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 107212584960024) (lf 1153052357631524902) (lf 4764803079)) (node (lf 59926672416781) (lf 14227767326) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 85221546786828) (lf 5302181903) (lf 5302181903)) (node (lf 132507124990184) (lf 9002893888271801679880) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 43433863553039) (lf 107214464008244) (lf 8781623065464292442182) (lf 43433863553039)) (node (lf 31339638464533) (lf 123151745466398) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 140747891441684) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131196) (lf 9076536752677232869390) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810731505810817156) (lf 94567664025616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532897432) (lf 8265006130714777223212) (lf 105565532897432) (lf 105565532897432)) (node (lf 827427) (lf 129752774836272) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 116558433779736) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 1008911876090347584) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 1130538760896692312) (lf 16175145191) (lf 16175145191)) (node (lf 3178857) (lf 8560036937906308562980) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 8781478931584518651940) (lf 155655)) (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 1080980466318360660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9739988966106397196292) (lf 13087637548) (lf 1099005860212703280) (lf 9739988966106397196292)) (node (lf 26941189349415) (lf 954858784151683102) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 140754333827084) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 972854491231944716) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175854089) (lf 1008918479804039244) (lf 8781713156148537688168) (lf 26939175854089)) (node (lf 9002857885867424759972) (lf 123157382692916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 8560262105793049591822) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834823) (lf 8855220860888101011472) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 918829986730311726) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437)) (node (lf 3440955) (lf 9076536757075279380502) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 9663963152) (lf 1153030367264423972) (lf 1335443)) (node (lf 1368103) (lf 864774697110732824) (lf 1368103) (lf 1368103)) (node (lf 1044953874094915720) (lf 85221278351368) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7584211023) (lf 6789068426640514777096) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 15033720928) (lf 8781541992974418231352) (lf 9597722763)) (node (lf 131403384938639) (lf 100060793061406) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 1130531059349127182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259766) (lf 8781713105571002810380) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724123619464) (lf 138551552344150) (lf 1153056760509939822) (lf 79724123619464)) (node (lf 105015777091735) (lf 13690912844) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386013) (lf 1130504672680280102) (lf 16980386013) (lf 16980386013)) (node (lf 3162383) (lf 6051207677487115059220) (lf 3162383) (lf 3162383))) (node (node (lf 48932092846103) (lf 79170609201168) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058221) (lf 7822338320538517733428) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901)) (node (lf 3293511) (lf 8781478923887937257494) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 107212584501272) (lf 1153055656032239652) (lf 13221568645)) (node (lf 3154468875) (lf 9298113859841822457880) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939107644646129676) (lf 1130537656016338952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946225) (lf 1153003977105915912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112709673787525) (lf 1080971124496269356) (lf 9076897063737167347768) (lf 112709673787525)) (node (lf 11216124835161333661712) (lf 1008918473160097822) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 47834326425623) (lf 1130511268542185492) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693417238545760312) (lf 9076473702282449567758) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3556974613) (lf 9297843639466133225488) (lf 3556974613) (lf 3556974613)) (node (lf 3825655833) (lf 138554572243056) (lf 3825655833) (lf 3825655833)) (node (lf 794713) (lf 1130538757541249062) (lf 794713) (lf 794713)) (node (lf 3440927) (lf 1071938082557001748) (lf 3440927) (lf 3440927))) (node (node (lf 119309428007063) (lf 954846689523646488) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543153) (lf 100061330128950) (lf 4362543153) (lf 4362543153)) (node (lf 16577798375) (lf 1107994370387132486) (lf 16577798375) (lf 16577798375)) (node (lf 3490135) (lf 8781713111068560949270) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617434119) (lf 1135014318682636312) (lf 1062950674377408560) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 16912449566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510207053) (lf 882790748511567884) (lf 6510207053) (lf 6510207053)) (node (lf 7986913395) (lf 9003074032256896827400) (lf 7986913395) (lf 7986913395))) (node (node (lf 81605370723237347941498886) (lf 100066497511478) (lf 9003074066341757288518) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 1135039055815114782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622493337) (lf 1130494776001740822) (lf 123709622493337) (lf 123709622493337)) (node (lf 210014640652382) (lf 972855590743572494) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 954862087049461892) (lf 105562780467216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 417835) (lf 1080958476085739564) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 134150821412912) (lf 1892581) (lf 1892581)) (node (lf 3408175) (lf 9076861015148939018260) (lf 3408175) (lf 3408175))) (node (node (lf 10551960982613777367054) (lf 138548666662936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1130533264412213352) (lf 7449976939) (lf 7449976939)) (node (lf 3342697) (lf 9076545771971115532324) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 7969876235535350530084) (lf 1106053)) (node (lf 1466531) (lf 810731501582188568) (lf 1466531) (lf 1466531)) (node (lf 15637995717) (lf 1135030259721961558) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091565) (lf 1108019659154571380) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1188963496839159812) (lf 12215148598) (lf 1099008059235991600) (lf 1188963496839159812)) (node (lf 61026184060943) (lf 1135002771930857502) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 1130493675953225742) (lf 16309182611) (lf 16309182611)) (node (lf 1135041811574325428) (lf 140746883989516) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3288473615) (lf 1135019269370642508) (lf 9003083092232709718120) (lf 3288473615)) (node (lf 31339772796967) (lf 112162400469046) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 9076770939857856561166) (lf 3514795) (lf 3514795))) (node (node (lf 819738705199775878) (lf 7822230214356251344912) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575917) (lf 95663283617838) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 1130538758749208632) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8781397859094644441110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 878297594512916496) (lf 9002983975657512042532) (lf 872488965)) (node (lf 10847144907794593103878) (lf 918817892102406168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 882790748243132424) (lf 5302231115) (lf 5302231115)) (node (lf 110620845065368920025317422) (lf 9002677715489687502856) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624270987) (lf 16912769148) (lf 8781623057767711047736) (lf 13624270987)) (node (lf 1071961176664260750) (lf 1080963973643681822) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 1130534357884059662) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913369) (lf 9076870017950147264524) (lf 7986913369) (lf 7986913369))) (node (node (lf 9731932296) (lf 684626310210977808) (lf 9731932296) (lf 9731932296)) (node (lf 100617327796375) (lf 704590) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7969669061156398088212) (lf 3326223) (lf 3326223))) (node (node (lf 31337759285257) (lf 8855391997673941401616) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 1135006070466002996) (lf 532543) (lf 532543)) (node (lf 9003074085041038983332) (lf 1130538759554515012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457359) (lf 8560181045397803286550) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074183301) (lf 819744752580083736) (lf 140748628820006) (lf 11074183301)) (node (lf 11745452171) (lf 9298239960631389061144) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 698136016963354636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194665) (lf 1044909887320358920) (lf 7584194665) (lf 7584194665))) (node (node (lf 918813498284261508) (lf 95668451000366) (lf 1153049061109858372) (lf 918813498284261508)) (node (lf 12148170899) (lf 5772001310) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 1130531059751780372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 6789140487533087719438) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 819734300642754576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511056563710617616408) (lf 7527082324569524437036) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709958095064) (lf 107762541953072) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178789) (lf 8707691946493453205524) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007049) (lf 1134990677302820888) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624304824) (lf 1080963973643943990) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 1044953871208480856) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 9076870023447705403414) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 107214597963806) (lf 140750642249776) (lf 10134560903)) (node (lf 130303739125901) (lf 918828887084204062) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510206993) (lf 972862741059141644) (lf 6510206993) (lf 6510206993)) (node (lf 9224480056519836713138) (lf 1153052355618258952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783705509597364358) (lf 1135007172595253302) (lf 9076870049835984470086) (lf 783705509597364358)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 761939) (lf 891797948437413910) (lf 761939) (lf 761939)) (node (lf 1720439936224313406) (lf 7305739393590442262542) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 47830836387863) (lf 9664380944) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1080958476085805100) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 17181138992) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 1153055654958497812) (lf 3211569) (lf 3211569))) (node (node (lf 794655) (lf 774702704026288152) (lf 794655) (lf 794655)) (node (lf 11953940565910645915652) (lf 1080969471202082880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162479) (lf 972867685371478052) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 9076680879959936892964) (lf 1597573)) (node (lf 10773348927598900822020) (lf 7527091320773662916632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15637995657) (lf 1130480481410842632) (lf 15637995657) (lf 15637995657)) (node (lf 139104127393965) (lf 140754334695542) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84122371432581) (lf 13691543628) (lf 1108016358136594480) (lf 84122371432581)) (node (lf 61026049777679) (lf 98961281417246) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 828747553117241358) (lf 64327135158293) (lf 64327135158293)) (node (lf 974903) (lf 1153022669072302092) (lf 974903) (lf 974903))) (node (node (lf 3288473613) (lf 131954482479182) (lf 1153056760107286632) (lf 3288473613)) (node (lf 30239992635415) (lf 12885540928) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 9003074035555431710734) (lf 3227913) (lf 3227913))) (node (node (lf 1677910037) (lf 7822284257551779889168) (lf 1677910037) (lf 1677910037)) (node (lf 499765) (lf 1008901980485763118) (lf 499765) (lf 499765)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 972859988790083606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 8781695104366632828964) (lf 2483134469)) (node (lf 127005875364007) (lf 954846689524039704) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053954476615417994) (lf 972862740790706184) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317913796782) (lf 675614714117668872) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167489035) (lf 918841537910636588) (lf 8781695115361749106744) (lf 5167489035)) (node (lf 62125695688749) (lf 954868679756480542) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117540287063797563540) (lf 140747891392526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986683961) (lf 1153002877996924942) (lf 7986683961) (lf 7986683961))) (node (node (lf 12013707411) (lf 6641512492847125954576) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 123159530176596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 1130531060959739942) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 9076473705580984451092) (lf 3408153) (lf 3408153))) (node (node (lf 5973155865) (lf 10200793112) (lf 5973155865) (lf 5973155865)) (node (lf 4228243487) (lf 9298167918430513791028) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567)) (node (lf 3342673) (lf 1153030366324899862) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 89620398850072) (lf 9003056034351061729318) (lf 1105927)) (node (lf 26941055131685) (lf 12214255646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097415308) (lf 738675560435449868) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 7231952413996934955016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891648401540) (lf 98966985883700) (lf 1153051260133146692) (lf 918828891648401540)) (node (lf 16308920467) (lf 116554004594718) (lf 16308920467) (lf 16308920467)) (node (lf 5973401685) (lf 1130534358286712852) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585126035516) (lf 8560027918612425900046) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 99516071190661) (lf 954842291477135376) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 9297969755648862617644) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589652184) (lf 118757658394672) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326245) (lf 9002902902068126203924) (lf 3326245) (lf 3326245))) (node (node (lf 7969822186296669536392) (lf 100065759117336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441922744) (lf 8265060184905422045248) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 1071975468972752984) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 6789149506826970382372) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 10939383838) (lf 140750776483888) (lf 11208351879)) (node (lf 130304812884109) (lf 1008900880973791262) (lf 130304812884109) (lf 130304812884109)) (node (lf 7584096273) (lf 1130533258238197772) (lf 7584096273) (lf 7584096273)) (node (lf 7852433461) (lf 1153002877862707212) (lf 7852433461) (lf 7852433461))) (node (node (lf 95667176464518) (lf 954870336271843392) (lf 9003056061838852423768) (lf 95667176464518)) (node (lf 103916265447573) (lf 112161863598126) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810643) (lf 1071941933532561430) (lf 1810643) (lf 1810643)) (node (lf 141303419248833) (lf 8781478919489890746382) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 47832446984211) (lf 7527046280379342618640) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564843) (lf 819750794927980590) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 891813891691561016) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 6789140491931134230550) (lf 3424565) (lf 3424565))) (node (node (lf 204817) (lf 9297933715856727310360) (lf 204817) (lf 204817)) (node (lf 15369674949) (lf 954875276960628812) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930605) (lf 140754334580840) (lf 68727060930605) (lf 68727060930605)) (node (lf 3482023) (lf 1098968476816900132) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 7969822192339821985828) (lf 90117)) (node (lf 794689) (lf 8264925054926368129048) (lf 794689) (lf 794689)) (node (lf 1630279) (lf 1008922871206674510) (lf 1630279) (lf 1630279)) (node (lf 132507057873101) (lf 1108015261108060268) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7305658333200028598407) (lf 131954482479134) (lf 1108004263508508720) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 864786790262095902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890732048) (lf 1107970729880502284) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 139104664461493) (lf 1153011673955860492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175854093) (lf 112163272900684) (lf 1153052360986968152) (lf 26939175854093)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 90170355744804) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 7969885230639977381902) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 6715398548333900709904) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1062950677531951160) (lf 1990819) (lf 1990819)) (node (lf 3211577) (lf 8707601875600417259542) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3539327) (lf 8781541981979301953572) (lf 1204363)) (node (lf 1026915284114751620) (lf 9297978751853001097240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557845958852) (lf 738675560167014408) (lf 127557845958852) (lf 127557845958852)) (node (lf 9298226494919463764140) (lf 5534689829625983565832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1138699) (lf 14228676692) (lf 9002893914660080746552) (lf 1138699)) (node (lf 131403384971431) (lf 1135006070465789982) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 972862741193359374) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577872102) (lf 8707836057283482812428) (lf 16577872102) (lf 16577872102))) (node (node (lf 3288473609) (lf 1135023665269669972) (lf 1153055660864077932) (lf 3288473609)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1024093) (lf 140754334023716) (lf 1024093) (lf 1024093)) (node (lf 3522827) (lf 1153052356020912142) (lf 3522827) (lf 3522827))) (node (node (lf 5972893719) (lf 8855355968876922372112) (lf 5972893719) (lf 5972893719)) (node (lf 12953559221) (lf 7822284277342989189172) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 1062957274601717828) (lf 15638241445) (lf 15638241445)) (node (lf 3211591) (lf 140747555078166) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 1080971122617221136) (lf 9076861023945032040484) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 954846689658306584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167947789) (lf 1071941932593037320) (lf 5167947789) (lf 5167947789)) (node (lf 1974385) (lf 8781325793804024987656) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743115) (lf 1008900885470511148) (lf 9076861034940148318264) (lf 95117487743115)) (node (lf 11215908654132681342992) (lf 112155421147166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426915254343) (lf 85222083657748) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825528) (lf 7969669057857863204878) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7748434236364146507923) (lf 7822104113566684741648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 16912449622) (lf 31339772813337) (lf 31339772813337)) (node (lf 778271) (lf 1098969578946330662) (lf 778271) (lf 778271)) (node (lf 3522845) (lf 8560027921910960783380) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507029) (lf 864774695634059288) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 9298023804341949300790) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631)) (node (lf 3359063) (lf 8781695096670051434518) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 1008895936929988632) (lf 1153056755678101542) (lf 1543626759)) (node (lf 33538124849165) (lf 704542) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 137998104920076) (lf 7449731087) (lf 7449731087)) (node (lf 140753663541484) (lf 8781623031379431981064) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 43433863667727) (lf 1080962877555081268) (lf 8781695123058330501190) (lf 43433863667727)) (node (lf 64325255864357) (lf 131948912230430) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385241) (lf 140754333892628) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 1153011674090078222) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 954846693886673028) (lf 95667175669776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532881048) (lf 918828887218683948) (lf 105565532881048) (lf 105565532881048)) (node (lf 843843) (lf 138004547862576) (lf 843843) (lf 843843)) (node (lf 3326247) (lf 1153049057888632852) (lf 3326247) (lf 3326247))) (node (node (lf 172045) (lf 10201251864) (lf 172045) (lf 172045)) (node (lf 1630403) (lf 1080969471202017344) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 140751985139800) (lf 16175145189) (lf 16175145189)) (node (lf 3211625) (lf 8707610890496253411364) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548871) (lf 3391869) (lf 9002839860469435924516) (lf 548871)) (node (lf 1351843) (lf 7527082313574408159256) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 8855446078252865290324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 1108016360619688046) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1188959098322862084) (lf 11678277678) (lf 1108013059601662000) (lf 1188959098322862084)) (node (lf 34637904994343) (lf 95663283355678) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933395) (lf 698139315632504846) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980596) (lf 1044912086343614476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973577) (lf 1080976071694614604) (lf 9003074085033454960744) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 131953475846196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 891802896575283236) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 8707836058382994440206) (lf 3350935) (lf 3350935))) (node (node (lf 819738705199775878) (lf 9297942718657935556624) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150015983770) (lf 918829987267182638) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1098979474550980664) (lf 7852597349) (lf 7852597349)) (node (lf 3473723) (lf 1153011674626949142) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 10939924496) (lf 8560262117887677497380) (lf 1597587)) (node (lf 30239724199943) (lf 8265006119719660945432) (lf 30239724199943) (lf 30239724199943)) (node (lf 127557845958792) (lf 137997836484616) (lf 127557845958792) (lf 127557845958792)) (node (lf 7584210991) (lf 7969660047360073564168) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 15033983072) (lf 9002902921859335503928) (lf 11476770955)) (node (lf 855780147877691534) (lf 954863182198259742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577773750) (lf 9003074034455920082956) (lf 16577773750) (lf 16577773750))) (node (node (lf 79724123619464) (lf 1135030264486920288) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 882796796832153638) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 675621311187435540) (lf 3211535) (lf 3211535))) (node (node (lf 1677893641) (lf 1008885487811280912) (lf 1677893641) (lf 1677893641)) (node (lf 16980091061) (lf 918833285802065972) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 1098986071620747332) (lf 16443547845) (lf 16443547845)) (node (lf 3342663) (lf 1153022669743390742) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 1153056755543883812) (lf 10000375941)) (node (lf 11745468587) (lf 1080947480969527320) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 1107970729612066824) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211049) (lf 738665108900970504) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552868493) (lf 1135014320024813612) (lf 1153030369411907652) (lf 112711552868493)) (node (lf 1466419) (lf 1080976068271767582) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 891797948303196180) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 1153003977508569102) (lf 2072827) (lf 2072827))) (node (node (lf 5704458261) (lf 9663922192) (lf 5704458261) (lf 5704458261)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490649) (lf 140748629696550) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490079) (lf 1098959680723877908) (lf 3490079) (lf 3490079))) (node (node (lf 101715094446217) (lf 83568655319064) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568176) (lf 1008906378532208694) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257863) (lf 1130538759688732742) (lf 15638257863) (lf 15638257863)) (node (lf 3178841) (lf 9003074039953478221846) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4764917767) (lf 1335326) (lf 1071957873766367280) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 783720896249823262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583948877) (lf 1130511268005314572) (lf 7583948877) (lf 7583948877)) (node (lf 16577896691) (lf 9076861008551869251592) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370723245044590043142) (lf 100066497577014) (lf 9076861042636729712710) (lf 81605370723245044590043142)) (node (lf 93091568025196665124454420) (lf 95669054717996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564368537) (lf 85222217875478) (lf 14564368537) (lf 14564368537)) (node (lf 210014640652350) (lf 1071934784022118414) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 954862087250813060) (lf 112159850332176) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1414164371881738282) (lf 8265096202707324796972) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925349) (lf 138005084799024) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 1153051256911921172) (lf 3457327) (lf 3457327))) (node (node (lf 253977) (lf 6420241640352802766872) (lf 253977) (lf 253977)) (node (lf 11953940565911115702338) (lf 8855392024062220468288) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040960235) (lf 1071984265065775208) (lf 16040960235) (lf 16040960235)) (node (lf 3195245) (lf 828752495148138532) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 8560172045895129923620) (lf 1138821)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 1135039055815114838) (lf 13356277897) (lf 13356277897)) (node (lf 132507057627309) (lf 1130538762775740532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84122371432583) (lf 12886237248) (lf 1108015258624950320) (lf 84122371432583)) (node (lf 25841409253391) (lf 819754091852234782) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089987672217763986) (lf 747682759824424974) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 116561319460942) (lf 9076870068527682142312) (lf 1140957193)) (node (lf 31339772698647) (lf 12214517814) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 1130531060825522212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 8781695092272004923406) (lf 3547567) (lf 3547567))) (node (node (lf 100065759912070) (lf 9297969740255699828752) (lf 100065759912070) (lf 100065759912070)) (node (lf 532541) (lf 1080959575597367342) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 140749837656120) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 9076545764274534137878) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 878300893047848976) (lf 9076770951952484466724) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 918817892639277080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214667) (lf 1130511267736879112) (lf 5302214667) (lf 5302214667)) (node (lf 132507192090799) (lf 9076464691784659927048) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7453250302387237781643) (lf 16913031292) (lf 9002983986652628320312) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 1135007169977434142) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 1098963530759962638) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913337) (lf 1153052355886694412) (lf 7986913337) (lf 7986913337))) (node (node (lf 1204243) (lf 83572547584016) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 15033172046) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 972868789379727398) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 8707538824106122330132) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 9298113855443775946768) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 8265096207105371308084) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 140750642962500) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8707754997987748134934) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 9002839861568947552294) (lf 13221666949)) (node (lf 15772016811) (lf 11543085086) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 698139315498287116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695729) (lf 1062924286098276360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7527046280383705464964) (lf 107214061289518) (lf 8781713136357328388164) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 123151745400862) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 1062934734143586324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585663037532) (lf 7231862345302922264590) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 99516071190675) (lf 864770297587548176) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719541) (lf 810742496161595436) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564942040) (lf 138001863180336) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 9002839851673342902292) (lf 3195173) (lf 3195173))) (node (node (lf 828746454143238280) (lf 94568200896536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 9298167919530025418806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1130531064315183192) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 1153052356557783062) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 105564055535646) (lf 972886377069330480) (lf 11208302727)) (node (lf 103915460010125) (lf 94563234840606) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583948817) (lf 1044920335097200652) (lf 7583948817) (lf 7583948817)) (node (lf 2007157) (lf 639588116121894924) (lf 2007157) (lf 2007157))) (node (node (lf 79174434898054) (lf 918841539252813888) (lf 1153056757825585222) (lf 79174434898054)) (node (lf 134702591025331) (lf 131952938975276) (lf 134702591025331) (lf 134702591025331)) (node (lf 680011) (lf 1130512368188047382) (lf 680011) (lf 680011)) (node (lf 141304224686305) (lf 7969822180245194080270) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 47832447000599) (lf 123154966773776) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 9298167914032467279916) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 17181925424) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 1153056754470141972) (lf 3244337) (lf 3244337))) (node (node (lf 4362330137) (lf 774702704563159064) (lf 4362330137) (lf 4362330137)) (node (lf 14295867589) (lf 1135012667535835200) (lf 14295867589) (lf 14295867589)) (node (lf 1941613) (lf 1108013062084804712) (lf 1941613) (lf 1941613)) (node (lf 3244399) (lf 1044925280483147812) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1153029267752779812) (lf 1138823)) (node (lf 99517413499013) (lf 819738700300075032) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143173) (lf 698136016694919176) (lf 15638143173) (lf 15638143173)) (node (lf 9298240007368016167116) (lf 5239505895649074839560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731907717) (lf 13691805772) (lf 140753461166128) (lf 9731907717)) (node (lf 91277957943850287122169894) (lf 954862082686615582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327403610181) (lf 882790748645785614) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798679) (lf 7969876222341210996748) (lf 7986798679) (lf 7986798679))) (node (node (lf 139277) (lf 138551552344142) (lf 9003083094431732973676) (lf 139277)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369941) (lf 1098968479434702884) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 9076861011850404134926) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 8265006115321614434320) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 1080959575597432878) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 972885282054144068) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 1044917583901753366) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 89619861979152) (lf 9003056033251550101540) (lf 4630618117)) (node (lf 819750800901554310) (lf 83568655712280) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 1044920334828765192) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 6789077433839769534472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3020038157) (lf 94568939372588) (lf 9003056044246666379320) (lf 3020038157)) (node (lf 62126769446959) (lf 105558888153118) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406036) (lf 698140415546802196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597337) (lf 6051207674188580175886) (lf 7852597337) (lf 7852597337))) (node (node (lf 14161191059) (lf 6715299469142098378768) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 131955623329876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778327) (lf 1062940781927301158) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 1153003977911222292) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846089) (lf 774702701744472088) (lf 48932092846089) (lf 48932092846089)) (node (lf 516143) (lf 864791189248278582) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 8560262110191096102934) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006706695) (lf 107212584894488) (lf 1153049059096592422) (lf 1006706695)) (node (lf 24741897609229) (lf 12885426206) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130493675819008012) (lf 5302214727) (lf 5302214727)) (node (lf 141303419363565) (lf 8707691939896383438856) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 954862087988478004) (lf 9003083072441500418116) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1008922871206674462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603545) (lf 1098963531162615828) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088509751603462204) (lf 8707601871202370748430) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 117108257235077) (lf 1008885487810887696) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532897460) (lf 819749695953223724) (lf 105565532897460) (lf 105565532897460)) (node (lf 843877) (lf 138003205521456) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 1153030366190682132) (lf 3162407) (lf 3162407))) (node (node (lf 972878684850667656) (lf 105563317338136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441906360) (lf 9298077853035035983936) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076870068535266164902) (lf 1130534362850115672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 7231871364596804927524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 13086867486) (lf 1044953867785797680) (lf 13355835527)) (node (lf 846771849111306380) (lf 1080958476085461022) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271053890732108) (lf 1071941932861472780) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 68727329169461) (lf 1153003977374351372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 107215269314624) (lf 9076843038133824847960) (lf 95667109314694)) (node (lf 134702859493557) (lf 11677581358) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810635) (lf 1098963531296833558) (lf 1810635) (lf 1810635)) (node (lf 141304157569248) (lf 9002839848374808018958) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 47832447049751) (lf 774698305979777040) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 819750795464851502) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891)) (node (lf 3522869) (lf 7231862349700968775702) (lf 3522869) (lf 3522869))) (node (node (lf 532505) (lf 7527055291976643887128) (lf 532505) (lf 532505)) (node (lf 14295801989) (lf 8265096220299510841420) (lf 14295801989) (lf 14295801989)) (node (lf 62129722466349) (lf 1071986464089030764) (lf 62129722466349) (lf 62129722466349)) (node (lf 3252619) (lf 1107975676205858852) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 8560118002699601379364) (lf 155653)) (node (lf 10625756967207314849808) (lf 8855220865286147522584) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12027736550504854511682) (lf 123151745466446) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057873069) (lf 1130538762238869612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1122313) (lf 138551552344094) (lf 1062977062656868400) (lf 1122313)) (node (lf 1062952877763625100) (lf 918829986595848222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890715664) (lf 1130538755796418572) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 139104664330421) (lf 1153012773467504652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140973581) (lf 954875284275494988) (lf 9076897081329353392216) (lf 1140973581)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 137999715532836) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 9076689875064563744782) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 783705505234534416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1400987) (lf 8855301942174068244526) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 1130533261190987832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 8781388851895389683734) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 878285499884830736) (lf 9002902910864219226148) (lf 1335435)) (node (lf 1026919682161262724) (lf 864774696573861912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118760544960648) (lf 747682759421771784) (lf 118760544960648) (lf 118760544960648)) (node (lf 9298240007367613317292) (lf 6051198663690790535176) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1006739467) (lf 1335382) (lf 1153029269094957112) (lf 1006739467)) (node (lf 131403384971407) (lf 864791188308672542) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 1130522263255973902) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259766) (lf 8707908114877520871436) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 401425) (lf 1135023667417153620) (lf 1153056760375722092) (lf 401425)) (node (lf 101717107957911) (lf 13690847308) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 91269867372582) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 9076897040647423164430) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301641) (lf 9298077826646756917264) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 864790090273521716) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413)) (node (lf 3227975) (lf 7231952421693516349462) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 9076870031144286797860) (lf 10000343173)) (node (lf 1400875) (lf 8265096191712208519192) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 1130534357481406472) (lf 7315496973) (lf 7315496973)) (node (lf 62129856946281) (lf 9002686722688942260232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112709673787531) (lf 1008913530458210348) (lf 9003083065844430651448) (lf 112709673787531)) (node (lf 11216124826914795126800) (lf 954875276826345502) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 137998641790996) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 8707538820807587446798) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1220629) (lf 8264825971336519286800) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 131956428636256) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 1130537658029604902) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 828743699055116308) (lf 3359007) (lf 3359007))) (node (node (lf 101715094462601) (lf 918817891967811608) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 7822338321638029361206) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1098987171132375110) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 9076843001849941131286) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617368583) (lf 1008913529116033048) (lf 972878680487821360) (lf 2617368583)) (node (lf 59926403915789) (lf 15033171998) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 828747552983023628) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663541480) (lf 8707908112678497615880) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 81604190059559036492267526) (lf 1135006073083625524) (lf 9076843028238220197958) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 138546787303454) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438565912) (lf 738675561106538518) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513899808129212) (lf 7969741115451901263886) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 954862087250813074) (lf 98965710602256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516157) (lf 7822338316140471222316) (lf 516157) (lf 516157)) (node (lf 843811) (lf 130852286480432) (lf 843811) (lf 843811)) (node (lf 3375405) (lf 8781713109969049321492) (lf 3375405) (lf 3375405))) (node (node (lf 1279072875734794252) (lf 123155503644696) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1663171) (lf 1135012667535769664) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 140754334449752) (lf 131957033582820) (lf 131957033582820)) (node (lf 3228009) (lf 8781397866791225835556) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 9076626836764408348708) (lf 155659)) (node (lf 1368227) (lf 810731501045317656) (lf 1368227) (lf 1368227)) (node (lf 126457193447558) (lf 9298167936022699835476) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057823917) (lf 1130538762373087342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1188963496369373188) (lf 12080930868) (lf 140753058463792) (lf 1188963496369373188)) (node (lf 26941189316623) (lf 1008901980485435422) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 698140415144149006) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 1071933684510490636) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3288473615) (lf 1080976073842098252) (lf 9076861061328427384936) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1130512369127571492) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 8781623034677966864398) (lf 3449251) (lf 3449251))) (node (node (lf 83573018345606) (lf 7084360451406527102992) (lf 83573018345606) (lf 83573018345606)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1130537659237564472) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 747680004737122326) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 13087408144) (lf 8707836070477622345764) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 8855301930079440338968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127557845942408) (lf 828747552714588168) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129856700463) (lf 8707529810309797806088) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624254603) (lf 16107462768) (lf 1153030368606601272) (lf 13624254603)) (node (lf 1071961176664260774) (lf 100061329932318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 1130533258372415502) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259766) (lf 9076861010750892507148) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 9731948684) (lf 1135039058432458864) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669479) (lf 131955086458956) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 1130511269750145062) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 6789077440436839301140) (lf 3244303) (lf 3244303))) (node (node (lf 3825410069) (lf 1080943082922950672) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 8265060178308352278580) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 9076680872263355498518) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 972868784883105830) (lf 11074117765)) (node (lf 11611234443) (lf 1134990677303279640) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1130538755527983112) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 7305658325498614562824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552835717) (lf 918829992434565166) (lf 8707836088069808390212) (lf 112711552835717)) (node (lf 3691421747) (lf 1135019264605519902) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1130512368053829652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 6125057700878335901710) (lf 2056435) (lf 2056435))) (node (node (lf 46732801155093) (lf 783705503086919696) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 783720898397323308) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474265) (lf 101165472088112) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244321) (lf 140747420860436) (lf 3244321) (lf 3244321))) (node (node (lf 119307280490633) (lf 1008889885857398808) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 8265096208204882935862) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 140750777180230) (lf 15638257831) (lf 15638257831)) (node (lf 3211609) (lf 9076861016248450646038) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4765048839) (lf 1597470) (lf 1098979471933243440) (lf 4765048839)) (node (lf 95119232770189) (lf 810742494416699422) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231057) (lf 891797947766325260) (lf 5302231057) (lf 5302231057)) (node (lf 16443662515) (lf 1153051256106614792) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387275) (lf 107214598225974) (lf 1153051260267364422) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 112161729380396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272217) (lf 137998776008726) (lf 15101272217) (lf 15101272217)) (node (lf 210014640521278) (lf 1098956382188994574) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1237015) (lf 9664315408) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 8855392013067104190508) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 135250333057072) (lf 1990885) (lf 1990885)) (node (lf 3522863) (lf 9003083046053221351444) (lf 3522863) (lf 3522863))) (node (node (lf 253969) (lf 6641602569237720039448) (lf 253969) (lf 253969)) (node (lf 11953868503918561476612) (lf 9298113881832055013440) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906726091) (lf 1130534363923857512) (lf 15906726091) (lf 15906726091)) (node (lf 3244397) (lf 882795691481890852) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 8781532974780047196196) (lf 1204357)) (node (lf 10773132750418740527108) (lf 8855247886883911794712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638143175) (lf 9298240000213807661152) (lf 15638143175) (lf 15638143175)) (node (lf 139104127590605) (lf 140753864188020) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731907719) (lf 13087801408) (lf 140753326932016) (lf 9731907719)) (node (lf 61026049810471) (lf 864790088797028382) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 1130494775464869902) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 8707691942095406694412) (lf 974963) (lf 974963))) (node (node (lf 26939175837705) (lf 13086933070) (lf 1153052362060709992) (lf 26939175837705)) (node (lf 65424767508519) (lf 123157516910646) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 1062939682415673380) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 9003056021156922195982) (lf 3178761) (lf 3178761))) (node (node (lf 100065692762246) (lf 7527136352371890192400) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389140541) (lf 1135002771931119662) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 140754334187576) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 1153012774138593302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 878301992559493136) (lf 1153040262869221412) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8855355973274968883224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 891797947497889800) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058031) (lf 1153002877594271752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 783720904101576748) (lf 9076770962947600744504) (lf 1155085)) (node (lf 35737416622125) (lf 918839882200645662) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 1107970730014720014) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815065) (lf 6051198666989325418510) (lf 7986815065) (lf 7986815065))) (node (node (lf 1543675923) (lf 6346364587667236257808) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 16107044942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 1130522264866586662) (lf 794719) (lf 794719)) (node (lf 3162391) (lf 8781325800401094754324) (lf 3162391) (lf 3162391))) (node (node (lf 3825410057) (lf 8855446040869469945872) (lf 3825410057) (lf 3825410057)) (node (lf 4228309023) (lf 9298113875234985246772) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 140754334285892) (lf 7449944167) (lf 7449944167)) (node (lf 3211601) (lf 8781541974282720559126) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221798021) (lf 878307490654584856) (lf 1153030367398641702) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 11677319198) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464460) (lf 1130484879725854732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194609) (lf 1071931485487235080) (lf 7584194609) (lf 7584194609))) (node (node (lf 918828891648401546) (lf 1135014320159031342) (lf 9003074065242245660740) (lf 918828891648401546)) (node (lf 12282388627) (lf 131948912164894) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1130533258775068692) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 7305649321597894688782) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 117108257235091) (lf 918813493921300496) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107974297) (lf 7822230229749414133804) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668572) (lf 108862053597232) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 9002893894868871446548) (lf 3227941) (lf 3227941))) (node (node (lf 972861642219094152) (lf 95667712540696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 918839882334961728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1062968269717995608) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 1153056754604359702) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355786375) (lf 107215269134366) (lf 1044943972181000240) (lf 13355786375)) (node (lf 130304812884133) (lf 954857684640038942) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096333) (lf 1130531059214909452) (lf 7584096333) (lf 7584096333)) (node (lf 8389566549) (lf 8781289767206029213708) (lf 8389566549) (lf 8389566549))) (node (node (lf 783705509597364358) (lf 105564055650368) (lf 8707908156658962727000) (lf 783705509597364358)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 1558297154291384394) (lf 1044920335768289302) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304224686273) (lf 8560117990604973473806) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 30238650327059) (lf 131951059927056) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056381) (lf 9298239971626505338924) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887)) (node (lf 3309873) (lf 6125057705276382412822) (lf 3309873) (lf 3309873))) (node (node (lf 6509813785) (lf 8264916047727113371672) (lf 6509813785) (lf 6509813785)) (node (lf 15369609413) (lf 9298167925027583557696) (lf 15369609413) (lf 15369609413)) (node (lf 68727060930667) (lf 1130538761970434152) (lf 68727060930667) (lf 68727060930667)) (node (lf 3285391) (lf 1062939679261065252) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 7969885242734605287460) (lf 1204359)) (node (lf 125906229502117) (lf 7822239225953552613400) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564237449) (lf 698139315229851656) (lf 14564237449) (lf 14564237449)) (node (lf 9298240007368016167084) (lf 630578717843881992) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268778629) (lf 1335374) (lf 140753863868464) (lf 10268778629)) (node (lf 91277957943850287122169870) (lf 98961818288158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 1130511268139532302) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 8560172032700990390284) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 116561319477332) (lf 9076870070726705397868) (lf 3288473613)) (node (lf 65424633159703) (lf 12885606464) (lf 65424633159703) (lf 65424633159703)) (node (lf 761941) (lf 1130537657895387172) (lf 761941) (lf 761941)) (node (lf 3293449) (lf 1153051256509267982) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 9298023783451228373008) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 9298167915131978907694) (lf 499757) (lf 499757)) (node (lf 15906709733) (lf 1130522266879852612) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 1062931982679670806) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 107212048023568) (lf 9076843009546522525732) (lf 2483200005)) (node (lf 1035927981531652258) (lf 1008889885857792024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5167996997) (lf 1130531058946473992) (lf 5167996997) (lf 5167996997)) (node (lf 131957436268718) (lf 7305586267904576503816) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5167521805) (lf 107213927071788) (lf 9076843020541638803512) (lf 5167521805)) (node (lf 62125695688721) (lf 1008911876090232862) (lf 62125695688721) (lf 62125695688721)) (node (lf 9002984002601856041108) (lf 738675560972320788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597305) (lf 6124994650483552600078) (lf 7852597305) (lf 7852597305))) (node (node (lf 12013723795) (lf 7084234350616960499728) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 138552693194836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 1130533259983028262) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 6125057704176870785044) (lf 3391773) (lf 3391773))) (node (node (lf 84628054252196339615170568) (lf 783709901133430808) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516127) (lf 864791189785149494) (lf 516127) (lf 516127)) (node (lf 7449927751) (lf 1062958374113345606) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 8707836062781040951318) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543577607) (lf 954852741401444376) (lf 9076861025044543668262) (lf 1543577607)) (node (lf 26941055082509) (lf 13690830878) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 747682759690207244) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363561) (lf 8781478916191355863048) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 25840603766799) (lf 954870335466537012) (lf 8560262136579375169606) (lf 25840603766799)) (node (lf 1482805) (lf 1080980466318344222) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1130537656821645332) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 8781388847497343172622) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117110136316053) (lf 1080943082922557456) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845495992472) (lf 8264961094718503436332) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 876645) (lf 127553751547952) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 8707836061681529323540) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850651272) (lf 112160387203096) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 565315) (lf 954868679756595264) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1130537661385048152) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 116561319460894) (lf 1062968266563715120) (lf 11208417415)) (node (lf 1062952877763674276) (lf 1135001672419213342) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513262256589733904) (lf 1130534357749841932) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 139104664576181) (lf 738667307924226060) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 1008913531800387648) (lf 8781713147352444665944) (lf 1187857)) (node (lf 101716973625493) (lf 11677646894) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 1107970730551590934) (lf 2056413) (lf 2056413)) (node (lf 141304157569216) (lf 9076626824669780443150) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 47832446984199) (lf 8264916043329066860560) (lf 47832446984199) (lf 47832446984199)) (node (lf 2056383) (lf 8264961095818015064110) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 1130522266074546232) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 7305649325995941199894) (lf 3359031) (lf 3359031))) (node (node (lf 794649) (lf 783709903281045528) (lf 794649) (lf 794649)) (node (lf 15369543813) (lf 8855392030659290234956) (lf 15369543813) (lf 15369543813)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375481) (lf 140748494602276) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 8707691955289546227748) (lf 90119)) (node (lf 303139) (lf 9297942723055982067736) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 131948912230478) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639725) (lf 1099009161364930670) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9739988966106397196292) (lf 11544059948) (lf 1071984262045827120) (lf 9739988966106397196292)) (node (lf 1433647) (lf 95662746484766) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 140747891376140) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 828739301008605196) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1140973577) (lf 112163272966220) (lf 1153056759033544792) (lf 1140973577)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 828752501791981604) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 1153030365788028942) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 7822203192758487072784) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056363) (lf 9298023799943902789678) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1071957876786708536) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 9002749780780306956310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 107212047630352) (lf 9076689887159191650340) (lf 1597579)) (node (lf 8412526040113556504708) (lf 7822284261949826400280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556637982856) (lf 1130494775062216712) (lf 127556637982856) (lf 127556637982856)) (node (lf 1957999) (lf 666607514862911496) (lf 1957999) (lf 1957999))) (node (node (lf 9814001136676590682123) (lf 1597526) (lf 8707755016679445807160) (lf 9814001136676590682123)) (node (lf 131404458746023) (lf 918834384642424862) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 1044920335231418382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577872054) (lf 1153049057351761932) (lf 16577872054) (lf 16577872054))) (node (node (lf 79724190736521) (lf 131954482479190) (lf 9076897093423981297774) (lf 79724190736521)) (node (lf 105015777091751) (lf 116561923440716) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 137999849750566) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1153056754067488782) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 954842291477528592) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980123837) (lf 9298023803242437673012) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933)) (node (lf 3260743) (lf 8707691947592964833302) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 89620398456856) (lf 9076897052742051069988) (lf 11074084997)) (node (lf 3154485291) (lf 8855392002071987912728) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1098963530357309448) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211053) (lf 9076473698983914684424) (lf 7584211053) (lf 7584211053))) (node (node (lf 95117487743109) (lf 1080958479508570156) (lf 9076870042139403075640) (lf 95117487743109)) (node (lf 11216124835161333678096) (lf 112155958018078) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65426915254295) (lf 882790749048438804) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 8781325797102559870990) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5704425491) (lf 8855121781696298680336) (lf 5704425491) (lf 5704425491)) (node (lf 4362543159) (lf 138553498501216) (lf 4362543159) (lf 4362543159)) (node (lf 794717) (lf 1107976778201088038) (lf 794717) (lf 794717)) (node (lf 3408159) (lf 1062930883168043028) (lf 3408159) (lf 3408159))) (node (node (lf 119307280507017) (lf 83568118448152) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575921) (lf 918834385313693750) (lf 4362575921) (lf 4362575921)) (node (lf 16040927463) (lf 1130537660177088582) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 1153049058022850582) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 1080971123154092056) (lf 1044936275599491120) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 16107044894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644899552838074382) (lf 1130504670935449612) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663525096) (lf 8781713103371979554824) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 81605370651179753903570950) (lf 1135014320561684532) (lf 1153049061244076102) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337380) (lf 1135030259721961502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272277) (lf 747682760361295894) (lf 15101272277) (lf 15101272277)) (node (lf 9335178535360133824700) (lf 1153012773601722382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7822230218758660702340) (lf 100065222246416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 138004682096688) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 9003074038853966594068) (lf 3457325) (lf 3457325))) (node (node (lf 2080563215) (lf 131951596797976) (lf 2080563215) (lf 2080563215)) (node (lf 1728707) (lf 954868679890862144) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1062977065811017832) (lf 1925227) (lf 1925227)) (node (lf 3309929) (lf 9002758795676143108132) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7822230218754297856024) (lf 1400995) (lf 1400995)) (node (lf 14564253893) (lf 9298239993616737894484) (lf 14564253893) (lf 14564253893)) (node (lf 139104396091597) (lf 140753461534830) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1188963496839159814) (lf 12214255651) (lf 1071986461069115440) (lf 1188963496839159814)) (node (lf 61026184060967) (lf 1080959575597105182) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 738675560569667598) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 1098955282677366796) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 139279) (lf 1135019267223158860) (lf 1153051262549065832) (lf 139279)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 972867689868099620) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 9002983963562884136974) (lf 3482023) (lf 3482023))) (node (node (lf 100065759912082) (lf 810727102998806544) (lf 100065759912082) (lf 100065759912082)) (node (lf 4362575925) (lf 8855355985369596788782) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 1107986673805738040) (lf 7047258149) (lf 7047258149)) (node (lf 3522875) (lf 7305658333195195957270) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 783715955024183312) (lf 8781623046772594769956) (lf 1089541)) (node (lf 10847144912193109418018) (lf 9298023787849274884120) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663051) (lf 1130504670667014152) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 8781316786604770230280) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 16107724912) (lf 8560262128882793775160) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1008906378532012062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 1071941932995690510) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 1153051256375050252) (lf 7986913385) (lf 7986913385))) (node (node (lf 9731948680) (lf 1135039060579942512) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669463) (lf 138552156323916) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 891803996086911014) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 5972893717) (lf 1134986279256702992) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 9298077846437966217268) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1107993270875504708) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 1153029266813255702) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 878296495538143256) (lf 1107976775717486630) (lf 13221601413)) (node (lf 15772000427) (lf 9298167903037351002136) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464516) (lf 140747891343368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210993) (lf 828737101985349640) (lf 7584210993) (lf 7584210993))) (node (node (lf 774698310208405636) (lf 918841538044854318) (lf 8707908145663846449220) (lf 774698310208405636)) (node (lf 12282405043) (lf 116553870327838) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1044920335634071572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 738668407435853838) (lf 2056427) (lf 2056427))) (node (node (lf 5704687637) (lf 810727101253795856) (lf 5704687637) (lf 5704687637)) (node (lf 4362543129) (lf 8855220876281263800364) (lf 4362543129) (lf 4362543129)) (node (lf 1153045214564942040) (lf 138001057775664) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277089) (lf 7231952420594004721684) (lf 3277089) (lf 3277089))) (node (node (lf 119309428007061) (lf 1080947480969068568) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197728441) (lf 1008906378532274230) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 140754334302278) (lf 16577847527) (lf 16577847527)) (node (lf 3277145) (lf 1153051257046138902) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9597689991) (lf 107214463729694) (lf 1107986671322202160) (lf 9597689991)) (node (lf 130303739125925) (lf 864785690750451742) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096335) (lf 1130512367516958732) (lf 7584096335) (lf 7584096335)) (node (lf 16577880275) (lf 9076870015751124008968) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387271) (lf 1008906383028650038) (lf 9003083073541012045894) (lf 96216999387271)) (node (lf 101716973740197) (lf 11543363628) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866671256) (lf 882790749182656534) (lf 123159866671256) (lf 123159866671256)) (node (lf 210014103650366) (lf 140747018207246) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 30238650343447) (lf 116557896908816) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 1008900880974135340) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 138005219033136) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 9076897043945958047764) (lf 3178801) (lf 3178801))) (node (node (lf 532511) (lf 7527046284777389129752) (lf 532511) (lf 532511)) (node (lf 11953940561512599404548) (lf 1008911876090413120) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 1099005862830047336) (lf 15906726059) (lf 15906726059)) (node (lf 3309933) (lf 891802890870849572) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 9002893903664964468772) (lf 1335429)) (node (lf 10773348923200854310916) (lf 9297969744653746339864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564253833) (lf 698134917183275016) (lf 14564253833) (lf 14564253833)) (node (lf 139104127590573) (lf 140753998405750) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268778631) (lf 13690830883) (lf 1099009158747635760) (lf 10268778631)) (node (lf 34637770711055) (lf 918833285130780702) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734814781461) (lf 85221681004558) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 9002839847275296391180) (lf 974935) (lf 974935))) (node (node (lf 1140957193) (lf 123156241842254) (lf 9076897090125446414440) (lf 1140957193)) (node (lf 65424767508503) (lf 112163071557696) (lf 65424767508503) (lf 65424767508503)) (node (lf 794717) (lf 1130533259848810532) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 1153049057485979662) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 864770298527350800) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 8265096203806836424750) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 891795194289455126) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 918823943845543952) (lf 8707908128071660404772) (lf 4630585349)) (node (lf 100617059360903) (lf 9298077831044803428376) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 1130512367248523272) (lf 13758980235) (lf 13758980235)) (node (lf 131957436268774) (lf 6124994647185017716744) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3020005387) (lf 918828892922937388) (lf 8707908139066776682552) (lf 3020005387)) (node (lf 26941189365777) (lf 105558351282206) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406084) (lf 1130538755930636302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815033) (lf 9002677718788222386190) (lf 7986815033) (lf 7986815033))) (node (node (lf 10134659219) (lf 6420151563962208682000) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 16912449614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1044926383417786406) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 9002686729286012026900) (lf 3277079) (lf 3277079))) (node (node (lf 5972893705) (lf 9298239956233342550032) (lf 5972893705) (lf 5972893705)) (node (lf 516151) (lf 1008905279020646452) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1130522267014070342) (lf 7986815079) (lf 7986815079)) (node (lf 3244369) (lf 9076689879462610255894) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7231862348606289805445) (lf 918841536568459288) (lf 8781623047872106397734) (lf 7231862348606289805445)) (node (lf 1417261) (lf 12080021534) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 698140415009931276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161841) (lf 1107960283043069960) (lf 7584161841) (lf 7584161841))) (node (node (lf 918828891447050372) (lf 819754099167117364) (lf 9076861041537218084932) (lf 918828891447050372)) (node (lf 16308953267) (lf 138546787237918) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 1071941933398343700) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585662906428) (lf 7969732108252646506510) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 117110136283283) (lf 79170071937040) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719513) (lf 8264952087519248678956) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668568) (lf 138001997414448) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 1153029266679037972) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850667668) (lf 98966247473176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922748) (lf 7822338327135587500096) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1130533263338471512) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 747687701318516772) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134610055) (lf 112163272884254) (lf 1107994367903711280) (lf 10134610055)) (node (lf 130303739076749) (lf 94563771711518) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583932433) (lf 1062934733606715404) (lf 7583932433) (lf 7583932433)) (node (lf 8389566517) (lf 9076437672385918910476) (lf 8389566517) (lf 8389566517))) (node (node (lf 95667176464522) (lf 107215269249088) (lf 8781695132953935151192) (lf 95667176464522)) (node (lf 103916265447589) (lf 100067235512366) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 1062934734277804054) (lf 1827037) (lf 1827037)) (node (lf 141304224555201) (lf 8707691943194918322190) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 47830836371475) (lf 138548129792016) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 738672805482364950) (lf 3375413) (lf 3375413))) (node (node (lf 6510092319) (lf 8855211858086892765208) (lf 6510092319) (lf 6510092319)) (node (lf 13758931077) (lf 1080976068271784012) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930637) (lf 140753058881640) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309935) (lf 1071946878650023972) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 8560181053094384680996) (lf 1335431)) (node (lf 810742502000967812) (lf 819738700836945944) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15637979273) (lf 1130484879457419272) (lf 15637979273) (lf 15637979273)) (node (lf 8855504637150434525356) (lf 639585917098639368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268844169) (lf 1597518) (lf 140753998102576) (lf 10268844169)) (node (lf 91277957943849737030778894) (lf 1008905279020367902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610133) (lf 891797947900542990) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896951) (lf 1153029266142167052) (lf 7986896951) (lf 7986896951))) (node (node (lf 3288473609) (lf 1008922875703066708) (lf 1153052362329145452) (lf 3288473609)) (node (lf 93696104730989123407855654) (lf 123158187999296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 1107975678689460260) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 9003083042754686468110) (lf 3326217) (lf 3326217))) (node (node (lf 1677910025) (lf 918813494055895056) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 7527091336166825705524) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 1044942876092203076) (lf 16443580645) (lf 16443580645)) (node (lf 3342661) (lf 1071939182068629526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 107212048089104) (lf 1153049058962374692) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1080947480969461784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241755205) (lf 1062934733338279944) (lf 6241755205) (lf 6241755205)) (node (lf 131957436235950) (lf 7969669054559328321544) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5167751181) (lf 954857689941966892) (lf 1153049060304551992) (lf 5167751181)) (node (lf 62126769446957) (lf 1080969471201902622) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 747682760227078164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852466233) (lf 675618012652552206) (lf 7852466233) (lf 7852466233))) (node (node (lf 14161207443) (lf 7526956208386795044880) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 15033172054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1071947981182058534) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 738671705970737172) (lf 3440925) (lf 3440925))) (node (node (lf 84122774184073) (lf 810731499300306968) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 8781623039076013375510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 954870333587488792) (lf 9003083055948826001446) (lf 2617319431)) (node (lf 59926672416805) (lf 639006) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 1130494775330652172) (lf 7449731143) (lf 7449731143)) (node (lf 141303419347177) (lf 9002839845076273135624) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 43432789811215) (lf 98966985949236) (lf 8707836089169320017990) (lf 43432789811215)) (node (lf 29140480991253) (lf 1135023662652096542) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 1130538756333289492) (lf 5973401625) (lf 5973401625)) (node (lf 141304224653533) (lf 9002749776382260445198) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117110136283269) (lf 1134986279256309776) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717040857240) (lf 8855256905078282829868) (lf 101717040857240) (lf 101717040857240)) (node (lf 827459) (lf 138004279394352) (lf 827459) (lf 827459)) (node (lf 3227943) (lf 8781695095570539806740) (lf 3227943) (lf 3227943))) (node (node (lf 1269907) (lf 10201186328) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 105558888267840) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 1108004265991782488) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162467) (lf 7969741127546529169444) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 13086933022) (lf 1071975465952673840) (lf 13355901063)) (node (lf 1062944631225090188) (lf 810743593928343582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513271052682756112) (lf 1098963530625744908) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 134706483601589) (lf 6789140486433576091660) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9346855575561) (lf 1080971125838446656) (lf 9076861052532334362712) (lf 9346855575561)) (node (lf 134702591025317) (lf 123156980039726) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 1130538756467507222) (lf 1810587) (lf 1810587)) (node (lf 141304157438144) (lf 1153022669206519822) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84022336846697872777953286) (lf 8855211853688846254096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466539) (lf 7527136368864564609070) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1044936279022436408) (lf 1925283) (lf 1925283)) (node (lf 3408183) (lf 7969732112650693017622) (lf 3408183) (lf 3408183))) (node (node (lf 532497) (lf 7822203197156533583896) (lf 532497) (lf 532497)) (node (lf 117111747289221) (lf 1008918473160179788) (lf 117111747289221) (lf 117111747289221)) (node (lf 110016382146554406048989228) (lf 1099008061853302892) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408249) (lf 7231952429390097743908) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p36224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xccc353520d84120694189920d011d4a261468230a50f19742f2528584121714119830f0d514a0e14380faa5031ea493b8230a4ff012c06c527d87be1704261840aa4f712c40b15279a30a1e8a93bc7db0ec149d6281844ea4e7173c8b2857b0c711ab62e786ad24e315ec320526fa3ba1f82936c28f046149ae30e92698af61a22933c3dd0b2e126c1f852658cd616ac2c25263893a0fc2930c31d24a506061ef840b03021f0c3d3525f8b82132c205433d8fb61c7219dc33b06ee0cf2917c043024e48ba8e5c2072395494e1049252a4bb1d7c92dc7fb0e59496600a80110315495e008818ca4ab0824118920b0119494e2dd806904651f0e3fa8736832702043e1418f832600740c752518416013410f4e8d826e0582745ce8b0c963a32348c5250d1b139c2a846258d2215b434646218c4a15ac310524f8a521bcc2aa476790221fe43b3524d8cee19e45f6524ba49628fc2368a34a49711dc2398a30a4931bf42ab52478b5e089a922c5eb0c71490e05480cea48319ac345523f8cd616ac345523d8a521bf2784c58300593bd67848ef4a47704dc0c652398ad618e277acef31dea1aec77d4f099e121b0435e8f0e9e133c2435f8f14a46f169c22686248fd31e443f452358b4e45da10bc2070072099410b5233826e059a918c0a901e148be05480d2a45b1b2c37f46ab8cd61a3a353c6a70aea1aaa121c20d0bae090a915c1f903da273a913c3c1232d156610092268aaf156427b85569047208c3c7c36b0f2a1e3a914c321103a1e064018780a44f07e40f689cca44b07fc0fc81ed1385488e05480d0a44307840684671891a19c290fc0a901e54876087811b024a39ca8dfc2f102c1422e8df908a849b083c126802ca3f301848fc521b862a08ca90cc3c107a1485e143863aa20b1714864c3df081142d686486bd0d7642d2864d0c90d82441290ac5d10c6d484e1ef806d081542be35986b1215d48461b9838504f5483e10685d30b094836119920b8c7a1c52904c5d300e608fa903c06f02594816146898493670a1c07c49939366264c33a8990936719dc33c89b2a407022c3a9c7532403201c38b47738ff61dca8ffc5df046247f631e87e0a3e720143b751e7a3ce47cc04551fba3ba1eca8fcc3df081247de04591f58f4247ce4028714902f205c40c87baa3e307c44a551ef803a008c07951ed84960aaa8f5c67519b947a640787bf90061efa337c5850d9a19bc28951e787be08243ad87a104661a7420551e583de252a8f1c5c70bc9200640786c50e1b1c3440051e187ba0fba202c3df0809477e3a891dd900a1e828edc4ff0a2211428ecc207042d3cb60d5819f036a3cb28ebc93103de24f28eac1e71295474e155863aa39b47346108199183947360d5819f197544e689c865b0b4a1b7437d916d09ce1a2289cc65b0b4a1b7430e861b0dfa1bec1d28527239a154413885050a0e03e48b6913922b21a2c179838aa3a30f742c683eea39f1c9c3aa51cd8dfa0e9407c916d22724564125868b05fe09ea8e5c2e10b1e00f410c51c98d0a1b8a06cc13702c5035606a801301b1471e29583f308a1471634b86e8a3870e7c2fe86d88e13460c3a446e58a5e1b920b5c6cb0dc61b9433585a50b0905960b2801502d50f6e10580470b5a0bfc11243d987b60db41ec4707801e1c2438351c180fe464a845d07b20ce1ae484551bfa37e419435b9082a37f1b0435a906ea37b08341958240a377163c10b51b986661d628dbc59f0bc946d62ea91b38cd60cbc35451b185ae0e2a8d7c023031946b61f0820b00aa00b28d5c24b04f51cce40387328fe320143f851a9996232bc289479d8fb61e728d3c8070ea51d6633586a886bb0b741ae470b8e161d62059c1e101651f3e3fa87cea34b17442ec82aca34745ec64b51a18bd618da8cfc20d0485467609b818aa33705540ad802ca33315ec345519784960ac28cac52b0971464e2ea840d87c610328c8c3e30bb210328c7c79b0e4f1fec393518d874e0f5a3f6c7fb0fd9462e33586888ef7149c22847138e261dea8c4c5290756461e36586e4a30b201c3cc47c38bb20902005c00b0002164c2ff83ef0fda1fec3cd47b190321f0a387c70f0f611f263ee87c8a3071c343e351818f3a1f6c3ab517f874a454a3e6c799100e1f3239fc77910061cfa8bec799100e1f8a8bdc1e101e545e633b839b0dad45de2f5861ca2eb0d041e851738ef2200c407517184960ab28b7c5690d4945b62ba857b0c6d45ae2b4856b0c6d45a629f913aa2cf1c4440951658b9e1a928a2c39d2289458e3769161a26220228afc81b22bb202c8a7515b8a7e18a43745159874a0f428a7c399229d455e1ac912ca2ab083c108838aa2a7092c14051518d960eb430c86e6a29f148c33b86d68e7b203439e514d87ca0f9c289514b89b2122425551498912133a8a3c3ff0059451629185f90db1450e167914184960ea41c547df8a461b5a3c9c15d03b918fe3a8863d900a1d6a07cc63d0ae618fa07bc0f7003603e21e5c82307961c4c3c9476d8e261db2382c62b0d321baa2b3c7050fbe159a89fc6ef053a207c3b5c7f90ed544f62a186eea27718a4377513987821bf289bc1370059202e406880aa26b01bc079474590321d12899c8210e971f743a551319032205a897c36f066d44b61d183d08e830ea413e47118e221d02895c435089d) (ReplayFast.packedGroup 6 0x79c7c0537383ce3dd29b8c1e71ef14dbe22191e0a6db47842ad90c8a6d745f49ad5369a3fa4d6a9aec64326b94d9e9ad858d007e1f8c8c29328a6bf407c76a8fdd1fde47242dd8065051a4d7c92e81f725a14a9e18792a6a6bf4d7c76c8ed51d9a195c9b2d35722094d7e9af84830f6618f48ee9365203e44147f05365a63a3f7499f93638b72432298ec06526394d862dd8230a6bf472432b8fe1238a4d4a9aec7b709054d6e2c685dea6b316e432b90c926af47ec241525d80ca0a34118925d01d54d5632b864f20714d4e8829277a4ee4a3a9a8c461051a02942e2925ea69f110c8e8534d8b8a0a3492ad25522094d2635c9348a697195c32a9036a6931b0481e5307a67e3cfc75a8f3d25ff4d142e2828d24a94ba68b68496a5bf0a3496852bb8df20f62942c81b10164512940c5c723414996230845f1db9497e074925d046149563d587630461479e2e9823ea3933fbc32b901ea38b0c3c0c74a2b945607bc4e651bf821e049476751bb80da4a1289cc5c323cd42be02f9254881316ec20448198b124c1a406c5bd2501201e03692de900b17ac89c480380b64c723fdc64925fd1fe602f92888feb0f8493247dd80da4aea3edc3df24bd1f6603692e88faf04e48df47d58d5e42ba3e9c20723751e5636591c88f2314ec8e24215840e085210cc20704310fae1ee83ea87db0f741f64235841208d2116c2090459102e1ef840a84630824118422f841208ba203c3df080d029e3ca80a68e871e543a1478b8fba1e2a381c7dd0e051cc63c887308e3f1e4438f47a98fb61ea23d7c7f90f5d1de640187788f1320343c44721901a1c823d6c80d0f591e3640c878c8efb20643be474f8fea1d3a3dbc7fb0f6d1d363fd874c8e4b201c392400f900a003a27ac7d909e91f463ea84f48f1b1f4427a478b8fae13d23c4c7d309e90dae3c6836a8f0f1e241b547238f160daa390c78706d5029e39180a68e071c84053400f8e06003a935c6dd0b4a49aa9a3c57b0c394d162e2806d2687118486452eb80ce4baa947c06d251d491e1059246a413083490446718d9a19c210bc595042d441603691048dcb1b2c3725341878245620a1c1df028509561078254847f083411f423d841a08f221cc3e50871089e1058226844b082c112422184160882111c20b044508ee106823a88030f8420045f18d9e17c2371c6cb0dc51b8636586e085b7084416d449387ce124a10fc20b043d1b9e36586e68fbf0e843ef528d80fa4a328a8c52f22a14cfe033806d1d994cf60168577047d4cee15480f8850b1574318427f84fe0dc414247378e6e1fd4397533980ea10328eac10d23a94cde01f9262a66b008c06753338bd6186a8a1c3c322850906039820d2412174c15182a7048147fe16e81668f8f01cc94f47a183ce26e23b1c7910ec51e6621b845484830904250c3230715125e2e786a288130824147864d23fd0fc68fe85de87df00fc1ef87e30fc2201c40287990f420fbc1f8840b0812128424b8539086213d43e384cea4df49bc2ef52ab865a0d8294fc20d25551ef640687bca47f16ac94f86dd092a48fc16e8150a4c70f742c69262a63f0f7c98f53318bae0cb43ac532f80fe4642996c08123214c2e2d2930aa6571294994c3dd07e108ce1048232a59b08242dd92cca5030824975829925014c9e07f808aa64b169494f532380a600b20c9c20d03254c8601981b301194c7e262840aa4db082493647c78f8e200c3ea41938656064a98ec5bb25114c6e03d840ca4a716342da864d0bbd1d6e402875b24a54c6633592af8b564aba98bc30f0d4d4aae2eb92aaa62b19ac989c5d70d454c461f984eea61f047c045530d8bd64c2e36e861a8fd31c7c3f485dea6131fa438f53078ca6177a982c135033a060a981d20b010d1c7638e82c50fb61dd2980c52b09751fae40387ea8e53201439447f38ff61fca97fc2610b26111c2ff51f3a3e60b1297ec0fb25f70a1c16252f9804603ea968c20925a14bde130844701810036006817e8f0b20643c2836aa5eb0824084828d011e482c116418183460602979c49d007e0542978c3a906194a261049288a5bf131496f52ef8b3a4bb62f586590c3d4bae2de846521914b7e1ef85c525be4ba6189928ea5cf0c3c3ac52e58876488a971c20d0325130602280a0897b12f427c84c0a58f01b496352e18b3e19748f1472d830604cc0b0418180ce0f7c26281e7081606043d2800d0ff61cb407252dfa4ee102a96ed0c925b703a496cd25b0f494b5e2cf92d58b921792969c37f05554b4611882c723e747cc3ad52cf86e20aaa39ac8050e694b361898232a5970c04259868ea5930c041b142f185f20bc41c552c7a4fa49dc048c209012117fe2f485fea58b0c040b252c38b421092960c04b226d4afe2bb857900594af614380f4a5770f7c18e925f251e49de93b87a8a573018493e52b78cb2491295ac1b7011d4ace1068240a563480404447f78f5218c43ed87f6a55f12d4180868ea55b008c06b521b8412017c048c5c32435023e047800101214aae1968240a5530f7401b83f0a54f07048ce52a58cb2171c31d52a38cb24682950c6590c7549a6934861aa53f19ac36e8688a53b094c1c55201a4021e6294dc03724cd4a662e5840ca52f08242e1831d04654a5633586a2a5270b1c948c6430bc94a3e10485c504654a362e691bca517)) (q (ReplayFast.packedGroup 6 0x163427784952652000c01f80e71e7a4f749b94fd9821e1cc403384610eba17149a287a50f56496c3b18fe70842107c7f4828d01d63f648c781e71efd463e03393450f561d8c2e2828d08c21e9492d8fd901d61edc807d00f20431524241500f8caa193c80781e7269a3e0a807c1e71f093fa69a287ab0ec61e943db810f08c23fc47f6854927e2120c22086431fea3fa49fe8f769fd317140338fd9050e0a647fb85c724893f9e39893cb0e62043c201875d1fe63f9c7f8841d1fda4f1c9c780710b1a4d143d587630f4a1edc3d191850b8a019c2308fd905323fdc807847f08823fd47fe85eb0cb63fa491d8f3ea01f163432186511fea3ff49a985eb1fd20c3c8ce93069fd300fc8f09329087612949858ff89fcf3fcc39893450f4a1edc0878461080613542a4842327e2120c21d86430ca2192c7fa8ff71ffa169c2f5861b0dba1aec7fc4fdda6fe4d3a7bac593014a00ec13080c1231e4782398c10f0e623f5c7ee93ff0a92105c20c807527623f8432b84830f661ca49f986b50d764efc7f48fe700c6079c9d180eb05223f92398c75d0e62108420c937b203a3fbc7ba8f7d27c2068c0f39023139a4d342ab90210cba19544e74f758eba1cc421084191fde407420f810f00e23dd40d791c49eeb403c80e937b1eea408c9a69021088219542c984850f6a46141f5849d238b48ec7a04f75a476403c80e937b1e82127451e8a391e531494348850109711d6e8b591e28e631d6c9e483e91e521cc480f8fef239249749ad91fd26391cc620b807527b23fc481585bb0e624eea794c065021e3ca420b90011fde472492e83c925bd3ca6032810f1fe240ac801828d0cae16ec1e492d08eb71d7426a8f291eea4e54211807527564f4c2dd86b50d764a9c9de87310eb53dd6794810f0eba3dd480f935f0d6a1aec81193a527813dd6038875d08264eac0b684d527763dd27ecd1c504693dd691d8f43035e277a794c75d26fa4eac9db8f2926e24f3c7bc4f298d824e5c7c0475d813e043c3ae8f29084210647ef8fdd08c226a426284c31eea3fa40e28fd90d7e4e2c7f34f29821e027c9bc875d1fba4ffc20993f71fb51d76087809f00ca1d740e881c503964bfc20c91d508c24d143d2925b280e4d143d287b70f4646142308f28a3ab3df48ea8feea69b171c95152ff813e4fe43ae81c503a24bfc7f8902b28063dfc2dd873183ce1cc297fc75d038a0744087809f272a108c9d5896c8ebb1d74210841925fd1d76032875d080611849cf934d271e4f0c9e2475d80ca043c04f940927924f149d783e9082e07347f7925d2002407c3ae9288a75f4ebc7bf540992da4eac9be54079fe23dfc14693f583ce03aa9dcc6b70d7a4e4e9dc8ee09e534fd42418643135213149c88f290b924e4c2f25405892a15142774f879f0e3e22a01d01d00ea4f629d5c07527554fce7f093f31fbd4df69be901ea80311048e853afa056400c18993aea7ff3f7420b8fdea7934ffc20b93c8a7ff40742099010a78b071c0e2902b1fbe400c35e85bb00ca1adc8189033274640bc40682990c96407411884130c7a4f1480853f789aa0fa4211807527ee4eae23193ab081a1ad42ea93fea7ef027c9fb53ff8ba241129fec4c527f7068c51d53f988c24fde087896ca7eb13744d453f38d823f629cac4d50826407c7be86b50d76043c0f39027204a4e8c8119395013e255a9f8d10523f611f29f7c49d07d94fb624a8162a7d716742f253e9898a26a29f3c58723c54f96568816f17914f8e3db8484a7c313547be81e727293e1e7c293a31f0d4f7e2d38400a7bb01c491d53db80d24b329ecc463081a174481753d7860212da9eac3c107a94f4e7c09375279d4f462e8840ca79f068c4dc52ff80ca4f3c80e92ff1fe14f3e9e193cb20021afc35c902527164f029e1cfef1fd64b1c35f93c327814f3629284b8a797019497f53c9883a403a9e3cfef08c21f749a9931727811d6e2dd8fed1ff63fe49ad85d50eb21f84187875aa78b1f849ad53c380ca3fbc7fc880d27463fda9e0c065204e4bfc7fd53bf9eea3f7c35a86bb1fd246d47f353bb8b764a9c7f8901126d34c7432b9368a54f16ec03286b50d764eec2c693bd0bbe1f8c3f091850c7a4cdc98e82331e7e4a9c7bb53bd8c96195c7fb8ffb27463fe29ddcf7b203246d480b53b9a7463b7a3aec75d0ec218f48c287a90fc24d148078f410b1a4d6c01f86b70ca24ca481386bd2052408424a932520494ede8e09348a76b0c3c8ce53b38a4e113a9d8c463081a17447f253af8d6e40cc2dd82330d7a18f481887e10cd64d6c24b864b205d4eb62f587f4a757118c20685d120714ea68fd847ea74f055c0a1534f80764d3a9d2d025274719ac24b53a18b2e4ca29cfc067269a4e347f5539da2fa0faa9c7cf7d08c24e3a9cdcff1098e3fea9ccc36d067d4e5e0d089de89031954240525f8a06155292ec5bb0b8a407a3dcc28d24bd1cc6088925c890303ac24087310f714e5680e81a3138d4e4e2d0859f1ef63e1c01f9266a7233dfc2618f88a71f3dd40328f7d269a3dda9c6c31326a52de65c8817b16f14e2e2e49294a713156c8f05387807616e49a7927908154e1629384512707140c2a85381898a131c813537f8f6e1e6a9bec6c120014dee2a4901ca047118c2309022a6934d2480686b520094de6230896ca6ef342c6868512a6eb) (q (ReplayFast.packedGroup 6 0x277a397c42127723b62395c005045e3b3476a83d30e563b5c2108ed925163b8435b8fe51da11cae9458ee10e563b6494686b91da11cae9458ee1098615242e080730d36174c959832b1da206e44f1469b9dba4994325935708090f4e04f80051d9a3b541e98ed7084207442768ed91da24ee493289ab03e2255a1e9c00507a63aec04f8ecd1daa179e262897089030d5c1e843d3800a08bc0e381c525163b5c76886b91dc109c613885ef1fbd0bee1df83d284a700ec221847f0f6a1ecc8c291dd26d9061603392eb05224b6a0c0c6570c963fda0bfc5d7047d03ae1298584800b08bc00287c70e62019c2308073021e05fc21085cd251a08fc1438fe101d61e9486484070d364e44262903281d701cc2e6823f050e4a34087925b0f6e060480780ea82ff043c11780050f8e1cc4033846100e605fc20e81d1030a174c90492b3050e0cac7f082fb2192101c2dc869b20790bee087806708c21e8c3d2918524b63cf40748f811ef6000c9ac858d280a4ca20c2c10f08c206147fd904525d60a443d2925b1fc63cf47c44185821e019c23085c121921e9492d8fe302663ddc7c2829101d63e049ac81f50d2e28ea0bfc10f000a1cc40338461045e05fc8158ff10b7243243d2925b03020a1c1489209205d060679e8f7f038a3f8a0bfc10f045e00143e3873100ce11842a48ed31a26344481e817f0d62130c120903b135240fc17d83cf013e0d8a0bfcf7d1fe504ce0f384cb15a100163988461045e01cc08780050842173420f823f25660a1c1e1830f03021a4c94581330c4e4d340bf90111fe23dfc8168f3d0882195439487b308fd05fe087806708c215240bf8feb1ffe401c9b88441090105fe03386bf03723e1c0f384c51e7a1cdc0c24133850e1184158837107a204cc8018ff11efe0f240f38ab68267043c230854902fe04cc2ce87a526ba17920c0c22f0e620014210841f0b9a043c033846103024d342f3901120663fc481685c1088219549d490c88bcf4d342a485e7201a3fac7ff900724fa110432a93e30f49179e35f86b9208e412c2cf9286830308bc3988005084201cc2e692b3047e0f0c087806708c20ac41b883d10302400c8198ff107921a5c5ef41818a9206048068feb201249f4327935683031ae40dc8ffb0792265c04f8a2482ff043c230854902661e9492d87b71e7a120c7c286471f0504ce03392eb080e13147c24005821e1cc40338461045e01cc0c0841d0bce40148098ff30e9e40f42eb928b047e4acc7c09375050e0c3c0d080eb0e561cbc92d91850f861e940bf90c90266001409a855b1e864ca402281cd27d91d3e20e9013021e1cc403384610b821acc864903b207e1e943db874f100a4d2c81b844108fd1d3e398846100ce170486487a524b6043c81c8f7d052203ac34b937503ea1d3a2f3c22f00e61cc40c0841d1ef23f9c2f34f7988c2019c2dc90c90f4a496c08785d7251608fc1438f3d1fce3dda3a7c1c71475179e7f586b71ff5060608784610bce4d242a485d7251608fc1438181200a3fcc1e4874e830316e436081811ef13f9e03384610b72195c86487a523ba1fcc3f0935b0bbe3ffc2ae858b0d6e3f6480b9019274640522f3c06708c2100c1068423200640ac7f886b70d7a16e432b9033206243242eb87f527461e942f3902f0fe63f62769d3591da53f860338ffb1eee3cf496c87da9fb747ec8644fd9852218c23a7cf8126ea068479e82050e9e1cba7bec46120724d549ab92ea9e8312d42004edb85222612686c5730c351cc611780730e623f649e48edb07d217747ed8d0b1a1a108c7f081d10f8e409c357902520523d04959832b1efa3f9c1208fe985f60f3c1b14fe783ce408c34b8ad09e831cc47ec93c91db63f6c1178fe10f8e409c357902507d2177421181d10aea15a42e992cb20463d047f28f7d03ce06644e34fe583a23f8e195818e9fc3400435b86bd204e4c548124fdf815609527edc657022208bc03984170bb24f647ed900303261f1c7bf92e3047e40cc19382870d5e3cf481890350e521ecc23f843b088240b440285a50dba0ac4129824b0c453f6e35b86bd20664a548184fd9845e3f6c766901f1fbe3f647f090009fb34a343e38fd89fbf08bc7ed8ecd203e027c7ef8fe18d7e1ae4812938b204d3f7e800928d23a93f6e11785dd1d9a4df435a87c7204d3f667be81e703464e044e54f3d80c64fd276dcedb203e108480e4edb882e10648154731845e01cc3984ed38d821ad47f587c71ff53b36117875d80e64642398d1911fdd08be8df87311d9a08bc76a933f0eba3b5c1178ed51d9e108476c8657083a3b4c2e2935b0fc2477431e8231050e08cc187840b0b1a102476e869d0d5a3b823aec7311d9a3b3c1178ed50eba171499f854926ca499479e8ed9083e3b4c9a68edb0882164c24287b50f6646148ee83eb09b2102a79ec6b50d764e4a3aec6570caa193c76c8edb269a3b72117cecf082e106403a84131dae3b6476985bb0cae4d6c3f187e1230a18f499b8eb5081a17542e88ee11dba49841478ebb045e06fc9da47318e62019c230875d021e3f647eb8f3d1fc2108420f8fdf1fb615247f384830f6a1ecc8c291dd21924bac203855b1fca13649a683eb08823f8a7f3c6550c9e3f8c9a68fe49e7b019c23085b90cae43243d187a5230a496c3db84830a8a15247ef841d1fb6) (ReplayFast.packedGroup 6 0x8c27f1c0d91cd63dfc7f190ea9fcf036473581b31fcb105487f4fe3882a110c39890fe9fc30364735928d082a430c0dd90fe9f0f4cac8904f858bb208fa7bfc5bd00c200c422f81171efe43227c0c0d9033e39aa7bfd1f5011109ce17b82729d6b195c2ef40d99d6a036275dd26f21911f0e8f0917d0bbd036688680d9083a435c8498ebb0cae4d6c1e987e11d5a105c87587c320ba26a478d872f80de049c054872e8f87424c32b83d31d5a010c9ad87e123ba036403987c3219201ac0338fcd1e36071c09380a09d77036475a910d0b72105c8754eb588420362689c03904ba47623e8c03f05c208623e1c07308be118488e869b1e351e863df87d08bcf16b411240d99c0a380c87f80d92086011c2f380751d764434689905d25c61e842ec823f22861f0a3d0cebb221a0364821804721fe1e841124d138bce104c75d910d1d6a344a76ec5d10cc13b4e1d491529d7710642f34c918196114a4e9c5a304451f0e11187a18b5a1f0a2f3d0eb0f42435c2f3809f012a0364821804721fe424c7028e0308463df42d1905d044a274c86193cb1e36049c75684530372110c4ee49d38f42435c2f380d9208643fc1ed82fd22423da42cb803f1f061e5c8ee93451e36049c75d47a1883e443406c904321fe1aec89086c107b6430a06cc5e7212603643d081271d5a00e412e841321d6107c886858f0cae1f4c2dc89b1a34e1f8c2ef47a19e36036487f85490f42019c20990ea8f43179c07e90930826107c875910d00c711849ac400d80c61ca439a800d01c903662f3809f01b10d46280855081b303647e690ff034603647e685e706a2049c3c1c7a11e350d4686b821321263ab413f845304ba110c4f740d9a1ae179c87f909300e226c406c8ead024e3c6c4e990c3079206e464887831da63da40df83509da701042cd8f8305c23b463cf870b04310d46746919d05ba0c3c1a84c918082166c8c291a71f064ca410c8f69092a0b74768923293a7435c4e9905d03264a3421149d3a12626a49e5910d083243aa06cd093136201042cd90ff04ba47643ab879d1f064ca47b48495037e03624d8c2130bce43fc8498045008602647b48ead04fe09740d789d28bcf43fc84989b1208632442f34ebb83c63ab22f3d0ff0bce26c475d910d20863b4c2cd8edc9da73aec886904300e23e0420f8ed321ae04dc0208f691efe3e0a7c0cebb221a410c16e8f81037e3da401e82190eae1e7476e8f83893a4ca27c0c07101413b4e038841f21ae01047698f7f8f3e1c2c10c80a11da306fc0e28ed09dbb107c86b4ed380824ca424a849d1ed206fc0b34ed1a1860b847b44ebba0863aec8498c91805e012402280431922435a4d8c5e721fe011c4d8910d1d771b0476f90c29363011c2f389b121d601c487f90931c0a380c7be85a31dbe417486183c90e6e1524092911d12e625a42e385570df217924d8d0ff212626c40178049008e011402190d7208632467b48ead093a09747bf49b18bce43fc4d88f1b07c601c48498c9120ba104c20c90d7221a16342dd86570bbe0f4c3f18ead230a02a475d933720863da410591369923064c86184191da126c62f390ff01b610648868edd20ba064c64845e7936243ac2f38419221909ce139821e8bcf26c487580750bce3b7476a49b18bce43fc7e68ed31e35179e2f38ead1f9a43fc03789b120ba01a475a90eb098a171420587ab0ec648c414382309d6b01bc209841921ae3ad488649b180de179c7568043014202a487f9093041a1a6c88e8f8121d60f8c20984190bb24b8c01690d7221a198411f83c305aa193419c81cb1ed2050c092849d091e26c27c0c06f0d3644742f38ead00863f3487f8e051c0601ac26285bd08161e8c8c28f81221a107c7be90d72086166c02092e523c13e0688e90930bba19343308b409eff166c8ec91812651179e05a8f7f0bce43ac20990d708a6110c4b545e7a1fe3f342f38f7f8232424a7bec5cd0b464acc11f82252286088a7bdc5af04493de61d283d106f20a027a1c8230dd53b8e2d782229dc3043c8104edf80e207140504edd8826344a76cc047043d3b5e8d382189dab464482e4ed3821e11849f44ed18d824432766c6bd22413aee020858f0bbe1f8c8c291a723c2476421d8257245d3ad62dd8ecd1d7602a409380a11da23ad49ad4ed18fc61f848c2863d0e5e43ac20b90ff266e3da40e581bf21864f6c7e64ecd80863aee75683d31d6b195c8494d13a1ae3c6c4d4909299231b0486149ab80824ca410c849523fd26a62dd93688f871aec890474f881e435c325935a88b31c5c38a91a70c7a08648ec823104660e5c16f824707661c843bf832088a7114c27d84588e6f1714036828f08be4952398c03f27dd1cbe2e2806d0c7a4af4118472d8c261982395c2a90ba6467a34dc2a923cd0f4e9b5934e845f16e43f187e1230a47748e8846d219100168df8004835301ac98f4005800a08bc7668ed507a61cac75d806b0d363b5c26281a90f8e3b843ed87a70f861cb493293fa8e5b324464780730ba60904959830f260a3ad402282f903461cb20d4c0051d9a3b543958ebb0d363b5c26283d31da206a44f1469b845e00147668ed507a61cac75d8c91191e108476c85b90e5e3b443e38ee109961abc76f8ee31fd20904932869b147607d4568472f800a3b3476a83d30e563aec0d0872f24ca)))) (q (q (ReplayFast.packedGroup 6 0x4d3a11ec1bb0ba608fc143864301b239ac0da80d91cd608f4139456581b239ac02d808100fa43ac7e685b9034a023c153c71523ba4d0a11ec5b9011e1c6419e87730fce0b142ef82570b0e088a006c0d91cd6190c08481bb0ba6016c7028e032186003411e92e325660a9c15190eb003a00448149043204a0e2c17782db0ada0892006d0c301b239ac32181090376174c02d8e051c060c3c195832706463f348028287054608dc1c5800d005e40cc821804d00aa014475690d71ed202941ee858d026a022c38b833d0e0e1f9c2b285dea0670364735902904e71034875400da1860364735810900b609cc82180350b1e022c38b87150e32469c3b98219058e0b741e28363032e079c006427381b239ac084827305ee3ab410f8fe304ae1c72815c7730589409606c8e6b00b640a48218273204a3ab2814c5b92051401619183270376174c06c8e6b00b608fc00d8011010243ac2dc9005208640a601a90278b1e1fa2802ce051c0640148128ead04e640aa812c5b901b239ac018900d88c247e2802c21f04460bdc2b58fe584aa0e2a3a7c037011906ee88e81bb221a0fbc756874f2086424c4d8c58f0b6a19344d88d129fc700c402d93268e9f3f8c87f9005067a1f9c1f78ead223a06ec88685b501b239ac806874f21d53f8e7f29005067a1f9c88e81bb221a16d49ad85df21ae161c2c586c100aa44847f190c2a00b0fbc756911d037644342da80d91cd640940898061011e43ac32583d321ae103c802502581b239ac1f78ead00624026089808a9fc70bfc1124f3d806216d408b864b0fd31fa40454ed5887647821f7c1bb221a3b54821858f223a16d41f78f3d067a1f9c80443ef87de43ac06c8e6b00ba017c7e6932f20b93cf681280d91fc639aa76ad02501b239ac76a8f1b00b63cf47ecc10701153cf676a8f1b223a06ec88685b50e2a0cf43f887e7212619342ef855d08c63f6276acf3d1ed240941f790eb0376443406c8e6b015201ec813902f1daa023438a863d20513b5606c8ed51cd540be06c81ab1cd5409e1f790eb00f63cf406c8e6b01fa424c8138ed580be3b52813d11d01b239ac7b481ab011e1c5431e901d1da93cf6026820b204a0fbc87583e3223a06ec88685b501b239ac8138f1b015201ec01681371f9a0174818808b067a1f9c817864b26b6177c86b858b1e7a4482817c0d91cd601341f790eb07c6082c8138f1b00f602a401681371f9a0174812903101161c5431e81bb221a40a603d80f5081a0a1c2ec9028a04f0134812909301b239ac02d911d037644342da864d052204240458719067a1dcc3f382c526b6177c12b90d70b16491c1829120a04b06ec886911d0c9640948179027206303640908e6aa05f0fbc875911d08c63c6c03d9025243d40ae136838aa04b44740dd910d07de43ac06c8e6b006e435c01a90430c9600cc7b4802f0b6a03f479e91210b1640ac2ef84630fce3c6c19e80a900f6023c8d6819f204940ae0dd910d005e03647358035208600dc86b80331ed23cf4890858b01fa0fbc875911d0b6a192c2ef87e50f6e120c207854921fd3cf62d784b5060a1004065822687df03647358061223a06ec88685b51e7a00bc027804b21ae3da42c68fe50bbe4d9c3f3849d067a0fbc0cd808c9fcb06ec8868fe5223940a69b0905ca04f19844d650098bbe3f9632690929fc7022c7bec11f21253cf606c8e6b00c244740dd910d0b6a192c22f8ebb1e7a048486485870b1a162c01987a521ae44847b487b7096a11fc21d84009e7b0364735911d037644342da845f024247e275dc5b50c96117c75d41bb81b239ac849811f223a3cf4875909303761cdc82e41bb9fc6435c88e8f3d21d616f406c8e6b0376381470180791efa410c01a90089efb01547be4fe3a23a3cf487585bd01b239ac01b90089fc30f249494f3d8376447406c8e6b1c0a380c03d8f3d0002017402f8fcd20ba3f8404787170822461486b8fe520863df402680511d5a3f8c7b44fe5841a01ec1f190111fca3ab47b480a92581408e12e82c49e7b447484980d91cd63cf47b480331fce021c38a863d203a417438b9185037601ec7028e030822435c7f18ead1fca410c0268f7c9fcb036473580330b363e0c7f24f3d81b239ac79e80370822435a79ed093223a06ec03d80d91cd6022c38b87150e32461431e87730f6e407482e90231e7a3ab2812c1371f99408e811805100a6410c80890d6a0473814701841121ae40447be90429e7b4474849901d20ba06ec03d85cb1e7a08fa80ec5bf24d93cf60259093223a06ec3278287058a095c05480d7087612142a48fe48377424c88e80d91cd63c6c14881090376430c811863d0e52407482e928d1f9a118c79e50238376430c81180d91cd6424c084805b0e2a022a811c0d91cd600bc01a803320863da4810c5a31dc30bf411241bb81b239ac8498109223a3b8401b90d7083643fc0dd90210e2a023a810d1dd25d6407e20890ea9dc3036473590930212447402d90190e2a47749758ee121d540762df87f8a0270b8c8094ee181b239ac02d90930212406488e901d0e321edc20a90ff0c9e3b8280ec4632239406606c808b1cd5405e21d90158b364782800c5bf006203fc80050138b320862808c59b26dd403e2de900d8062045c804c45f23f140160db90fea00716fc02f810b20030a647ffc08b2416) (ReplayFast.packedGroup 6 0x4ca40e7867913ad0696083815103760034069905d0b8a0364735805f0066023438b8715067a18f43f38231050e069417f91210b1609220d2c0d91cd600cc8c28f87044a015402690d7269e3ab2083c15103760034069905d0b8a03fc06c8e6b00be430c08381a51ed200cc04690af0e2a0a1c31e928f061e0964011819484b303ec00642498bbe190c07c41a5a0663b320a8c0d91cd605440da90c282a30364735815105fa06ac7b44151832e3e047e68151205e3da20a8c0ff0416003402881370606089410f856f005a0934054828081ff0364735800d00ee3f340cf800d00ee01ec87580d91cd603fc88681070376034c82e85c51f9a017c12482fd1ed200cc04687150c7a08c409a928f07660364735805f05fa3da4019808d0e2a4774882845d0e2e1ccc17f912105ba054424c81a484930364006807b01fe004411285af084d069606c8e6b0b8a0f7c02f8209001a036c0dd862705ba0bf417f8f69224200cc2c5808d0e2e1c5419e87330e0e18f48ee87e702a208c48828eb50946092422d829d0eda13d2083c1bb001a034c82e85c51f9a0364735805f21860cec0d28313271a201c90689d921fe13b42388b1481ff168c0dd80e7847a478a069c0790d35003607f80d91cd63c6c02d80e721ae00dc823808b0e2a18f47f3800d20ba034c821805120424712069c0d91cd6039c86b80371e36016c823808b0e2e461407f8fe701a6073c87f9267020e07047e681970682469c0a2800d20ba476410c83972126096497a831906361e143bb82e881a703647358f1b00b6039c86b8037208e022c38a863d001a417481e80ff01b239ac78d805b01ce435c01b904701161c5c8d391851fce003482e855b0b764784886843b2032410c8ec82572126344c756804b1356008c09780d281ff430c06c8e6b1e36016c006905d036a03fc7e68313052d03fe06c8e6b1e36016c07390d7006e411c04587150c7a003482e80ff21d6171481e40ff81fe1f647f3813700fe06423ecc0d91cd6430c0da8f1b00b6003482e830f052f4bd484940ffa18603647358f1b00b6039c86b8037208e022c38a863d001a417407f8fcd0fb24b34875910d082a076a07fc0d91cd63c6c02d80e721ae00dc823808b0e2e46147f38137038643fc9339121020e03fc8a18fe7052e05a207fc10701b239ac78d805b01ce435c01b904701161c5c8d38fe705ba03fa14bc0d91cd6039c86b80371e36016c823808b0e2e46148f091a71fce014402590431d5a02fc8ec410781b239ac78d805b01ce435c01b904701161c5431e800d20ba156c81e40ff84320c1482140e7801a417406c8e6b1e36016c07f810721fe106c88680e7208600d40fa903b011507d62c780350b76016c38b8715234e18f43e9821910064d8411982cd072e0a4c14b87850eca09a2073c00d20ba3f9c08390ff083644342dd84b101b239ac78d805b200a103c21d90eb268a118408587a50f5647e49f8925b0e3e000c07381f5011d041e06c8e6b1e36041c80f80d9256a39aa80fc00d20ba03647358f1b0e2a18f480f91c5a21a200c849501f8e2a4774006905d203e3c6a8dec2dd223b073c0b240ff801a417406c8e6b01fe44342dd8f1b1fc61c5431e87f9212503fe78d80d91cd603fc018800d20ba104487585c52019412e0198f82a03f4d1480f503da512424a7f3cf691fce443481e9092a08f40ec78d503d801a417406c8e6b00663c6c02d81090f064c727f3cfe7212540ee06c81071cd53f9e06c8e6b0066003482e8f1b00b6042481d8fe721d617143fc87838f061d8281dcf1b001a417406c8e6b021200cc02d80870e2e1c548c2863d2512156c2e290eb082a43fc2088f8321ad40de2cc82e5010e1d4c10c501980a240823c1c33d0115003681b910d001a430c9468fcd01b239ac0cf9037221a0034861928d1f9a40ec3c1400da07640dc88680d91cd63c6c849810900b60034821803520321c5c8c2903d1f9a06948de904b21ae0b74170859b1ed2450c0b2503d81b239ac0da9037221a03647359093001a410c01a8f1b00b6042480c8717234e404c89091852076412c16e82e11ed204dc81e8ead04fe09740958934a07b447402590d71357166c4d5400da06e4434006903d037540ee81b910d001a40ec82390d6a37b0364735810900b600d480c87150836477487f841121d613142308406a08f16848f181baa077065c81b910d001a03647358f1b2126042402d81bb006e40ec8908597208e430c81e9043010e1c5c8c291a704320b947b481cf24ce43fa823c0d91cd600dc0dd90190e2e469c8099046a07740dc886800d207606ea8c7d2ad02d1450e06c8e6b006e125499451258cda0b6a88ec04b096a05a2825c0d91cd600d4084805b010e1c5c8d3871523ba08642ad859b21ae0364735805b08224d0c8755047a08640f62d191e2a077167c8f15039837619e48f1859f224140de78d800d01b239ac8498109025e40d632b89749f0f161c2d785ad1f0e435a746c07d23790c0e02883031d1940ce02885ad060a0892812c58f1a2540162d78055080115961df9156801b3c6c84981bb001a443411ec65d2249003632180d91cd604240dd85d300b600342b2823f050e08f482180350b1e022c38b8719234e1dcc10c834b058d08f606c8e6b047a013402a80511d5a435c7b481b1011e381638b8273a30a)) (q (ReplayFast.packedGroup 6 0xdcc1c2828103be078463b93e3005a082c68a825d110d4f8e1b9838505024f8c69d8c7703c20f841f18da31b7a00ec2e2806d27ea345412e859b23b24fcc3a853f58ade088a9f9c63d25124fbe118928319554f8e28881df09fe0784106802d07c215bc22b93e318ee4fbc1118d14a7df0f846d1825d088622e29f1c4ff0a220f8422b93e309fe14441f0845704be22e49f6c445088231a29f1c56f27c6098422288b8a7c7088c62c53e184be31629edc0fd22f54f660f081df235a31a4017804700a2305c62993670bbe12943f38c7f067a16b41e381b127a631921e3c1e1011e0f1c07e80f318a11e5629683ab0f294f4e17f8220a79f169c2d284b6a793083c10682aa8a6b14d428b8788844f0c1411353c784a20ac29e2c3e107ca113a305c60b0c021612341c67d0d0616129e1c5750ad21a3a94cc42d25321092431c1f112a5211e42381f710c545ce2f684388f0f122426d84aa85db0ef43c342b3a2e60bb2113c5ad044d0abe1598379055d4f06307844ea64f14f499353bf89121e3292ec6ed20620d2c92e53bd8d2e4d923e2c7c51016424a3c5c697091210c428c878b0dd94b6616692d8a72f14a49cb53bb8c4e08a49dcc3c105594ede28a9178a76b19ec1745175878245d29d8c3a7230d4ebe1d386f707ad4dee2a183bd0d424dea9d5c07904754d7e9af880ea27b0ef489e53a989d2155a9d2c6fb07b14e862d48222a73f0f048ab536d873a3da433d8743102a4db29cbc6f7230d4e5628f86d8a7270c0434548238d320b3441186eca72308dc1af519d865601f48ce538f8cee4e3634b938190021f7a9bec6c520621bb29bdc17b26f31bc43c3d13303d11e063c0878685bf0b7c0f242e7859a0d1417353758b9e18e29b9c6f507b14dc61ac83d8a6db17f428f86daa6d744c48b451c38a3e470a9b4c4d90cea1b129b2c48909b2133a9afc7bf09554d762749248a6b318343028584a6a70264098534b87624ad629d92b4a69319cc3ef4481877e12029a1ce6b099d3e1e29a8f86a657122426c86970956205c3765327877a4ad28b1c53d077a1a5c8b19092a3ab0eb48ea530b8a4e1542982c0c7260944ee2a083bd22754c1e31586eea60b030c01652ff8196186492352f98a061152972c3e908a11f063a281e88e271c4c3e052df8a863e1a96dc0cb026149be1cd926ea5b30ed429e817b0d3a07a419087810e91475629491d4a59b123c0a152cb846e03bc15552c18e861f028eac6f323a94af63798556a56b1a5c37652ad901245e2953c54101c607a2949c27b250f16a4112526f85d21de4936c80f0dad49961d085230be61b62931c3a5203d497633c86c4a4b719cc1855255a2ae05741bb830aa48f4e0c22a522f8a3e17dc905c3a10db1482603c802c900f15b440351ff80de03ea8eac611230d472633a869920723e1a8e2c61301960a028a1c51b22f1099e2fc91450ece099a810c6a1059a408289bc3a7203d44b631786eea243206c4059178a21b2cd43178b00a1ff0dfc13e50eb816a079286bc6990cea14fc1db86ed218745843ef50af8a3619d436b50938cea1f7a82ec3e9028a12e2823c6992251410e523903d83d62b7281dd1610dad40e636290318e1a2072817c4890de21e2e3c58820a043208c378501f87820f5a7f3c3c105613f3635086ec9f1f14fc7c3c3b71f031a6437642eb84b60baa7bec501096d3da61cb8519017e3c6e0a781e49d9b1c344074ead83d629ea735c7c910411b26407870d0d9138f64f38e3783d6299a689c4390a2526ae13d824f0c35201e2bd861a8fb30efc1a9912c8fa3014410f476d877a07a4376816d0d260ce23b4c5a304411c8e5b480bf17ed1c0e1df835707a91a6e34d870300da01ac71b47038d3639340348e3c8d37017402f80611f1d151e02f85c5011a47d420544f58b36344a251c1bf247512664a0893701c624c221fc5a30867011c11143c780b60424043436b83621f443a9808e867701dc89b431b8b8a08c2181cd13022a480a16dc13905b50a5e03c872a840b02a409840a78866029c38184f506d6151c1e38204847b01dc97c81948377163c01a87170e2a469c31e87d304324d841cb824701b103fe01a811524064092073c113011d03662dd805f26c20364119400d801a424a06cc2cd07660a743b58722801b036473581bb001a034c82e805f01fe410c01a903101160cf43f38717234e46140738107221a104486b859b2652086411e9038820f16ec2c78eb481cf03647358f7d020e43ac07381bb001a034c82e85c501b239ac07f9043006a017c06d862723f2022c38b8715230a469c31e91dd23b20864947823108160e5c16683b3048e14e41b587210ed20a7415c9029221a106c86b845b23c24ca421f84890f15041e87580e703760034069905d0b8a036473580ff208600d402f90ff020e03f404587170e2a469c31e91dd23b20864947823103520e5c16683b3048e1e1c3c083450641041e87581bb001a034c82e85c501b239ac07f9043006a017c818808b0e2a18f4118828701ed039e07f90430b1e44340dd858701cd03fe07f81bb020e4f44875425985fa0592124c0332642480493141a5826225aa083c1bb020e44342d180e682a312949d0410781b239ac0dd800d01a6417402f8151020e06947b4805120660bf489082250b1616bc86b8037011a1c5c35d918521fe) (q (ReplayFast.packedGroup 6 0xe497b8797083e40446a852f7841a34942e281df0c7a47740d48ceb032a2266187928e817731841058d03007208346928373070a09ec042805f110e02fc05d8899105604ac8ed84112832355295fc1df03c24afa22bc00908ae085e2ce82170bc9115ea1192f708ae50962e58424a8474bdc61484571aa23184004838506f6476c08b8443082a3554030941f0b8e1734a0e8d651a4a0ab464b845f05322e22a0fc59d283e50869a68d64a83f117c9488252a83b0e141bd81e10b8e173415680faa82f15cc31152f7a5ee3182a09c4b9093a2c9aa03cceb233a34929f7c1b701cd4f8e20a900f1aa94f4e228861e88af0024630838506e6015413d841b08ad4bb667581df06f60e040c6819503920cda22bc053198601246148d5903660124614859d07ee10446aa8f7f25da359210bc65f1ae100269f180091ac2318422b8d5100aa340c1328049185200bc10b87550eae1c9c19e8445022e0304003808a88af00246308d6127c6115c1328d0300a2002a22bc4ff0a220fa422b800918c235841b983850502501a97bc0450017078c6614009a7c6002c63b800907fa30fa7f0c11d088625e21fec04503c6334a110c1e1013603ca004c00b06e60e1414093e307fa368c63b802f281a345402880091bce08849798fe11bf54bce9fe82a9282634ea7f0c64d1c0b16d41e9422180160dcc1c2828127c60ff46d1802f18ee503468a80510012379c6558e051fc500266d1940d1a2a168c669811525ee1c5c38a8719230a1ccc31e877302a237fc00482211b7a4bcc69d85cd047e4f4c1438fe11b054bce0f085c50ff24fba110c41519a6368c6ea84430e6100262d1800900c2017c02e8dbd1a7633dc2e58e8d082a08846c18dd505ba06c497952f7822a4bdc0458dd500c210546de540d89ea1d5c9f6c79d20210ff663b805527c20ff2043c05d0336021a97bc1b301cd0ff60248c3f022a015468a805319a600bc1fe83fb25ee1c5c38a91a723ba476410a90250b320b746f38dff0822106c6de8dd525721a3c3358e02a5ef023c04581b300c237542078dbc96cb029408180c080170dcc1c2828127c6002c5b282610a2213fc97b8455088a0474a0452f796ca012402292f703c6331a97bc4ff0a22012422b92f696cb00bc28884ff182e0124023804508ae31a49f08c59281a31cc9f6842118a631a427f850d18e212e424e8b64a81b1f4c3ab879d2801002e0059417281a4f44636540da82e002c9f1941f18a200bc084806101161c5c8c291a7281a31642ca941ca81b00bc0ef81e1235a5032a0fc02f283550769f091d918b1506e03081e101f60aa462e94198b8a4feaa0bc4450a2213fc22a811504c202141b9838505025022a09c05f0b764feaa08c757067a039aa04c13112f14f6e900808a9eeb078415480fa9697111c7ba47ef83c6333a3f5c7ef0f3a4782005c38506f62d2c158828727c60dcc14081e10016504401793db0c921fac60b8049008e31a49f08c590b260b148ec9405a34e1dc23f5c64904c20b143b887eb234e1fec10b940500aa012461154059862011c68453db8a2213fc63d8c4304c25022005c38506f62d2c156828727c600bc00593e1280a16548ec87550ee64f6c32a82c4a7b70e141bd93db0561002e1c2837b16960ab415893e306e60a0428881df09fe07848d684570016504607e80f2801701440f081df235a0a1c017800b2822504aa0ac32b24b1504632481e103be46b404587170e3246143b99410a82731ec6d392f784c2501a005c1e103be46b4003800b011e1c5c38c91850e4a1dcca098c7b25ee369aa09c64928230b14130940d98d2164c9f691e0801701740f081df235a065ca06818d0c9217a462b8cef04c2111c005540d80ba018466b8dc119f206c40c98d86a80b4f8462c8d19022a192416287710eea1fac19e87fb1a12014c65e80e72807077c0cb81b10336341c672832b03152d2e5a5940306e60e1414093e3280a4f84a06540fa612022aa06c1e115d60a4407d8c8ea807500c1b9838505024f8c5a5940527c2192410b87550fda1dcca0587fb03c2503407d8c9aa81b4f8c02981e101f6078c645540386e60e1414093e3169650149f08373070a0a040f0940315d5502e1488103058950169f09404a8130124a04540598f6144427f940519ae014ca04c4571b4e501e2238aeca80b078c63d53d981f646a25a5d3e300a22d2c63d81e319ad3cf62e6823e969713fc28881e103be46b422b93e3008e0dcc1c282810bd219245a58c69182e164ca028c5d047e16cc2e693d918e52d2e1308f3d088e2d2c3178b629e7b098461894071a5608fc2ec85cd1b2e367c03085891e79501e1478aeaa80b078414785bf00be08c43af87f30c6203ec2318c50a67b083499e5403852203ec62853e1a8064f8463b540384ba098468a53ffa7fe0a441468d3ea7ff144428384ff0a1a324c14791a8a7fb078407d53e386e60e14140851109fe4f8c6b08c6127fa11546818265088a22da9fec373070a0a049fa53f99a560a3464d53f583be07849fc53e3a7c60dcc1c2828103be07849fa825f04c24fe462c53fb83c203ec8bd828701fa3ffa9fad3e306e60e14140851109fe4fd422b93ed116d4fe6111820b0ade00b245bc1df03c222dc45c802ca7ef077c0f08887111200b29fac373070a0a040ef81e107c24fce443802ca7c7) (ReplayFast.packedGroup 6 0x18720c9c00b09aa00241c281df06e6078436086bb0d6a064c8d6827b10aa1ccc63f8d8b1a3603fc4d8805f00b6381c6a18cb3065a1caa42acc831a3e03fc4d8805f00b6382c6a38f7519691cce0f081df235a0f843999325190e348407f89b100be2152399c1e103be46b425a87331b26321c6908d4d28224092399c4b50cd607840ef91ad0b4e0dcc1c086dd0d160c1c42e86430cb630b43998cfb1a9b077c0cb81a7036632ec197818a99f7048c04747338b6a144428384ff0a1a1c5c19e87330fce177c2c78c59197a00c480781b3247e4ddc09a85d523663392616cc7b1a32335c81281b3282121762d383e103be078430e86210afe451a0c9c4ff0a1a35d46d58db3032636ba02bc4d500120fa436086bb0d6a015c27f850d185a311c6278c4b03271694992866b0dba4e4c25c40578012002c35a86bb0d8200dc42e81930f2e461431e91dd0fc6494c02b935b1ae238546a6806119f6137c0464d4d9a9a371270bce170ba6173c6a34e179c16175c69f4e15881a17442ea8e0a9ae3017c11882bd0115015e35a86bb07d2135427f850d0b6616e42dd8057096e10346a6cdc9262a34ba02bc009081a015a42ec0370d6a1aec2c68717067a46143f3932924a6125426c8d711a9a16cc2dc85bb00ae0f8c42e865b1c2e215470a485d806e1634994849500ae0f8c42e4d4d867a1f9c92980370b1a1c5c8c29329092a35c438a91dd26b633ec3218d4d00ad35c67058e0f264a381a6a6c5d10bd60f8c19e87e724a61c5431e8717230a163442e805f1a97485c1184cfb80c2102a0c9c0370b1a4cdc9949267092a064c9f78c64832733ec08a80e70116065c0c9805f1a864b1465f4193832633ee6298c7f060205940cb81c1011a017462b4193822a039c0458197034e01840c9919d02ca0c0467d41939996064c65d485d806e4a6c8f093290876125442e91a11c0d21762d288551c164c3470b48558b4a19ac9928e0f1a9602ee2f5920e80af37246e693251b89002e05d8d5d00ae002c3608d4c849321240f7885482bf20b40ff88948017318442e815f0396002a0afc0bb00ae057c1248d6d1ae233ac26a81df03c230a402e90091e1200b2804c3e107c610a2784c0bb1aba083469285bb0416340c63080391852044c9fd8129105535c60ef8459865e0652124c6b51ab9057e42e805701763574004815f1a4a4a7c8de415f8d5600bc0cb834118c216ec0af8ceb038a07046148cc300be039c1248d5100aa1ad422c8d0290bb015c05d8d5d03be21740c5832f2379217602b8ceb1ae23c2426a81df09fe14340f08d512012330c25c849d033a217c42e802ca013077c27f850d02c64f5c0b04f0999d602ec6ae80571ae2077c0f083e1005a1ad46b6884b033a330c98c86bb1ad135c66758057017635746308009201234940afc5bb0d561354630838506e613fc28686b51ada3c242ef86430d7635a46b885a50cd61b74992868b02be0bfc25c827b07fe1882784c7e30fce461419e8f091852069c07351bd8d6a35b2804d00923223552809c32d0d4940260178ceb09aa357420185b9098a06a403587a30f56461438f8f091852069c044842907ee02f45194f09809201146a89337198506ee0ef818c80af02ec6ae81bb0d5600bc6ac8c610a2213fc02b8049008e01146a88d03198611449a784430f3e1c2c10c91cb1a9a07440a489dc80af02ec6ae81bb0d563c240178d5918c20024614901320124bdc02b8d4c8d5716342c78d5100aa340a02bc717234e461401794071ada508c3558d5100ae014466181511ad219ac17f868e80af00bc6818057237a0862355c02f00aa014c6818cc304320b7417286ab1ad1508e8d39185005e12549948d5100aa340ca138218a80f0cf43f38717230a00bc2db85df0c861abc6b48d71280e125425793291aa1501e36e838506e649ac31293ed843609ea97bc717234e461401792f71aa21634994849527da1adc6b653ed8d7a35a49928d70a5ef01540298d032396330a809c1df00be01746928ceb032a0ccc1958d6d0d6e3532784c1bb005e005c00c8d5918c200240f085870b4e16a42d28d511a0635a47848c2900ae4bdc24a919b26521e7c38f870b20263534089808b00be0174a0352f79a064fb43ab821920260b7488e8d4c9e1335a46818d5106e613fc1c0850d008a330c25f830d094a0b9458341bb83763562131c6dd1ae1096e0ef81e10b023c220ddc0bb1aba3184004838503be0dcc0f092f7005a082c10685710afe09ec6818d250072163c2dd94230376177c3f187e10fce469c31e833d23b20864131825b083a103c6148d55201e3f8c06c5427896212bc66182e51ad106ee00480bb1aba07840ef92f7005a15c42bf8373070a082c13d820d1a4a16eca118d5d0c96082c681820d1a4a318401c841d1852045c02f882b011604ac06d81baa847318428884ff1aa211441e986430c3d4bde630851109fe0f846a884512023110c44d445783e2121205dcc61001214440ef84ff03c2115c05d802d07c235442288443202235642108c29022e04c441c501187c235442be859d09fe143426a8d710cbe186c36e8d69096e126c48240bb817635641b98385041609ec2bf820d00121674630851106f613fc20d8d5108a2110c30f86591aca0ab4466862f120102ee05d8c29202210646aa5011817630a4630820b1a06))))) (q (q (q (ReplayFast.packedGroup 6 0x158622f8c7a834b018400581df03c2069462c91ad201231a404587170e3246143db91e1239e156c63d91f904371184a0d8c50834b0184004800b070a0dcc109803504f6022c38b87150e3246148ee87b7202a31a48e78c7b25de215462e93450b8a4fec6284193834a086c1b98385042609ec0ef81e1110e2bb4444819323b5086e0058057078e09cc0048511070a0dcc28384ff0a1a086c13d937700c200c4091900f0116346438a92ef23ba476c42a8560843706941e3851103be13fc0f091ad08a24a440f081df235a082c576889b084a00b4028821b19962c140a4814f13ba13ac593523f9b4e48fc64d529180c207840ef91ad034a00c4005812301161c643b9851109fe1144004800b00ae0f1c139859d03c225ac095941d01f60a1c933d291058948fe0698d2aa42f14441c2850706f613fc28681e1055a4f628fbc6591c0e4e2c70551cf8c9e117c23f456180c247da0d2d1cf0e2a477438b800b04ba095c018800900ae0f1c13981a5242e403c2b08d1925de476c42a91f79a024d142e293fb191d21561f081df03c208340c94561a01e0f7c8c28257006214440ef84ff03c246b422892ef1b4e47842b085971c0e21548fb8cd6a42f461412e825703be078468591ad1b2e0f748f085610b2e371442a8ccb23ef02dc8fb41a58016048c1e3851103be13fc0f080611a1646b422881a4a39f002c12e82570246015c1e38273239e018402f805d1a5e342c67893f5251a01446bc8ccb0362023a8e7c00b00624c3a139c1df03c231cc8e7825d04e547de8c28707028e0fb28e7cc73187636e409181df03c2473c139c2731a21473e8e7806100620784807808b060637ac38b855b0e4a2d9465393fb01f60aa469b51cf80c200c40ef81e10886367c8d68d1104ba022c18187190ab61dcc8fc846108d64bf465343c7a3220f1a8cec5e509eb197c62743c789ea305c1e383e30a22077c27f850d03c2467410591ad005a114461880510886307420a94131871467600483c7233a19642f5859d0a220e141b984ff04f610449e9519d89ea30941e3800b070a0dec1568c43051e104460b851109fe1144618844315f113d60058123078e002427a8c5d00be4674804808b0e2a18f480e934d18f5408e684864f20451cc602f9303203913d60058123078e00248ce934d00620f8c0ef81e109ea082c0168051239e017c04587170e2a461431e901d1b4e335c2218731082a37628e7c4f503c2077c1f1820b005a01446958cbf088606cc38b91850e6246f20d9c08f036646f620a8d3289eb00c427a8d2b281a340227ac03100be022c38b8715234e18f480e8d1909ea369a8cec411078f015c005838503be0dcc0f08c73187634dc018811500be0f1c6cf91ad04f6344412e896102560c0c2ad93fa878f017c08a80310886022c38b8715230a18f48f0855b0ff208c41e38ca6a3331e0c80e514798ba34fc6978c2d192540a615693fca01300c401b8c689e1317342f24d93a33218726c5c5bd23f135c68e780c0936300d40188c5890ab0144113472b8c7a1fe4653455f80c247dc95c43c7850e4ff202bc00b0e56048c32b8057026225d207fc0bf13ed039e0dd8cee80af002c3958057001207843218123078e00c4073855f01fe16e40308d4d23f2117c2308d19191e4fec07d82a91a0103fe288850709fe14349bb80ff1362017c02d8dc11a5e034c64f47559b2e3534684455f8bba077c0f08273a35a109a073c72b0012002c02b83c70bba077c0f080e704e6343c8d6842c84e703fc4d8805f00b637646998f751945039e004800b00ae1cac1e381230c861d5442a80e71a3216d41e9840f1a11039e2ee800900161cac02b83c710aa199432181230eaa0f8c018851103be13fc0f0820b235a00b4228805104e6369c66385b501ce177c2af85610b1636ac6b88cef0336017404381350e2e1c1c6c58d929c2b15ec3114d93817227726c5c0090dba07840ef91ad1b1636bc35b8d7505fe13ac3124d8b89d64c926b8c1bb039235d435b84eb264a36ba073c0310fc61f9c8c2833d01ce021c0cb81bb1ae109ce6c582730fc5362e9ad85b30819215632181230eaa077c0f0865b10aa1c5c8c28d21235a4d3c6d94d7183be078467291ad269e33ba42ac03101ce3f8c045819700be01740dd8ce71eea32323aac25d204a03fc3aa875700b601743b9833d058a039c143819703764ff464643c78246190c6388d7107c6362c62c858f006a0f1c38b833d230a469c3f38219020e31741068855081e31a242ac64305ba316401a858f06e613fc994925326b6125433c8c7b0b6616dc63f85eb0cb621540b58624878f0f1c045819700ba364a6c5cd7107c6077c0f0820b0b5246b40168c69005e01446298d8b078e021c0cb8d938376315a6c5c717067a46143f3815124a64d6c63f8c7b0b6e16ec2f58c8318ba19ac9074d7183be07846368d710b7201848d68c69006e503c9ad4d7198b231b46a6c061205130b6052810310bb11940c2472b8e5630c460b800b0cae21741e948c78cb6173c8d0485d8b6616e42068c348e57305c0058009070a077c1b981e1235a09ec611825d1362310c2f5872b0e67196c627472b8b4e0f840ef81e10c3e195c463819387ee00b202bc00b00120e140ef837303c2015c0c98c171862169c8d6827b184626c462185eb0d76311c62786dd0cb6) (ReplayFast.packedGroup 6 0x4a7c64185b726b64d9c3f187e5093a469c3b98c7104320b1c0e882dd078a0d8a170c04518a631641b9838118ca0c1c170809b12c9092602b8193041a2d3400481df03c209242d48047044a4afc01692b307c61f6438e88b70886158439248b787c622f4392c87b03de23da38ec51109fe114443b81ef11e5092600580570326092438e851109fe08345a6845100120e141b9827b116e00bc02288fd1f0a0a1c392811d190e367c6848da72046501481247258e4a31a247ec51109fe11445778561190e22f66cb845f1b4d22de0ef81e1005a22dc2b7857d0c46187c45e866508d21bcc462471d84ae1c7402393f48e3b083438e919111111c9662c8c7318f6314c2cd86570b6a4d9c92987e3234e053c10c471d969a1c740ef81e108061c9462c8c7318f615842cd889f1d7600b4033809b22f63142392c11d04ba110c6888d191fba473a38ec71d18d10a1643681f1115509261c2837b0326173402b823f0562002427f820d03be141c0f080f30136027c210802d0aa20a1439281fb0491001e22f8443000d1c9643a872383e223f2142c59d06e60dec1eb82218cbe17920c9c72522f61c8c1b98385050a09ec02b800b0326104c4448cfa83271c9402b87230a2213fc228819303be07841108855005922d60f5884a9113144428384ff0a1a31b412e93768e4b0dcc1c2828504f6015c005800906f60aac444872527fe22d4466825d16c640943ab879d19f64d3c9fc4cfb80924fda5b1cca7051a34da466cd01051a323a45ac5eb25491c96005888906f60e14155872306e60a1413d80570e4a22d412e80bf1a16233420991da8e4b002c444811d06f60e14155872300ae14440ef84ff03c22d3422881930e4a00b25a6c1df03c20f84024802c91130dec1c282ab0e46015c0058c6d18ba3144088828d07c6077c0f08725111600b2392c09b12c51c8e005838506f61c94155872318ba31442308865851a2bea391c37b070a1c9415585110e460dcc142827b00ae002c27f8b4d08a22194221888916c60974643c09b1fc12d8e08e8d01267e4d44647488983be078401688b7111224025a6c37b070a0aac0ef81e100924afc016857f111619049ff488984ba118464748659a12326c695825d08c20a345a647258e460dcc1c2828504f6015c00580090a2213fc392888908a2047443288d3813622fe4b580bf12c121960ef81e110c922260ef81e100922196016917b10ab027c3f8c84b0eeb07ac4354771870a0dec814472598ba31643b891db0e4a107c63947258b8a01b40f08725020d1dc60ef81e10ee231a42d38049005a15fc39b861f18f6196c64347718b8a01b40f0873718f64bbc639865726b61c963f0863d250608c2391c373070a0a1413d800b00121444283837b09fe0f842b7857d08a2187c321872318d2317462c806d0b8a010439b8c7b25de196c639935b0fc61f848c291a70c7a47748e887d30462441415a846907ae155447e472386e60e14142827b0a2213fc1f084510032002c9fb90110e3b0974684428580ae002c0048511070a077c1bd84ff03c2082c8d6804708a24afc0168193050a0aac38e811d0e464ffc92286430cb21c946498d2b08c2019c12947258b8a0a3464d83d3194d1c8e46788d30886118464d471d98ba31441e3c461051a234a142c1e103be082c02b8047005a45ec139c09f043721b40f5884c842b21940f58880834b0f2444a419387c6015c1b9837b18da365c221887703c607ac0f78ccb10ae23cc0e583d080af0a1439281930016015c1e3827300121c8c0d28215088631b410d8560842b365c030845f08c2369c64d85eb0cb2171c31d82a9283234aa0d2c193050a1c94391846b0016048c21d8057078e09cc0048511070a077c1b9850706f613fc28681e107c246b413d92ef0ac21c749bb8dc104ba069423187710eea327c8d3833d01f6085467d82ad041a00b40a4805319951c76288850709fe14340f0806108be118468c91a904ba03ec04582870e3915862b08c6c8e4b077c0f089b1235a4022391c285078e1c8c636800b0246002402b827323f216cc2de92a318f51c8e0058057078e09cc0c984430e461c941428d97024600243f88659201e369a3f8c0090016015c1e382730b3a26b4095941d0bc91c96004800b0c86193c9408da68e470a14018800b0246064c21d8057078e09cc004838503be0dcc0f091ad04f64bbc39287230c9e34646e0806123f2156c18147258cbe07840ef91ad15de09746904285832610ec0058057078e09cc004838503be0dcc0f08c17186a110c61891ad04f6308c977825d1886193c22f84f516d1064e004800b00ae0f1c13981df03c2064c60b8855184646b4618934d0509001e01d847f04a61ed4003872501810a1661a803b023a0784621864f08be16f461691cf18361ed43d980fb230a1fc4143828523c121561b98385042609ec0c98c17001609740048057078e09cc0ef81e110aa307444492ef23b60f8402993f2911330d40ef81e11886117c5b188bb117a4c8c8ed485586e60e14109827b182e002c12e83c7186a2154621845f15dd21561b98385042609ec60b800b04ba002402b83c704e6167428881df03c217ac32c92ef0c3a476c1f091c708360fdc61c802d117e127c62786dd188d06960f0864f28160b149418c9e8327002c0918057078e09cc0c981a518d9)) (q (ReplayFast.packedGroup 6 0x17149fd808b00221c5419e80d70c7a47743f3844f045a041c6f341758a2213fc0f080d5019e013c227411989fe078400c93c501ad02e60048c770a22077c27f81e10416013405c8d3b023246b40168da3089e0f8c9108dbd00da17140ba8127187e00dc9fd4175801231dc0f0804d03be04646b0820b005a0f8c6de80b91a760e141bd8cab05560f1a08cc11919ee0ff46b0411982ea36f405c8d3b070a0dec0b68119195611846b082ab0222158c90241199ac201bc61f80b91a7605d46de81230fba380c08c819f011d046605c8d3b02ea36f439b8dfb0b9e04642e280590e2a0cf431e91dd0fce08cc116830f1bce1d6432b85df0b1637fa08ccd6107fa046467b43fd82ea36f405c8d3b00ee4f2c6554119801231dc02684ff0a22113c91080fd1b4605d402c80b902da158c6558127187e046421385a307fa08922b1c0db012a020a0bac059017234ec0048c77009a144427f81e100ea01ec61f8cab021605d46d1844f006e035c12b8d61051a26a40458de70e32168c2e5877324cd05d603f8cf700f632ac03a8c3f00b202e469d838506f63584155828d14aa103c6ea8afd034e05ec97a40b9817201e4040807d195605d467b43fd806e406417f8cd31bfe066c958815082eb36f4060c46103ce297a05cc0b903c2077c105800918ee013401683e31b7a32ac230887b0ade4afc11292b303de1f6447b40b9801231dc0f0804d03be082c01683e31b7a15bc95f80d3044a37ec959845f0fb21c92004c0b5018232ac1fe8175187e045c0608cab016a0024018805f01161c548ee863d0e2e082428884ff016a115403d80771b7a33dc1ef85c5251e102c0bd817914ba02e438343fd9a7601e4005422d8822106c6de8dd50b8a4a3c98f8231061e33dc143823c82eb030465580b52021030628884ff016a11540ef81e1014a04140ba8c3f045a11846de83e300ea104c6d184190076110c6f3934f0f361c9c060825711a600b442a8836845b05d461f81050a2213fc05a8455045a01d40388dbd19ee0a0c6d18095083a4fa46ea4283888602544cf422d82ea30fc28884ff016a11540ef81e10506368c221890104590a0e05a838503be0dcc0f08b4d235a240414180bf117508b648183fd005905d608280db0a2213fc05a8455070a0dcc042817500160a04095808112f636f20bac0a5020a016c69d822d19ee00c47f1871502ea0a346b0422d9a7600c402d8fe30e2e1c548c291dd268a36f42b1863d04660c3c11645638ab616ec6f3841126de368a116c71523ba077c9a28dbd00fe06520bac2090e5218f4118822d01ca158c0ba800ea04716ec8134a25a0462adc0f58a24a04707ec0f789c692f711844bd501180de00227f0c07b27f93f7600880fa9f0b4f841328d029a434dfc8f04cfb83e22ad2643c5890bbd31ee03c80fa98d32c7c0f78a64982f07ac4ad4b7b8a46482a5b1c45f1aa9245e0bd86a119f923d609880f690e725cc429c46308c237020fbc87911ea07dc48b484783be078404d809f005a211c42981eb10e5211e0fd884695df02047c2497b92f602fc4cf49738a22141c27f850d2352117c64f48fd83de25a245bc1df24f51ee6080894b0f72196c28384ff0aa920e64a58511070a141c1bd84ff0a1a0ac44b6896301c6325c8d493ff08be020464f47ef92961ee60f8897285c34094a0282c4823334ec67b8dbd1b061714906411398520dcc1c281130502040461f8c1704c204c44b041138232002c0898c1b00f601e403b859d184a30a41c2837b269a310c156828f05c217248ce4547851e47cc80e41198016044c60d807b186a01e461285c500ee308460b8c290202007c61d8119051e310c32b87dd07a6312c61885cf0a8e17ac3fa8c470b163ad43f0871d8c7a4c5c94745479852305c0808511070a0dcc27f8281187e115413084452811046660d8c29023230ea170cc21184a30d41bd838118960cfc265831d16f5046603c8c2500b201ec61a85c504621d7c3b98547187e004408c82c305c203bc8f242e183de2952089c00b022630d403f8c2118520204612828d06f6036c1c282ab05c1151e13086530589046612b81188227002c089807d1842036c080812b08c2079c4ab42e181b6040409481e71299044e0898c24823309749d08c228227002c61485c5182e0294080805908c21ee2086c1a7098a151a080c00b021a31840898101185201bc64b410d823e04640868c1700de3142124c443007609740c9c59b00af47648c091e0801722dc38e81930492174c11f828700160b8408e862700ae08345a682290fde365c91f85b900ce029423092dc8fdf07840ef8193041a1fbc016800b0492034c170811d0a2213fc02b8b4d08a2110c09688388fdf002c0c9851109fe015c1068b4d08a20b8408e838506e61fba45bc00b0326144427f8057041a2d3422882e1023a0e140ef837303c20f8c01687ef808e09ec469471d8012064c28884ff00ae08345a6845104924d34069800b05c204740ef81e11b3e110c38e83e3005a01143f7471d994e077c0f08db908c2240c4cf809b00590b86124800905c24d3463942e18016064c12480d318a204442e9823f050e015c10681df03c20b84023802d07c631b4230812d10790b86106865718a204440ef81e105c200b41f18c6d0ac3118444f42e198b208345a68c69008216340228c5305c2) (q (ReplayFast.packedGroup 6 0x246007800903c2024402f85bb016e35546b2880d192e051c5b191f9040f00dc01a8d511a0606a6226827701ad051e02f8011005e4fea05bc09100be003c05a80b7028e0044017804d011634640fa9216828f02dc6e080850012078432b8d4d1a3209dc06b80e5889a109a05bc5bb00be00240f0828f0c9a407420485470ebe1d842ae858d04ae1fcc19e8631011600bc06b844d1179024600780091a4a34bc69f864d1a9a25ec680400f801e024404140a596c647e2041c00b070a0dec03c82ad0105024604880090bd6002c007807700f22de405b80a51b7234dc67a87dd26ea37ca052cb79001e002c03b8059002204040528761067a1ea4045808f201200c4019819718da315c62988b70b7206a463840a596f2003c04880b7001217ac005807700f249149ba80a51a5e33c49308dc8814b002c007807700f2016408080a501ca00c4045871523ba195c074cceb0fb635b205bc00b00ee01e402c828701de03a46dc8d2f016e4d82074c00b00b204040748c731a6e00c42e28ffe81d3002c02c8101016e4d8481a8d24816f002c02c81010ec20cf4045808f0062267a048c0090bd6189c005800f00ee01e45bc80590202196c074820701220a1c077800b00b22de4007807900ee190c6e6856d016e31cc62e80a50b724d84335863d18fe1f842c585de816f002c00780db16f2016408080850062022c38b871523ba02dc2138b79010a10ac0058011020200241118613200a139c3f740b787be002c02c8101001248444b0894b117e25b441480b70a82476c30783f308560ef438383e912ee25bc26a81470a46122c25487bb0e8a44c40f487db0de1081e0058b79003e008404280090b0a169c21340e98c86173c0728db918da34bc6788dc900621e0c93040e5814a00c40728d3719ea1f746f940e58b6635340458715067a47743f385df26b6162c0728ce7227233f2072c5b30fb606a468f8d471bbe36bc708920d095e363c17f93c2814b315c62e87dd190502460078083810a23d2007cb79001601640808085001e36e46aa8c9f18da02947f187150e52020c074829101223702041c085010602466aa8101001204ac32b87b912e9020e4298c9e801f003c5bc800b00b2040407285b9010601f40488031011647e438a833d23ba1f9c230897300b201f464687db196a325c2dc80090b5200842f5920f18ee3ad2048c5b918a20a9c61f4083810600c46308c5127963172041c37b070a0aac042800b0106016408080090a22141c27f850d01161c5431e8207192e324c80e928f23520c3c0c78091196a173c0bb8cb88123022c38a863d0abe024465181c91931081e2dc8101201903960058059020235746398ca70062022c38a863d01ca33d403e8d370b8a1fe2072c0091aba329c639800b185a37ac0808b79010a05b404185d301ca0a1c6fb81778bd6196c31c40e580b200c404587150e52029423080e8801f2de4005805902020e141bd92111362022c38b8715234e477444483df19ee0a1c155823700fa003c6ae8d1118e6329c67a82070606097405287070ab6294c0bb840a801f0f7c080800b00b226c404587150e5247742dc840b1b46323c62c8ce5014a03940bb817b111e003a6d1c10100160164045871523ba16e420583df0e521c5c1038d83192e318467580a50e0e05dc0724d838cae3532444cdb91aaa22243e98d0a9ac34eb46f74cf7810a33da69dcc8f25d6346268acd55192e35746b285b508cb11948fc4cf78202002c004812b12da20e44a589630f72038c4ba8c970cae329a669c961057225d2659c5bf203a08c414c8c96995734dc69f92531a5531de2c5866b196530fe0478fe3133d2de6005807b02020214095883906f6002c03d838501020aac00485eb0ba218ec09587b8969b451c692497b809a25ea110c59d04412bf625a86bb1a35267e0cf8c5692f716a413b8222908f211c440c8810e4707bc391488190ea080c4404901998612746a848d3a2f62156093800a906f0a642328b79150d1c9600880430015158e91291d687fb0dcc27f86210c3e169437143c783be07842be857f00590a0e28884ff08a2002c03780750202325c6308d511aaa11841414119870a0dcc0f080d101aa013413e40b981fa47e2004c1191956158c6de846107fa002463b83c7009e0f8405c838503be0dcc0f0827d02ea025444e802c8ac70f1c20983fd823202e40048c77070a0dcc13e812f02e90fbe0ef81e1041a020401643c7817213fc288844f0232002463b83c7025e0e141b981e1008609f406b43c789fe14442278da3023232ac05c8d15001231dc0ba922104ae010c61f810b00b608b62cd80412406476208ccd610172002463b8511070a077c1b984ff03c209f408c8175024e30fc116807b078e035c016844f041a34ec02f80b91a2a00d40048c77070a0dcc13e817501fa022c208833d1bce1f9c08343c7845a01ec05c8d15001231dc1c2837304fa05d40938c3f006a03f4027804b1b46334c2cd81ab011e1c5c19e91850fce412c6ea84151bce4bcc9298dfa845b02e468a800918ee0e141b9827d02ea049c61f803501fa04640ef81e11b7a08b4030808b1a761c54106807923ba00b4027804b1b46109c669859b06d6360c9468cf701a64a7c3ed83ee845b002463b838501720dcc13e8175024e30fc68a803501fa144427f81e100da) (ReplayFast.packedGroup 6 0x134688859b0096333c01b8009011608b438b8257230a469c8f0932902a2086421d84951bde0b7406a85a50d1e18942bd86dd0c3e02040428665045f3dd4097422781ca122a103c0e51b3e166c01b81e10246022c116871704ae461476a80d681cb00240ef81e107c2169c027844d0802035c910825704ee03f4688803501ca34dc10683ef005a36e402c807900fa022c6538cf50e2e1c548d391dd23b24bac3ed85991bd637cc70b8d6081cb00d407e808500be022c38b8715234e18f48ec855b0b321fe41188def194e0a1c2578fe10855036602f84088123024400780e5040e0044027804b009a0364113822f0cae098c7ba82970b1a0c0c929935b1a32335c2db836b1c16361c1968243050e115c3cd879f0ee61c7c38582c7011e08641e2819706b9115e92981512662381a181c0110fc61f9c8c291a7067a4ca4045808f00ba065c18181bb19750c0e1819402852f3424663858f1b4e16d42ef87e30fce469c19e91cb011e021c6ba8197282a33ba131c6570022013c113804d00960f8c00482971a12331c64d858f00b6022c38b833d234e1f9c10c85df05ca16dc2da8dab1b5e098c6d342978cae0044113804d00960f8c042800908ae474421d812f01aa095c2ae8717067a469c3f387d324a64d6c65e85b702a20a5a2aec08b011e016c0d58c8a88af1e7c8c2871f0fc6022c047935b00b601740cb85b7191a32d419992588607053410c42979a32347c68d82638bd619ac2d2920e845f081c355800f009a340c0278d5101ca0044113804b1986021400481ab085a023c38b9185234e508c0a882191ad20b741318624844f03f409181f58216487c64b40d9840e004406c80fd0246041e08591a281b3081c00880e501b2022c047805f00ba065c0dd8ce681b3003c103804d0096013c00b80e5012202d419e87e7044e041c02f80d8820f0cf43f38717230a0f8c0048d251a5632ac65f86570bd617440a8935b1a8616dc2d28d470cd6161206cc58f0e2e469c10c87d3072e0cf43f387150c7a041c81193610c96091c0fa80d8844f34246818d010b1a195c2dd85de840f039404883e3001e00240ef81e107de081c21d844d044e0a5c181808b0e2e1c548c2863d045e47446848d2b0416200c016807b054d0c0e0ef81e100b2017c016820b1a010a5e00780e5040e089c004844d087602441f183ef06060a5a113c00903c203f409180cf044e46041174297852e022a181c009089a10ec38b833d230a1f9c11791d1020e34aa14bc1df03c2016402f802d1a4a34ac435865723a21e6c3db8456840f02441f180e5001e077c0f080d72442095c07e82070fa61d5c19e808b011e01640cb87f10059081e91080fd0012078406b827707c60fbc6818d010cae017c2dd808b0e2a0cf431e87e710064d849ad820681cb0244007800903c200bc01b8035006603942d3844d0802035c20782771a1e2bf465e4207854e0a1c7f040e592f63422048c00f010a002404885eb040e0a5c0178037006a00cc07281e101ae09dc6848cbd0b4e1004258842a852f0c0c091855d0e2e022c047806100be016c02e8c9f1a5e33c414b832b036a35e22aed1a70916048c04280090a22141c27f850d03c2169c226840101ae10ac257825704ee1f4c9bb8d1b00c216e42c5808b26123ad2245c085084d0c0e00485eb0022013c0268303091610ec064855d230a47446cb8d090246360a181c04d009e0044288850709fe143412b80c70aba469c3e993771a12047c181455d8aba1c5c987455d83c2018402f805b1a5e327c15480f089170134025804f01aa03f424587170116023c030805f00ba065c6cb8ccb1a1634bc678858d06d650546bc448b8012469c2458cc70eaa3424321858f0432187c17285a51b55122e8d391850012163499484950606332c68581510432371416e814d0b4a023c347861f067a19ac32187e71b9216dc9ad430380c2022c19e87e70915081e00481e11aaa01842dc8207016e022c38b833d230a469c3f38227045e035c027804b0d56354466185df2652054432184951ad249ac1fe422f887611348e88d50844f002412b82770fa6340a05bc1e1016d081e030800903c203f4103802f006e03442268d50840f03f400481e1040e0344067843b089a095c13b8d5123a2340c3cf870b0fa5081e07e85b9009e01343558d511a06081c06a82570fa61d443ab91dd0f3a432423691e0840f013c6a886ab0b7210ec8f08797045e47749ad84732191024600780850012024407e81231aaa3594030820703c2039406842078d563aea0d8c01122f506a63e991df2191024600781df012208341038227060637042da864d0352494c2c687e30fce461419e93290116023c24a805900ba065c678818b065635e40d8927f199506a600481df03c2365c1f0804f005a06a402c9026860700240f080610b7247e40458717067a469c3f3845f0aba122c6d38303089a1f4c318c25701ad122e2dc848a8abb16e40278da70917163475a4227841a00240ef81e1000200bc0018037006a00cc181864d035221741538079005a0f843aa8cc704ee089c6d5858b1d7506a6288850709fe14340f093770352365a181c1e11b4e06a468c42a783c2326c0d48c8e840f0244007800903c235546b285b9014a345405bc02f040d02966aa820d00f202940ef81e1005e00dc01683e11aa1)))) (q (q (ReplayFast.packedGroup 6 0x41e6808d2b006a4f6c80a40e58a8e34041168d2a81072de405280030016040402c8009001e0214636803101161c5431e808300f234bc053d01d269a3702041c101070a0dec64f812b269a370443982b11db5000e048800f03be020c0188033000640244d88c53083640646388c6501ca05a418280a681cb003c0018083006200cc6299009083631c44d8901918ca12d4053c6bf18fd000e004800f0122020c0198035006e000c052859d014e342465e8123083611346878401092a12d468d80e5054e4f2c23081851a0234642e692a281cb01840ef81b70a92023c38a871b23ba1f3c93e84e51a3e1afc2628d0719ca01dc22c40a792f60022041c0e90106018420180a50122003c00480a712f60394091808b0e2a477469d887300c2022c38b9185001207848fc82070b7a095c06b843b089a40546d340e5841a01840ef81e100f2096c90f802d01f603f4045871523ba041c8fc85bd01c9041e03080fd01161c548ee81e103be0834016825b08be03961b980e51c161f6c67c928d1b0e48640d240e58b9a1a8a053c0b500c20f7c1c2837b055a039408380db0ee203dc03b80fd011647e438b87150e3218f48ee874d0816117c22e8d3f19f2082418d928f033e13241458289063205e40bd80a70e0d041e0728403024621cc8fc40e9801e171c08440b9a3420022041c009001e4d34030810101161c5431e80a50012003c2ce80830172173407485bd0bca197c70740e98a22141c27f850d23f2117c23091a881cb16f42e28d3e8173100c5a693ff063502de00481e101a2033c21d825704ee064c68140a5812203946aa800f016e106c6a88037014a172407492be814b003c05b841b1aa200dc0728d55070a0dec0528107192e01e469285c5021235941568b63017203da083c037001203946aa800f021611848fc85bd25463592052c00f016e041c0cd841b1aa200dc04880e51aaa01840ef81e104b6069c04587150c7a46ec692820d005a02942b08c96814b03946aa81a71eea35942de80a4834f03f40fa4107801e02dc20d8d51006e03946aa8d6d0b8203a40d38d6516c647e407e8106834f03946aa8009016e003c20d8d51006e03a40d38d6d0b82066c2f58659037647e4230863b0552325a0ddc0fd0216325c1549230834f35b469287dd25d903a66b680e90216325c03c80771a4a1f7467540e99ada1704030808b23f21c5423091dd192e01dc074419b801e02dc20d8d51001203946aa8061020231849f18d650b8e507a05bc00901ca355400780851ab2109405b8c61201e508205bc009012203946aa8061001e16740f080b7089a035c910825704ee03f4681808b0abe1c5c6b691a70b9247642ad859923f22d8c8fb85e481cb003c07284151ab10396072807b192e0dec1f1809107de0e141558d2500be003c2e58009034e3184800819a834f039403f8ceb034e0dec1f1809107de0e1403d82ab1a4a017c00785cb001202dc04687150c7a32cc0cdd2b71ac903961f1809107de349402f800f0012077c0f0800b005a02dc208820b1aa2340c2cd84151ab2039467581a7011a1c5c8c291a7202a4764073c43b0c6103966ac83730a0e0dec27f80e507a215442a48c6881cb356428384ff0a1a06ec0e084b9120215442a4891e81230244007800901ca02440738d550022002c0278d51009a340c2cd804b198600bc00780091a4a017c0cd8d652006325c8bd80fd01161c5c8c28415209635620cdc5cb2545039e00880910012003c03080e5269a34946b28771101a325a072c5cd042d0246008800f070a0dec07285cd0336024407342078e2e1c548d391dd2192156c2de91d91a310246004800f012203940cd801122f603f40d9865f1b9a00bc70781c988be362a0d9c5cd27d600220cdc00f01ca1734084d2a30011039607280910012003c9a680111a5e00bc69f87710b7a324c084846481cb0244004800f269a08a401780110ee2039464f8737195d039602f810901161c5431e91dd203a4d146e040918022002c00780e5082a017c2e5804d0096013c017801700220064004859d0122066c65e8123011608b438b871504ae461431e9015203a10ec9778cd68337017c026802f00124c3c38b8715230a18f480e81230336412c8f08d0f1bb210ec116825725dd066e02680090ab6166c1188d19050e4ada048c05f0012331c6848d9b0122048c9908731206e1c546d38dab0c7a17ac2c2866b1b5e170c3fc93fb1935051e0a7814b1271047e008919081cb00448c880e481cf0ac411f40e5801e0044005804d0096013c0178d2b197e34042cd812303661c5c8c28f83237902460cb819b01cd003e00780911aba03946cf8037039234dc1138db9040e047c2e2805f0116051c3958714840f02440e48d3700be003c6ae8009040e25ec68842278122072469b805f001e35740728d9f006e00240f08227002201ec0918207194e022c68887170e2a09dc8c2863d01ae4a2421d9388844f0f8c048800f03be07841138d110487082c026802c844f003c0e480911a6e357402f80e51b3e00dc131808b0e2e469c8c2859b040e4ca410c804b029e333a0e4c091001e35740728d9f044e0f8c1f78081009601346678d110b36098c1b582431afe017467a9415032e07240478dd10e2e4614825426381fa04248bd8ca6848702440078d5d01ca367c11383e307de) (ReplayFast.packedGroup 6 0x1abc35b86b52165044e17a8112820f16ac08341f580aa3b8a0ddc3a7272d06ce1de86ec83530eac0ae86850615069e29d8fcc834b149c2a7419b86f20db413e41938dea46320c8c4d72291061615682b1015248220bcc395215d05de2618ec282571864372411f8096463a089c1392249042602f9360820f014c7a040e980e204dc0df819081cf077c0f082428173169493440b780da3aea052d18523a1015e1f88230805f01dc0ca400f80ee03ea001c009070a0dec001800f00ae306c052802f186a172c05b82ab0172118c95b8c428173000c007837b00ae0e1405b82ab1852306c4328c24816f000c007802f186a0f8c08f83ee805f003c0018057183600bc61c8c290226077c0f084612796309410680b718620f84027802d00fa30842628b30816f100c053c3e908490296007802f085600bc001800f187630a432b805718360444089800903c20f8c05283ef184a0a344d4931d18621d7c226877301ae095c16240a58226020e027842c80af000c007805700f630d40178c3900ee308403c8c250b8a016461480090e6e4c7c3ee8c430f56312c3b185cf06360a1c0bb8c4e80af00bc001800f1872044c28384ff0aa2152402b8425085a172c004837306f631a411083d680af077c0f083e1009e22a4016403d80de2152007c00f005e141c27f80950aa21c940ef81e1013e1fc4142802c801f1c9400481df03c2020c0059221019e05e421d844d04ae02dc007820d005a234c052882c801f020c005921f0106002c392800902f2488422680b703c2033c12b843b070a077c1bd82ab014a003c466882f106200b2007c0090e4a020c0058179244210ec22681e1019e095c05b80a5001e077c02b803d07c610646cf802d0cae2102052c0a7007a0292041c725001201d4039809700de01c40418101244205e422680570009020e1bd83850556258c499894b12e205c46758ce7051a323202bc1e1019e095c910843b001205e405b8109007b166c02b402f805e105c01e40818196186a017c03d07c6000c0048113185210542078c3b1862195c2c6808307de00bc025804d183a308c05c8c470b4a020407387e324a6177c62185b70bd6483c3358c4a81cf46148d391d1012210ec12b80d481030024001803d081e30c420a8c3b0b1a0f8c04183ef005e044c0258c1d009a308c05c8c470b4a02041068c290cae077c98280c901ce310c2da925326ce1f8c24a91a704320b74312868f0dba15ec33283fc81cf000c01e8083010208ba041c40f1862105461d8c29184a26a460d807b27a201ec3b8403d8106077c0f0803d01d2107439280e71aba36e4083812b1a6e083401688d30ac2329a095c1072796234c653410780e601bc69b93cb194d039e08380e7025505e60f0817881cf0254073800a825700240f0812b02f309dc067412b820240d41414107870a0dec083800b02020a0c908809500e601bc66982ab12c5041e00481e101ce033c06882570876182405b810700e601bc002858f00ae04266cb8d2b2796326a083c1e101a210ec067825703be4afc083802d0212163402b8657108645ec05241098cae210c8bd80a6820f45ec08340578082015a05bcd031aa2010405b4107841a0dec9e4810710e6234441d887927fe037464b40e783be0784093809f012a042432b8d55192e11843f880e68213077c0f088af115a00b2074c03d0106000c0048113185230ec21385a7009e113432b840109d638f205cc15105ca3b4201ec03d000602e46128c351852002439b8733188502e605c80090016040404a806f0f7220e205cc00903be0784021800f024e025405c889d01cf227c01640b986e6141c1bd84ff10e6196c1eb8555108d00f600481df03c2083401e80730016010c0078273005900f60418003022630ec61a85b9041a00240ef81e1084e0f842d3804f089a00b420080d700b201e4258825704ee306c60e8c2308c200f40d440838006002421084f50006108461481b30172020a072c5c500da18f46a540b98b8e02e2053c111193502960888c8e812301042cd91d8810730d462187371849003e0f080cf0c260342001c003014a0244007800903be0dcc0f0808301ca048c053820d12f6342c01a80e91b82193c0848d9701ce016402d805d005a327c67880fb251a48640d28d788213083400481df03c20f84226802d01ae016403c82570116327c38c82912055029e041800912f603940018d2f00be02940918009001e342c01a808b0e2a18f40534107870a0dec8e940e7806a022c38b918503c208b4073901481cb020c0528091001e077c28384ff03c20f8c1f78411021200b4072917b01fa05e408384150256366a083c3e307de07840ef802d0416041c28384ff006e022c38b8719230a1dcc9fd8fe1082a156c143855123c210ec06b825705860b141e2846b03ed041e0838d2a82f3141c27f805f082a34cc095c5510a9222a2072c3e301220fbc072805f00b6324a072c37b07c602441f78385055602940f081df021200b410583c70106003c00484110b964a84072410783c2340408380e704590426041800f001210441f1809107de02941c2837b00b201ec155810912f60392084c5cb256d039609180e503c234646d38035045a022c12b871701ae461480b40e583c2193c072825701ae10ec083901d0ebe1d843db833d08fe022c23180371935)) (q (ReplayFast.packedGroup 6 0x4d7a6a1c3bd03d1134634b84d08ec714f43b1406380ce018a646c3b5191918c61dd86309a7f01fc9e8482f870a000c2f9837305011db62a1876c830b20bc0c24d3b8a764caa69bc3b72041208e1db88229a6701dc91d4d2f80da44e2695c3b124b934961fd867100590b660ef82d89a3f07c40fe88489a3707c40fe89b89947346c06b4c9f993e3b94786828f1dd1327e6518c9f2099346e01181628e4715143914d1986da0ce268ac1a7154921d600d801101ad1c8e391820310e93446090810f1c41343e08881049a17048c08e8e1a9a13006c00880ce9a0f17642c243c7889a0f1a681c3ab0dcd340609d816299f3082c67c4cfb89d610aa1fac42707c20fd42c24cc7802a0b440ab87668ce3123c66342d385a619c267cc20f04f933de2d4862299eb08048f84cf18b3e168c1844cef851e16fc9684ceb83e215142ac81fd1261138626e84e115b1339e1d586830dcd3396090811b024a387266bc52f089d334e2b68e14999703240164cc785a24e9a65ec5710afe188a33fc569282d19c633f8670997719fc25d4cb9840607c452d4cb5840633ea64bc1f1040607f44e143c78b4e0f1a17bcc9714b50bbe17b82ee93b327641a389da996716d42ef4caf86fe0dc41864ca785a2329a655c6752701329e0a9814290c708041018862897b455425e838a99470a441469056993f0a6483f4c9b8aea15a43444729841608442c185710e51326674482651fe1325e52a82b514a5156e185866b0f52156a649c5330999323e00e801102d1323629e817b03d10f2e1d883cb2569322e2c0856f0d1d133e267917893eb29e40f589f4990f478c2e392388487090c8b082a6917f19dc45f4c83a2c21b6263fc2cd18a5311e1c5832305552ee62d6868a97672ecc6238bb8976719dc5d94c7380ee0632017cc73005d1f6e03787db01e531de009801101e531ce011801d01e131c61cc851d1e350e6e1cd92ac98db07fc0f68abc98cb40c43634c5998b22d1262ec35707b130860bd8c2098b311cc5994bb38cea2eca62bc29920a10e561ca86d887370e6c14a466f8baa19ba629c247072e1c82628c51f22f10c8616683430641313e2ba927082570eb40954c4b875a0e2a354c5a90c35123624686a8988f19e4606466d8cda1a2a621c611117a1b8216cc6cd05b20e2a61fc6fb24c50a5616682949877459c8a1473f829e1cfa61cc04301a130d616a833898630e941eb42958d320a52616c37110b930a60a7867905d130962e58584984712242544c21876e1a8491481a6983716946c9433186620aaa5e7c2d507152de6125915316c709f45a6c04d042d2d2e0c392cc95fb20248a749b1a29e267e8b092b492e7233413f49638b3e17942ba868a9273168c13f491fa2ba1d1a480c14f2769115e2e6845691eb01140b048d38ad21a2a468c52322424b7a466c0551ef51cfe39f82e8917f148c93748bd850209f445bc04d0bcd1c063ce87008e831a643a0488f8782064a444c3b122d121e690f807b00de109a432c01102c5217615882ad00f2487a42ac3ab0d0a14b437348538ece011c18348478b3e210e34488418aea179241dc3a32431133e27884ce907315ec2b986a890630fcc8ca482f841e0834156482da0d23fac1328e868ecf0c1c3d4822284d71d9c13548298b521872406c6cf2539200e2ce85e50ff315cc30e407d8fe601f415547f385620aac3eec5d325651f6e00980a08e571cc4021801b019d0416082810b0e551f4e335916f0d111ee68b0871a8f57202485747a9860e16b4185479d8a5e183c37343b3a26206ca14ac3b322621df414a8784853b0eec315829c8f0714ac22747718baa1a923b1c69d091213640bd84ce8ec31c44410475f8a1613f425c47578bc219823aac06f00e60aaa382c3b30e091d462009005009e09ea3a6c5770afa18da3a0c697179d1ce61db936a8e67202489881a68e63010c050472b9c3e045c73941059c3e041470e47298d120c22188c2cb0e410a4e18882928e4b124c289471b87764ad2385c5c90d5215b42f2429387660c541498f428e0f1ef439c417f80e605fa376c2b10556174c372c07325651aae83f907b0c8a41f2190c16f06411a1e1688137060d0a5614a86ea8c77184c13f46338c1e1b92318c53f2259182602784b88b8701bc03b81d48b6f084425e45b189ee4be22cdc6cf049e0e2a2ccc37724b50a561b48295063d15860ef82d1228115768b387de891719cc245455b8d120c2a18dc52b063513fe1f9845289eb17ac13e40eb86fe0dc41c280ea897b0b4401644a38a560fcc16184b6891705741824435855a115c1584255886a10dc12a447f884e4c44215446589fe14440ba845481d74554075838a88b301e494f445780f24aca1fec3e107c6108a1f7c3f90d0e16c2181c3a906050f1e027840086d710b499c842286bb01cc11d431b87e6113a182c3f309d612f2181c27d05df0bbc1c542f5849e17c2161c509089d0a9e2fb9394852f092c3a0428b83ea088c023842c8513092c13e42838c6618d42c242678742099a031c11100c509ce2dd8c8684c714a497f425b8b723ad2121c3bb260d06462998190846301e4469422f80c24322043c033010d040e0818b4a845b019494441b38a8606ca0d3c3b7034d08a60209014844f01b418d4151807e054210cc0710945085e2d18224840f01ac3ed41f7a16a) (q (ReplayFast.packedGroup 6 0x2c9244cc6cf0d9a1b2c10585a30b0a17242f0861b0019206666c89dd0f4337d470186a7113234e21f5c7a92066142c27e81cd096e125460b86cd0d96206462a87a10be611041f584e7230a2ca43f1869719b237e46fa86fb092f125c3304cd98b7219449ad47a1a066206462a84950d9e1e8471e82fd0ad216a43e88de904ae358c32b825b0fc61f843f2918523ba1dcc99483eb00023aec9b18dfd08da4bec32047a1a066322440c8cd912f61e8266ccd850d7a37a2644ce0112f6320262ac58d0b2e37c240cc495206627742108819164625ec2cb8e00964720644bd8c411ac6018401b92a902464f6a4eec5a30d9e1b34365820b0882226c2738585165217242f086970df6386222ec3d107922c8c58b85fd059107363d49033182e1b3c36581cd0882110c22e85a313ba2c144bd861b0cbe3222582c5a30d9e1b341058e011ac62c142c285cd0b8e34f460fc7371bf92c1645184210936375a4eec5a320661b3c36686cb041620644bd8e011882358c2cb8061006e048c0458717230a4ca40e48dfd0b8e161433a88b29033168c36786cb183231e401b861b18c6196409181c918f911762218441206611743d0903312f636146c38de88f43319c64086bd18e9117620182fd223a108a0e6c7a9182e2c9c40c81cd05fa44720e6cc170d962cbc33a87a91032305c3658b2f0a3640cc20186cf160a109c6f881cd0b72277422e8e0112f616a430d8c810c860f4a22ec58d0b7219442ef87e30fc246148ee94011aea000422e845b08161e1e24487a10f0d2c46704845f16492c166c6889b0d9e1b341be83830416168c2c285cd0b920cdc6a28e13062a2c4240ccc170d962cbc28d889b08061b3c366837d0706082c21185a3203216142e685c9066e2c4433a8b29076e34ea3d4cc17183e20643d48b270d962cbc5dc91ea9033307c60b84fd0a16125425f85ad160a20646684c1f8882110c66a897b18a92c16594938b0d2e337a40cc6cf0d9616e440c8c5507a6190c328861b19a920662c6897b19aa3314220939d10311ea660b87a90d9a1b2c34484030d9e1b341ba838304160c2c1128019008e01342c28c1f084e315480785c719b11ea61ba84fd0d960e0c28585a90b5a1ea466a8cdd097e11045938b2f0cf62c12744c6bb0d823632743c4c31a913a0636685d72025377e2d68dde9ce738746d04e3d80a23b826efc6cd0d9640cc3af868899d7017c6ef4c178a1e13f4228897b089d25160f18cd08ab315646758c17128938861c38375043e08942d482809c3f0a3c5804dd9984a082c2d78d071a7237640fa4e1d8d6e1abc6bb8bb91b59386e70686af1c11385e2578e158d5e312257bcc45184e0e1c1be82ad15ee30aa708c8291899309610585a318492bde1478af69b57175c6bd8dab1b75383e01b94009a0f1b3c36683e31a0d382e6c38d849c0f35dc6d086bd1b59367e32b8d9e9c071b349894dff9772351441486af1a9120a6366882899d314141f0820b0b5e13f4367850f071219bc6a48bb90d5e3512660cbb91a8a162c0308d9300aa3aec12d81231a821f843f385cf23ba0cf46a482070116023c6748033032e330417e84b124651dc636687709053175435142778d9e1b2c0068c8504ee20a26fdcd930b5e0f84367850f0712141427e820b1b36162c6e38ddd0cde1ad47094d9d9b5a1aec6ce4d9b8bbe195c6cd4df79b8e1abc6e54da38d9e368a5dcc6cd0d962ee26f9cd9300be1b343658d571be62ee46b54df38b161abc6b785cf1d76359a6f7c5df26121fea6f5c5bb0d9a1b2c38a833d23ba1f9c3f580f90c86177c34e858b1c262ee617f8bb89bcf34e46af86cf070e0df41558ca90c824f2c2e88dba9bb3095c6c9805f1abe17446f68dd918ea09dc6f48ddf8c92048c2a34dd99b2617446f6825700be357c08a8d6c9bab1b343514dd18d2e3862176c54305d9372693b87ea984b1b3c36683e318493716367850f0712141427e8db11b320f8c3374dc1806200cc62a4dbd9b2616bc1f086cf0a1e0e2428284fd041619bc2e886b71c1a191400648ed8d2e23b2636c37506fa1b2c1e886fc9337218c636895b03de266a64bcc97145728ac0f581fb157935f66bc8d219a4235f26dcc5ad0d1136be35087ea9b571adc6e54da78aa248b26d1c5d10c81367e3258d669b37192c6ab85d11acd365e2b486a29b271b3c366820b07c216bc2c245918b22126c22083ea9b1f0a1c3204d8b8d9e362c6948d770b76494c9ad8d890c8648526c5c3e30d9e143c36683890a0a13f41058d8b0cde16142e88d8f0d6e36c26c7d2530d6e38326c5c5a90b5a362c2dd86bd1a89362e40c8d878d7a38026c1c5b90b7634c26bfc6b71a9135e636086b51b21348635b8de0994b34d46ad931d194918fe2c6858b1b5908b622085931a421212048c5c5045a18fc0484d55874e35524dbc25f23b10196032828d00ad269612f8e80934726944db85fd134526962fd85f9134935d62208593219200048f040578b76015a198c37f066122de17f88b69adb193c2a347fb80be022a3f5c5c52425111e223803b0fd61fea6b4c287044d35964058b7a8a9f14042a740ff81fe28d26b0c073047d219600e88649abb032c13f4af58bf62bd26acc52724ea153a6aac6f70dc535461ac93a49a970e942404681874e1bd431943cb86960f2a30ac6150d021b9a6a3d1430cf6) (ReplayFast.packedGroup 6 0x2dc12b81031b86125c32191e28207191c2ff40b7800e36641e48dbf0882015c01b859323c21e5c31e85a307ba1b3c366820b0ed2274c00c85850b9217341048dcb1a62371c90d82ff1af5015e60b80070d9e0e1c36683750416015c2d18c251b3230dc21f8103079236fc1408441092e370c05b85f5088d125e36786cd0b8e1614486865d1b9d0f260038c25182e09dc32f8dce8207001c02b8c251aae305c321865504ee36fa02bc00700ae30dc0038d991b76159c6df8047182e355c0818c6f079234c44d484971941111e2318ca08793001c6cc8dbb0ace36fc6ab8441182e0dd41be8447079235ea223c0070ebd040e328858d088e040c2a48dc301a632822b3c0071b32305c4bd82770d2a31bc6ab864304ae00ec221934f0f36461439387e316ca32842a480d324a6370a2a4cd8307a5015e60b80570a92159c6208c3312f609dc3e88c190c8638123e8c3e3182e1b3c366820b12f616a413b85850c8616cc2e883d318f91d761f186cf0d9a082c6d28da90b5217442c24567882e0f8c60b86cd0416377c2b386bb0d6a380470982770d2a17549ac456787c61b3c28783890a0a13f41058dd71bba16a4357866f1bc1152602b83e3182e1b3c1c386cd06fa082c6f48da112f616a463a8d070b0a357c2218d390ba237b4156828b851e2be202bc3e3182e1b3c36684fd0a16082c14587d100ae36846f684410ba216142d68df1082e374c25b849b1ba6141427e85510a922fea02bc0571b52105c10586cd0d9e0f8c2e885850b5a367202bc75d00ad0f261e883c9162d015e22086510be60f8c60b86cf0d9a082c2b385d10b0a16b402b8d45082e1aec69a40578b76174432885890d9e177c3f19185280200046c780568fa30a2c1f186cf0d9a082c61e8c450ba216142d68c490cd31abc708428b851630cc22086470c4e17cc60b85678cc22cb2145c6470c4e17cc60b80470516159c330866908822cb2334c5890c8e189c1c3837d0cd2125c1588c9d15de019469646698be60e1c1ba828118d611141308b668acf305c33485ad0c8e189c2f984fd0a16354c3308d6b0882105c2b38d5a8cd3011c32386270be6305c1be820b1a0e088c6a9866122e211045c7862f17ed0a2e32385f31b4211046af8da10c4e305c27e850b0cc2105c6e9828b0b5a37c42b3c4b709362ff2145cc170c4e0df41058d07051634e48b8828f171d08262d985c70b9217346e18dcb1a6217a433482090acd1e8602f80568ebf1f1c1ed8df68e5f48043fd4115822a017c7ff46a99c021abc414800c8d3f38746e246958d9e1b2c67b463f8d9e0e1c1be863701f2174c15545f5808e125e093922288bb049c39842778d9e1b2c354423fa2ae1bfa0e6c9190c9e358a05bcbf7120617842c24007982e1b3c00380b7199240cc0e68da10b7218fc13b8c6b12f6369432885df0fc21f948ee87731aa6049422e8e3d05fa15a43e88257058a0a1c11f845f0c8236a211fd10526c634b402c823e88bb354c1ba837d0d9611746bb43eb80ce11849b14277816a073400380b7199240cc0288e2105fa381a0e6c007182e1b3c365820b0b4609dc6d281cd0c3502de00380b71b4a25ec0f18c6a816f001c05b856907d637546d843eb800e09dc73940b784ee001c6d080b71c3a36c21efd1dd0c7a36bc94740b7800e09dc6d085890d9e1b3410583df0b0a175c2e78d2d016e36a21efc277000e368432885f30d9a125c4574277800e305c36786cd0d96082c2d181cd04ee36c42e485851166226c2fb88ae84ef082c00385a3039a3c2434c86971b9234b20e6c6cf0d9a17846da85850cba36a422f889e800f305c1ef86cf0d9a1b2c10581cd007e001c2c982770b461104597889b112e47842c287970b66171c2e485e1165a191c2fa8e0d0d2a159a13bc007039a00fc0a28c1709fa142c13b85ad097e0faca00917d19b10fae6f88441094a2c9a13bc0070b26073401f8c1707be1b3c36686cb041609dc1f58441165e226c44b91e1165a17d42c287970c8e16cc31e8ded0ace483c2e78d391bea1a7c94743eb84ee001c60b84410ca22cb213bc0070b26073401f864304ee16e42ef87e3230a500213bc643000e164c2f981cd007e305c20186cf070e1b341ba84411136478421387970f36011c3f6822304ae17fc6f6920f0502379c3978d38800f001c6ef8007080609dc2ee842284ef07340a280070ebe305c20187a119121294451842508461ea45824007839a305c00383eb04ee1e846448597094a228c3d48de9160a2c8a3d4c6cf0d9a1b2c105897b0b5231d42c285e10c351e862218b27094a3804588934d1be109de60b800707d607342dc827708860f4c5938657094a35aa13bc1cd182e001c1f585b9028a0dd436583831912054425286af0f2e2cf4593936723ba19dc321865708d62c1c13b910506163a0469343eb8d9a1b2c6dc4007839a051460b84fd0a1612fc2d68bb907d6001c3d0869709ce2cfc2348b308f431a5c59440078b5a1b3c36587a112f6186c311864304ae1ea46fa8c851ade4d3408e80071c191ea6366938b1c061a8c6af8d390b9e1cdc6f647a19bd24e2c00643eb892a1b3c36585b926ce190c325861b1b0a37f435b93a30019073660b84fd0a161ea481981cd092a12dc1f5803b0886226c1f684e70f2e46145948b2b0c7a1f8c34b881911321e842dc83d308de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x364c18e81510cae193c1648ded1bfa0a2c6a042c9800e364c2d985c71bd234e44bd8c75006226cc08a4151863a018402b864300aa001c6c98d631a4e25ec13b8c63087600c40a88d5f1b3e022c38a863d1ad203e20a8cd270c861b2c2e38d6708be35cc9f885450df5015e02a80071b26015c16481511ac6357c4bd85c718c6403c6b34151800e364c02b82c9063a01540a885c70b9e37a469c8df512f60194697415182a20c7402a80071b261cdc6fe8ded051725ec2e4828b1c1a00c469742c9870e0df46158c27187a171c1568c4508be0a3c2f08b9280af015c1648c2b184e1cdc62242c98bba100c0038d930bb60154030815105920c740458031051625ec60f8d62863b015409181171ac625ec63142c98e3a1c52145cc630e6e31f20a8c0551a7a35044bd900f18bd015e2ee8055000e364c2e7805702a234f46938d4912f6048c032855f1a6a330435b8d2882a3001c6c985cf0806015411f81511ade1adc6f98d4e82a3048c0a887fa847f177400385af006601944bd800d19aa1adc71e8d8482a3001c6c985cf03ea095c38a87190c7a47743b9928f044e1fac1648287068e1a746f58d9080cb001c2d780311b8238f41634057800e364c2e788cd189a1adc61782ff1c2901560038d930b5e082c2f98057047e015461e865102a2019461b415198560e1c1be8d070ba2309c3308c45055a387a032c0071b26015c11f8055187a19442c485b308060194613828b0b9e177c62683df0fc1019611f805700aa30f432880070be616bc1f086cf0d9a483c3308c4508be2cd202ac23f000e07d42f9838706ea0a046c9843f02a2174c1ee863f0c8601546508dbb1aae34c42c4806480ab054400381f50be60e1c1ba828107ba18fc3218d930b9e174c11f85b300aa118464a8cb7195201b42c485df0fc218f48ee841d24fa329202ac0071b2605442e785d303ea17cc1c38375050208fc466805507c214141be86cb0706082c1ee863f0cce0c7406580c3200a025404f8d250d22063c37f8353066d0c761be83750a0a13f420e855107920c74092896c87933b7c1e8899a863b0df41c1833f1ab6349c6b78ced09860c745e44151800e07d42f9838706ea0a0411f81510cc210241ee83c91669102621f84091b8510fe2098006881308fc2f9866102a2001c0fa838706ea0a0459a80070826118c65083dd80de049c90f423f800e015c6c985b30bba30942e385cd047e107c14543c988c2117c658428b986e30ac6228c270bd2117c14787f72209036628284fd1b4d015e2f9805705160362163cc75190a1adc633428b800e364c1458c251db90a2e0038d930bc2021421540d980ae021400381f504ae364c06c8dd9047e10ac2e385c90b9a0a2c1638ceb1ab6355c6b7845f0986301a163cd311a6a117c7438c068517370c7068ddb04e7130c5a0423f8caa191c6af85c71acd036602b850509fa1544328800703ea03645a28b3508d211c459680cb12e9036600385f3051607d205bce3d0975015e11f80071b26015c2e9840f0b6609cc06c86510b12177c5a287e123ba02dc09184711aae441469340b781b21944003823f03ea17cc1c38375016e0a0206cc00703ea17cc1c38375050208fc20d80d91abd09ce00381f50be60e1c1ba828109ce4014065823f1b26015c2e9840f0836141427e86cb0aaa31b437e83c502420b1c3288272858f357c32a8974847f001c6c980570ba6106c2f985b303ea143c27e86430c6a08fc2a284e7200a10ec22a80cb01ee379c2c485df0fca1edc0908484847f001c20d85f3119a0df436582c707e6199c11f84ee858f190c0038d9300ae173c2e9840f083617cc0fa8257119a0dd43658383200a12bc258830b0cce1bfc1e2812104e636ec6af8d391bea0b241ef876e84e7001c1398d27198234c2139c00703ea095c13987e50ee60b246f9428b870e0dd414041518ca2191c6f64057800e106c2f981f5070e0dd4140866100ae03660918655016f001c0fa8975166a032c8028b2d09ce11a45a24057800e106c2078d571ace357c03085891d75001e05b932d000e02dc612805701b219442c481511aa634b402f87a108120a1c6d18da882a3001c02b80b7184a03643288e0f230a1f8c1398d271bfe362a06ccda11abe34e401b85930882048c39791e0800f02dc6128057000e36946f480370b1a036469e8d63020716ec09186571bdd0366003820b0d9a1b3c05b83e301b237f42e885850b5a380402b8da5006e30946f48aef01a60a1c6b18cad0246195c02d808b0e2e1c648c287732536054416386af1bae33541e2800d1c16073c95540d9800e02dc06c932d1a7903660038da5016e30946f4858d00ae017c2048d62800f040c05b8c2507c6015c60b86cd041625ec2d482770d2a4d6468385d1000e110c63a8c7d18c6317c2c680d8800f082c05b85a9184a001c34f8da0820702dc60b838706fa082c0818da50eba16a43138d071aa60ab41458d2c820702dc61283e300ae305c366820b006e040c6f485a904ee1a549ac87a91a0e357c2d985d11a7237b4104c28f0229040e02b8037016e305c2c691d10f2e461431e87e3020609dc3e886431965040e05b8057020634f42dd805f04660c3c34c87710019040e05b820b1a0e16b435440b780ae02142138057000e366401b8c170416168c1e48dbf0b2611048f0879b0fda) (ReplayFast.packedGroup 6 0x19d4171405780ae0b74292821485cb0b3c1a983bf06690b7602b857707c600ac01080190b02058c16e8f5b05ca063479d8447074a0f5c35183bf1ee6132c476886102de21fa172c2dd005600640b1802705ca0e041c4884f0cea21a4297838310ad0e260fe83890a5e19d44954389918a006401389090707035c05f8e7887030f847ab857d0ade14a429386231ed6110433a891085cb0f847ab857d0ade217c0fe89210a52149c311890508823daa16ec2dd02960854294867510d10b7642f81eb10f9015e02b914d05ca0b742aa821485cb0f846d983e702be12dc6f1849b10fa07c449042dd80ae45341b9837b05ba0b940e783d509da2202172c3e11b660dcc1c083e70616338425f8359094a23e40f7887c85bb015c8a683730dc60f846d983e705ba338425f84a5124a0b8e33b88dc85bb00ac00c82c589d605a202bc38306ea001c162805705ba0b8c0038d2307c236d41f38ce3097e0e22171c0071a46073c6ca82e305c90b7618681cf0611059e34b892880af015c24a802b00320f846da84a502c6338a02bc00706ea0e0c015801900ae059c46e81630619015e1f08db5000e348c020859707ce12fc25082dd1da2015a250c02b00320582172c5770b021a8c6e888e082cf001c691802b00320b74172816719c50b161f08db507ce12dc6f2849b1bca057c1628920893f44c48ad449788d223da1fec3e507c24f020afc3fd0aae1be41f183e1084a057c04f8447912a07ec426415f87fa155c37c815e887f07b443d43fd87fa15bc2bb85e48813102448685fd119110262fb85f911710ac6158907287bf0f048f6409184be024210acd1f04290f7612e8ea28793249433c88e68713129417288dc86fb241c49385f712510d1e29393c4863b44c431843158a9a152c8a642c987460f5a163c67512090b1626e891c8107010c04142b1a106132c7cc42098b1a00dc8f0920104110a2e19384a084ef17ac2f782b084e715a42b9861e847f2c1c0a589d68413016c7ec41f58fb2325a0a8c5a50dba490208ac1ef03f626e206cc595136d02de2928550810f32e463440658b1e096a02bc041265101562948d54800f001c02b841d016e1a9c27e8505000e021c05b811500aa0fcc0324055800e364c2e786cb166e175c02a838706fa0ab457d87b916f501960038d93016e173c2ea80650bba0154466815104ee19943ec80d882a336fc22f8dfc822b2cc41f98b2908d2154459f40b780ca02dc6bc80651a4202de0438057000e16bc27e850b07b602da043c0650bba015c00381f51b2616bc1f086cf0d9a104c802841d010e483c2eb8d9f0e5a2cec59a8b41022a117c26c8db6822b370c70684c31bb5021e00390050b5e015c20e841300ca17746c981f5070e0df40438d9f055a176c39686cb166a2c043178ddb23161aec7044087800e401402b841d00ca01546c981f50b9e021c6eb8d5b1bc2184c32b86971681021e00385af00ae104c6c985cf200a019402a81f5010e054408a90331c7a3a22043c0070b5e4014032805503ea1b343658689010d054600385af00ae104c802806500aa07d436686cb093e1a240a84115999a331466a811519bd05466e38e011ad6384c08ac6130cae09ca043c6bb1c0235ac30986571675019602b8055000e16bc20f8de912f631d40328e3d1289019602b8007083e357c20e8dd3087e36ec6c98d8100ca34e42eb86b91be9019696387371bea173c6f6405780aa001c2d7805700ca38f408a80871bb2001c6c985b31b7e36ec666897b0b8e17340198c6f1aae370c1048d30810f045400385af00ca38f446682ff00ae01546c985b303ea095c1f086cf0d9a05446df8dc7199a25ec2c5803318de0c746ab86570206366c69887e50fce483c3b9833d1b860b14a058087050e3284679832b2755054610580070b5e341c0328ce9000e364c4668115041616bc18e850507c213f4367850f071219bc03282ff00ae01542d9805f047e022c19e87e7081e37ea08ac007119a019417f8057186e312461286691879019602b80071b2616bc1f086cf0a1e0e24282837d09fa0e0c1058065186e30bc683866f0ba2309c19b8c4d062a2bda032c057000e364c03285cd0bb236aa032c31d00ae001c0fa82571b2601946ec8dbb1aae34c42e3805f1ada370a032c31d00ae01540038d930b6605444bd806518de355c6bd8d310062045435b828f1b96173c6e140658bba0c740038d930b6607d412b85af07c21b3c28783890a0a13f4105866f0ba2367c16380650516353c6c482091a510a2e6bf805f0d6e35bc2a38e0c82a3001c0fa82571b2636fc6b18d851a7a17446de805f0a8e37f202bc403000e364c02b85cd085605440038d9300ae175c36783e10d9a16bc90785cd05920d1c1458e0d0d6e3622145c3471b3e0c74003845f0516072459a9033095e37041e38660868f01546f48ded12f6403c63a42c9800e16bc71e88cd05fe054436783e10d9a015c9078d930b9a0b2402a8de91bda33444bd81ab1efe31d2164c151000e364c02b85d70d9e0f8436685af241e386c145c06100aa403c75d858b1911054620186cf000e0f8436685af00ae483c6c985d70b9a01540fa8c41185630f46228c4d12f6367c22f8c19023a054430990051c2e10aa0a8c1311359015e0038d9300ae054461586570c9e30f42e38c4482a3015c3218055000e)) (q (ReplayFast.packedGroup 6 0x17a61678355061516de04f813087970e3c1e545ad8cf234ea22dc59f23150c5e22d845f0f12206c37440bb8496465c1559153017609ea13ac3ab0dc509be137827507150c4e18b8313209d025e04e80970059165e23d91fb26c50026054804b001105ae2e791870bd605aa2cac5eb0ba20ff22c9c5270aa916160c3818905b903962e787970c7a03942bd91ba8b03013c1e384010b561b9a19dc5ed015a10e2004c009067515f60048ce68aef00242db44bd801212f2075c00901d5061600481848adf00249ac428380120a0a2b3c0092335125e004860a887f0024341440980124c12126c009049905ae004816a87fb00242c2402d801200b21f5d35707d50f961f28f0d08c243821f2c45f08c63c0a1f1c10b20190f8603287e3234e40921eac51b1a8d0c7618e880886fb45840d9437b8b3a0dea192c007064a341463182651ac50dee32f861c82bf057c4fa4347800e3412192c007068e0c9468b434784be097463c432584c2316a18ac3150c5e18a45cd4315972218ac60342e184ba0b8216ec009018a332a163cf2d1c52066471d4285847e276c1a589d6847f0d341a78b028463052411f421b937207bc4ed40bb801216a405d40e78012039c0054215802a495a0e6c1dd064a07520b3c167088a110474d41679d46110c866415f83e207f44dd40f58d2e34aa004c00901ea080c4554009801223ec47b80f5115615dc2c086a30d2e125c23782dd11fe0ff437f40f58d2a086a02bc6750a3634ea004c009050900ae1d081e4804f3bbc62b909a80430f048b840198c521e42004c2150afa15bc1f1815f00ae1be437b854d0a96006430e8347081200248a68dbf1bfa117c0e640198032015c37b815f09da139c370866e80330e940af80570a96153437b86f90afa15bc33480cb0c36008418a837b00320f42010c3870b25006602b83cd0df21bdc2be856f02be15342a586690196186c10a83e307c200642c79171244e0c547848231084d00660af80570042009c2a580fb025e07441e686f90dee15f42b7854d0cd2032c30d83a50aee00ac00c85810d4606342d680f50b2a0d4c99e822521fe0cfa07ac5770b021a8c0108027042a03ec2be856f0c3600341be856701ea1aa43168e0d229903d648d83e510f5015e0af802b0042009c02b80f5074a498c1eb80fb07b20efc09781d10316165a07ac1670a5214942b785810d1208541f185270afa00641f080270c46035c331840921da3abc88f90d92246117c22182c71235015e0b38527004e006406885290a4a15bc2c08689042a13dc2be80f50c46015c331871c81eb15dc0108581004e0e9493183d701ea0efc90e86a5107a20d434c82dc80af08542be856f0c46198c20480572245059e1ea85950056059c01081950aee160435191370bd10f560af816700aa0e9c1df83d506a6139c64543e7877e4eba0b3c167123621ec48a83e582be458c48981eb09d2216a0b3c43f0aee16040b386a30792165416e43c986ae4aea16ec21507c644a422f90f282cf10fc0af8727042a10fc0af84d50afa15dc2b7802b004200641f2858107c2009c07d9263203e198c1ec8623071a0e8c2f9834108a205841f3868b0d4602d434f82dd0a3a07943a1881502ce0f247b7416796f6059a34fc3a302be135434f82dd924a247416e938c8cdf19bc42f47278e4e085409784210cc91c9e370884903da2092370c1eb03f2209a354c21507c621ca21fc6950dc215f42b7802b00420064013818d087e186c2cb80d708123abc0f18f6a8b2f15dc2c086a3074a498c1eb83bf0d5110fe2d6815f0afa15bc1f283e1068e114430e80cb0b2e11cc21f47238196114238ec5770b021a8c2be856f0c3a0d1c204800d18ba1652370c15f0dc2073c1ec46e182be00ac00c84e702c51aa62ca85e9804215dc8cf802701f608541f1912921e63f54793883720c5111e8b091c2842b0854455815f09da111c2f482150d2a22aa2f4c215115617a43a683fd068e196c2bb857d0c82407c1d1802b003205841f388a7114622cc8b1886c87cf15bc2c0868b07cd1a7e0a5866f90c221a48b188488bd317a43a68215115619bc37c815f09aa15f42bb856f0032009c320901f24c60f641d180d70c460d04333869f084204c234fc021004e03cc90e883f108a4e3c41945e98e9a0854455866f0df215f42bb83a70bd11a56276815e8cdf0854455815f09da111a334c021001645341ba8387000e09ea2ffc4431d4909061d282408beb0d5c9a04215842a11a40f8887a842b08540f8887685f70e8c17d45e9a03e1902020c58d00821f0a10ac74d07ca0f841fe82150f06114c68f81f1016a15142be85770c8222049cf888510fa21bc61d8c708b5f320c89e42158e9a196c2f983fd042a07c444242158a8a2dec0f88723042a20241ec835722623e1c43845ad910607ac43343c985ba0f22204c409125e232c2fd89108b2f20944138577005600842c086a3107e063434b817119fa3f5467f83150df5165634c88ec8b27001c13e424187be09049a0458f800e0e1c1ba827c8acf233c2fb88d48abf0b3c3b34549813e04ba1f3c3e107ce151e29584be892f125c479450b8a3a129633c914a89430eb430886e087fb14bc1fe43118622206a1c4c6f50c224ec2133c2470572099a1c1c6f50f290bee1a982fa87031a5c19ad15f03650b8e04f81dc85bb) (q (ReplayFast.packedGroup 6 0x1fde0f68aba8bd30ea42f447f583fe25c23f8d16122851fb634c8b5a8fd71b348d847e591122b423e8c14300591ee634c8bc88f371e6c3d5c97103da272a3d4d33503191e6e0fc89708f1b108c2ea836a894f0fa42534783901649923aec75d0dad1dd634c8aac89c7138c33a86c9212501362b7804c8ee742bc8b08f8687ef0fdc94c477186a620ea3b7c0a903aa170c021802c8ed3091c105475f8d2e0d34362412b8dee04aa2a9c5290dee154a3a1c7890e851d7633986d90be6128a3a6c6f918611d0e40d92b48e6f1e343d5472f84da0bba026c24b06de0b5413e9153009a00b22d8c5290dcd145628a91211f0d02ee06585b0802f005c05d4583802e160a2bfc0170afd002600b8008812f005c04b4585802e16122cac0170b2905ae00b816a85bb005c16e457d802e15f21fac01707e915be00b856e8507005c1414567802e159a24bc017092d10fe00b843e8813005c20443fd802e1fd2137c01707f900b600b802c844709bc11146a980d24a5a183c99503de2552105c3bb227d070e27480b6802f0c1c435801703da20aa00bc86b0d52005c0e188b1074a082c3ba86f91096155c27488a122c62292396c4611e450a76071824705391ca60bc8727901244c49a5471da0764c9a352c52f0dcd1a7e33285eb0ccd1a3e34b92b509be3192346c5cb0cdf01fc2064207888608a493c82068cdb174c15492448cd30bcc33640b98dba02e231dc30106bd18e628a8677100245e2311c2ff0bcd185625883c68b5b0484047432386560c8c0a14583818610242b38b4a8aff077c204882e8af323342294571828a079208ac21b03d6045452d40bb8786092c15582370d960eb405d840903be2f3a05dc3ad0d960f0c125882f236202ea268c53b09a109be003826e8a17053c285433186ee0cc2238c0b508e112ce1d293d4889714bc30a43eb8a86350a075c37901d50cee225833a85270a6414943d78786311a1dac53b1a6d0e1e1d0890085df001c1774321876a0c82075c38701d508361df8192838708341d681c286eb032c31d431d863a453a189c4b31e460a34830420f8d96312a105c57f0ae2083c105827b010233e201cc0391ae24762106c20d060f224c0f7886a842313b42ab420d841a1bdc354420d874e0f5c45691370afe15e431c83bf0b06222c448862b0d4a411a0e1c61119f1062e28e814f0b5900a623083ea804b02dc2928f7c803f202c9db40178b06005c1df85790d4a0dd401283c1075e083400f802903860d640c5821110d6150c445884b0d3205bc7c9828d051e4de2108c86b10961a640b78fa08387160c00b83bf0af21a941ba802506da08441058309060e19a42bc8571041a1a64837831306923e8442581c321160f642f286f50c4621aa334c20b002e0db40128211060e0c241e0886b1116221c15c88ad26e6188e2b885830d12057445a4375802e0efc44840418cb23fda012c017077e224401280170782222c4358887111a150c1cf8040804b009443542e986861e143bb82e8804b005c1e0802511150ba60a482e8804b0dd400b83c1077e0ebc31185830af21a942bf801f004a190407d866911d223ac31780e30d2e3c82334c2cd18a622ec30588c08c47235c46c88df0c1718bc071937a86eb150c00b83bf075e206c1ba88d70d321bc431788d886eb005c1df83af06ea182c31181eb10a1188e3bf881b0a861a6437883210c5e2162305c017077e182c40d8543002e0ebc7c0460b8ae2160c47880550dee4ea434743758a8607c4461837511dd12ce313802705220a3c773444f872e208a1bac3970083091c41140178c46005c2b885830d961a2c443837507ae113c37d864300821b2c33740418d9615fc106820b1a3a35146b5825d04be32047008cbd06f610ec2268df11b5a16ec020444f8c460dd41eb8887002e15c42c186230d961a2c28784fd0afe1be430e868d0cd212cc496844f07e619543058d6a8d1b15c42c186cb0d16141427e8e010d1a182a259c5710b061b2c345820b0bf21a7c68e825f1ad5005e311837507a2005c2bc85710bca188c1a9871c802f188c00b87d906ea1b2c2bc85830422082c35288910d321c746fa8309060e1ca42598d7c8e3b22442c185790d4a1a641ac884b1c321be40fe88a8802f188c1ba821104161c74184830d06b2188c36583750a0a005c01483d70df61a440b1471d8c460dd41eb85050d9615c42c186890d221bea311c623041e08441d3838b000617cc0dd86a88dd3080462c46db9d1e078c7a546698cd224b42fd890e8cd317f42fc890a8c4719a431186db074619bc2b8858304161a2c443909d04be412236dc3d70c4719a443588b1110e07c42fc88a90df222b2305c6230cee182a354c8a903e221aa334c00322aa0e8c33483cf0d5119a61d1838d0fe2223433483d906ae22c444885230db620248988f8f11391b86803906904ba3a52354c6a907b215fc2b8820d041e160c44688b10d1619dc829906d2182187432d82ad218a0a3c44546a98af208342c18211111a0d1444886a3066d1a7e471867712591a5634a869f033e06ac798469f8d2a38ac0cc8e3e8d2b06bc0db81a31c451a0e29392468cdf2234334c6771161188e47286791245182e33a88da8bdb172c98d4105820a343c6854479934625e44bf85f7130111c600185f31f09034623c847115a9006e00d801101a1) (ReplayFast.packedGroup 6 0x1e6c95d834107ce13641f38697195513261de8890893f03fc308888f0a7e0f9c36389711262250449b83bd086218bc26440ff81fe492c49f40ff91ba03fc2d28827093e1b1e23689de893f1a5c9178809093e250233fc53b0d2e1f149b24611929207b44e840ff81fe180649f81ed13890f9e4e481ed128503fe21f86f701fe498c07c83e7111510fe9158946870724cc0f689b88487045412189e50df20f641a0855709aa0e0c21f8a33138a28dc34b8487a64e206c40e880b0e1a1b1c2ee92650ccd10fe4f2811504860e0c29f86f907b20d042ab843f0e9a498c1d783bf0c22147c24389c7139610c41d0873709ce2722243c4d509ce184429f88e1090e458c41f80e3147110fe4f2811504860e0c37c855709ce1be42ab843f0746407c33f8421119e14664788130890f290c8e48a1e887f228c50b8a4d13f21dc45244383911e4ebc1df83831466121c4e24383a75e0efc1d781bb0c02015437c83d9087e0e0c1af443f8a7e0f641af843f0bc2199431389df0862278c4f084c98a321a5c81744678992119a3b8c50b25823da2397c5290dee1552121c11513ca090c41a453f8a7614fc51d4611948229344e88a070c16288a243ca3113f6182c50c42439132090c51a8a4b139e294451f853b077a147c21883a122c64ad438e8a47103619cc33b85250e7a202c3c48a1516f6121c2f988e911d5090e44c83a504860f049a0824b0c2228cc4e28a31146e18a41d085230b5e1c742f9867722fe09f4505872f0ee2063c35389171431184630889d1138e272c9178697093e2022308c5a5074217dc28f82a70b5e2024314913111cd090e1218a33138a28c44fd8a370c160e842918a190e3a1f6433b8a0a848718444e889c7137a0e8429f82428c2321ec2a1913d1036202c444846b0c21226646486f7275e03e41df888b1496273c51f8a050c162882445c6a710f644a434b88e2907f20fc0d39133191920fe8b18a1c906b04544f28835146a27bc4e28a312276206c40f880b0ed60a744fd88c9228a28da41ac0ff106a292c4e7888b14a120d641f889911da27cc5268835073e23ce28f85ae91db222c2d2c46b148103fe46481bb00aa1bdc13985a50c3e15ec35180f911da292c4e780ff147e281434b862f01c63ac479088f190ea23be05480fa91db21ec894869708d628ea473c9c7264e28ea445c3bd264e111c40d888b13ed228e45183bd11da267c47348ed93e6290c9b68a1089571224255473789121cda223c447256923ae27384ba91d30ea40a2815703ca02d40988051a40e0142465c8cb1011239e28f91c322f227b2472c1ef1395238e34c8a1e91c327f44ff878b140123562a188d491bf1ccc8e148a3914626ea465c539277d205e95a8817119523764a3846d147d236e31585ae91b314643a148d783de274246ac62f01c6082a41fc46b138d0c6618c83ea90030514875428b8232092c1e083a505161b7c400885d07ae18d441f48cf884204ba33ec5250975125e33e84968e8712243a147618ec24ad2465c4d91845232637b91368c2f0eb430b859f0dcd2316513814f1411230ea12842c817b02f405f893490f718ac43d48c19382053c3ec89be8483090491348bd82e605c455348bb8292052c5d448af834e05cc45748b996fe18c45ea48b58096328a459ca8f057e29aa458c71b14a922be3509342915b069c38d8a809157194c00648a994f617f457448938c6a224a452c4691149229e07680ef0059181e0038606914b11d456a43ef825a04bc02180d68517092c8d5882f07de001c14541fd83fa07c44de4611947e29041d0824289431bd41d384a10c220a0445b827c914727444df936d139122861e7838a8cff19fc333489f8402257a44ec3bb18fd226e1bc81928d3f2b2c2378ac28cff19fc34f48998bee17ec4fc48978bee17ec53e489593c2053c4eb48938bc21992448c3bb137922363148a86853b0ae414e42238b52088a10ec60d04391176037845c90fb4d0412583c1105e0e9443e43178a7e0c5a3e1c58d0f850c0e2c783028463065c118488b901648ba444ca07245e2812443c14b174522164d6862b130919063158be28c0f092c30341198006046441744f589ea1902189c1f721f1009e18980269107093413d44f5849e13d236fc3bf0fd5181e11b804d01ce0e2a16bc6df0c0e344a08cc5f30231013616b82390099220633c8ade90ff038452f487d85de09ea43dc62913f921de2ce893890e713dc93a4871885610942d091e290df0d7c1e8486d8092011425c486181ba2182435cb63050121a612583a5252645fa433c5691a19218606f8b9490bf26ac13f469f8cca1a7c320485b81ba03844e343ef850216a413d42c389f20b0a10ec21d0bc60fba42cc5d50b9210aa42bc15710612146024805303a9051e0a3894302922642427c42b084a16842004051850209fc028824c909b49345d3867517450d261a48b0e8853085c4668428895719d425545e7919a179c25b484b9f0e2eea424d27320d52116237895685ff064c30886f509420de413e83d905fe22f241fc56f0b1d20f67c38699068a40e2145c28b0fd60a0c1564837804604e47f24835949618a451d483387e6139c212482b8d322ef23fbc69917a11fd63fa87f712e120a634c8b12904f25c4412c1ed14c5208e2b69346903301c40ca48018036487a3fdd1612275)))) (q (q (ReplayFast.packedGroup 6 0x1cda00fc01f103512a6442862f0c522622253c739101110be0a7881b0e7a1ef429a8c71095210bc05a92e486230b341a2871282fb145c0be4253828a205a105c533041620748c184a70d421514353910704a611a427f8cb5091215e418844a784062a92188c2031571094e1018ab68417080c68a41fd83c63a9a0bec17d197105661018ac0813b056404e81dc835302cc448417d9a3605f41ac83a303e2455c24083770ece0e8452c877314c105f61ac83a303e24e7c0fe88550a6605f41da915709021a5c38d8377103a1d9c8c18adf09ae2b5a0bec1f106b233d40d488a302fa29a20d4c4d509c2027c3c9417da73e07f4123885506b207c40be820b15ba0e741dd871b062206a20bec565273e2154244853303fa03f41ac81f104162ac41ce8697115a0eec40d881d0e7a460c27f9365192605b40be84a70a860514129881684174e7c0fe88550a660ae4123862b0f2a082a451c1f114fa0ed453d846f14e5090e059824301de0b749a9802c8ecf05740c8c2690e421d9a0bdc17b0321129e1ac84a6913b2fcc0bd8bc291372acc0d38ae49133424c55c4857a5c64acc2e6842a89474c6c213448f891e215a21bc8c3085a17942cf859d094502ce12880ed086e0314059489184fe04bc09880ef05b918de89586368d5747bc639464d87e6108a324d1a52635028688c90e709963f1a039c073014115e62bc86fe81d74cb407582ae8ba31aac2e886490c9a43d22e8d0fd0ca643da075c2ab22da45ac2e880ea9113092c1d493ec893f270c4e4872913a1126624f849890ab07c45314243825e04b404982dc8133026412148458012076a41ac62f0c562b5214fc6311036207c410876b0e960a7a415c0e301ba26ba400c0cb0b6d1fde09691ff02610e7e2fc839f11b51f160a28830856b1f1415d82b514f51f1655f82b914dd0346068884512b91ec60fe81f114fd07f60fe87b10f8a07c41ac83a309022a048ab837707421dcc7c38a8910360574405934906151ec60fe87c50f6207c454847b1876a1ec23e8c1f1040225323d8c1f10f611f160f8820315051ec6547846f150d1e761d586328f3715d446946418c5e19023cac0db0a91142634b882a89af145c24484d709ff0c5c26644bf8a560c6c1f984ff0a12200425f47818d2e1fda380c043248515e61d586850e021e521bac80b0eb9064635081a71cd6064216fc0cb0c2615e41ba426b8a460e5c05f826b2386202440987850e220b7a267c6770d8a1ff43ff87b11016133a1dcc3b9254d09ae2fe80bf04d6470a3bfc09903961f4233dc24711a90ace8a1867b029e0aca3bbc18718691d962138cfb27bd1d0e1b793988e43005400881948b07396c0d58f5085ff01dc8d7800e8027004c7ee427f81360254016420d841a09fc1d682ff18d1150e0f28145094f027c0e944a183b60c040ea43218b064d4a14dc189030e102213fcc690536083430c80cb04fe45447bc83db02610c662b4916b08690a6e14d8b4485271bd41ec889b0941083610683ab06420a4c3ce86730c1e21543408543157a2fa41de851d094e2fba14fc3bd048e18bc071872106320a7a2a1c293064208341d5879d0ce6183c42a83b103de2b6c570851d094f14ec26c8489256a1d0c40d842f0f7a129c66b43b58dea4dc2190c29318d2083437a93710f3602f2134c85303a508ae1cb8247076908365788b09064214b410682930c8631a41e286f5074e0f643408193203e4ec42408341075e2c542f980fd15fe1a641668397048e22743c2881b0efe29945958765063e150c05f8269045633bc378460990ea035c2b386088b4b03b49e3453f8d5e3fea1a1c2d502aa4b32190c20d052631a437a83a707b21a040c9901f09020d041d78b0906422e345be8b97017e0b3429f4321848e0e5c58a82cd0f0a1ddc2d28b3885d307bc54f418b8762062a106c15f041a0a4c64b8681074e1bd4190852d0dc619cc3e280bd072e0b341db901f106a091c17443218d020e9c37a87c5076e02f41cb8343059a407c34c8835048e1e1419087770b4a2b6a106c293192e1a0405e8889052608345154705856a2bfa1ffc2dd07fd0a4e1498b4486430b343c08320889f1724110429398d20a4c1d39219068220fc240939f162a222c5328c21167d0a4e5788aff18d220fc22783590aca0e9c1e883af057218ac1238b1514ca1a64382839d0a860a4a227c83f18d20e9c2408af115fe091c5328b09162a150c227488b96120b3458a4849813e13ac0ee429b965611ac59942938416207c3b5829b05262124837488983d62aba42dc85b036a0684721485b9cba067c7d4483f8f3627923e2c7c5142520d60f58a8c8f8b07ac54f479b83d629923c1d1e31fed1cfe1e280868e6f13ac1f992988e27142c38985a487ff114c22a83ff086e00b22a0c53d0a823012384d2d3067d1b1e3b187091919184634b90390e350ed631783b48c03159c0ea45a5873230a229fc39918e219e439f43e798e24b04285439ba78646da121c0930059054e0a98159005902f64f28115048602f20b5c783103503fe1a2839a817b180436380ff0f361be44988941017a1d3493183bf126e182c49d40bd92620ef405e879b088e24d205ec0ff0df20f9c2928611111e0e9c8ea80f701aa02f436389711282126449b86970c5e39dc0b58e74893f216c4fe80df13790f9e30080ff093e) (ReplayFast.packedGroup 6 0x5140f280b512e50c860f78aa2816f02dc39481ef153502de1d8853b0c0d013600b804d016e07bc53b40b7876226c40f78a7c809b1bd439b846f09d202dc29883b103de2b94568914f101244c47c786ef0c622ab43138a8b0686092c1e19197055a169407788a7009a0c82237c1ef15ca2b648a788130e2211bc6384737876226c40f78a688e3714ec07a83b1136207bc56f46f58e8214ec07a935d0e6d005e38d86f5002e1dbe0f78a568c2307bc550443789aa184200bc017057707bc5314017803e0d2c106843709d2098c1d8869707964ad440e870d0ec20aec04f86910aae04bc09885010a0e031c00b81ef0edd005e00f820d09d214a4453801702aa1a9c25d86730dba22ac361476f950e11ac542476183de299a3a0c1ef15c510de00f83ad041a14a4276809f04c604bc0988581086d1cde0f78adc8deb1ccc39b86f5003e083429484e9016e155c28085030e770fcc18d86dd096d1cde37a801f041a13a429485510a02027c09781310152182237ac1ef14ee14ec37a471b803e08348ea924f257a14c4274871b0e6707bc536471b83de1bd653b80f514e90c4e1898a9b0cea2a8a189c677110107de37a831303ee42ec35c91168deb19cc3ea81f721f61afc85e46c5803e299234fc69f167a19dc583469f8cea19e4586467f821e3bb2320c7f1036518e600f8b1e85eb0bd413746358c6a419c35f907a8c6b1af435d90648c3329b42238a968c0f2ec45d7878b176917a61a893008b3313649be452f8d2e0ef49be44dd89b247a425543b58e661b5a14ac3450529080600f8b1483e3007c3a0417b891213641ea415989b212aa068cbe1003f346c0bd801f0bd24d041a0939f040205644b880d103e213744a7401f8bd205ec1d28481040205644b880d1074207c43e88951115a007c3b9881b0a5e2564405835922ae05742cc87de81a3346c2f4815902f619fc1da815903e203422f4c15910c5137634b84dd0c710ed637a83b489c319042f443b5876a1382141c24b07861fac141824b07861fac8b882390c0e15bc13e45e9970a18a45c0454390424ad2070c95f01c22a42160c8610581038607080dd15ad14d61af83d889c330c41bc84e0858320ac4c542bd857a0b04575453380e2063228bc149029e2782251c36f1a3111a64628149110d0a4e30c8c90841f01c4097420390161cf41d08b7b03ca17cc05a8f78839b20d43628a8e82b307c40bd809f02b207349cf84a3052507361018a5a802f092c1e18017041e03b40778567039905660f8815902f6027c149c8a50262032c34f420b82da18020acc1f102f6082c0ac8d4b013e04bc09880c3019602d41498517001e18d41d084690a66455c1ac8855075e1d842a1453395261dcc54d4469813e04bc09884eb05c60d6452b420b873205ec04f812f0262030c06580b50526145c007863501f6453c00e88130e2231c40f28a61028a13ac3b7415984060a4c28b84690f6214d40ac885509ba1c6c40d880b0bd2226418784eb041511a60bd809f0262032c234812e852705ec14988010f7511a60bd80c3016a080c04f8737001e14cc39d9131117211a44254737816a080c04f817b053614cc39d9131117211a43b845338732145c63881e50e6e051429947ff8d2e20a22f4c17b040607c40ac8aa5229e22643ef853502ba19cc2f447bb84062adc2348ab48ee32e0438d8bde8e6f2f742348bd68c6b2b342348ad68947152404f8131018e092c06583a51a96407c39b86350cba196c13e88cd09451cde1e0824b004210d497185e10e6d1806275860081eb136407a43ff8a560ffa159c39905651d9e68d883e8957146c25547398a7622ba026c2370099151629d93bc8a83031c44445378a6e150228ac7b116ed0b5e36582d689c30eb4621447583be20da225c09f09d60fcc21bc4250bda10b20bec09f09d60fcc21b417b83e205ec100894a82f732e40bd817d0896027c275854902620b8c1ab847514ad112e65c844b0d02223c270444b99ea112c2a286fb1972317439c847594d2145452c444b94ce05ec65c83a708ea027c275844b07e61d9646185e5085911d623a8a5c8e7305f452b417b83e205ea389c3711fcd05ee0bd8a528d8b20d4446417b840207c40bd894a8cff07c444f43dd87ba326413089a487bb40b41ee907c8a5f07c4100894e8a3321140ee42e3813e211417144e1813e14642a4417b83e213840bd442f80f2215a0bdc1f1197214bc0bd817d085e19fc9b68a608cff2b7c3b88ae48a5f32e41d3848102fa19fc0f88a610cf21b14297467f83e2295a0bdccb902fa05ec217867f03e2298233fc1f114c60f9c237c0b50b6d10be28b839d08de10bc0f88a9a88df07c454e442f83e22a8c389880f10261efc38884ab03c61dcc54983570a8605b433f417b997205f41d3842f0d02223c240817b03e22b1c2378ac482f72e7c54b8ba902f62eaa217c1f10e7232e41d38517090210ba237c50b0f7644c4458442f885e2b742378ace885f10bc65c46c586222962217c679085e14be41e8aac885f19e41d383110912142c55387bd0a5e1a5c21787ff0d8a45d4456473982fa07c4550846f15311cde3b286608e2742bc551457986da30b2162d2d5067d074e0ed82c503a50d0e0c383428acb0ad44594535840607c454a426b8baa4c6a123c24704d514ce27581d4803f007c38d44d7813e)) (q (ReplayFast.packedGroup 6 0xd261a783488ff30c3416783608f73130c2628fc48f4307ec0f58abe8edf42842218e948ebf22f40b78ac68d432fe43508bc48e83104403f929884a7094c604462b8c5618a45c44739962e2c642358b2089f713ec92f46f189f64e0a30cc44508823a722a2c1eb0179094e0f786190d5e2b7424484d90a3a0ec429d8697256a20748c18545099a05b420184ed013e10940ea83e904a51abe0fd89e68c33083430c87291109194e26f938c8c6f0e842918677076909d629482748bf74254328908c8ab3214c0ee45478aae48f42a844a7894e451229ac6af0a1b195c84b44cf8caa426223cc6970f710b26164853488e311ac5944465809e04c2214c46b17150e1634b85451cd6456a1b9c4890e710c6e3a0820d0edd074e29d869709be133a0c4c6770cea2d5204bc02d012e06240e9431183da1b120e5c31b0a061a420d8c4df0ebd05862b487f88233072c9644101a34218da079c89714e217e456640e791522b2a066c4790376218c3b785fb110d01e60b88173156100f60d881df00f2229c077803d0016012c16e80bd031a473203cc37307820f4400185f303620e141b980f3023220bc13e845d116e039c03b8079019a0bf48e68382819b20bc06680030be60e141b9827d03be14341438b79119a08940b085470b0e040411888948203000c65f8cc3199e307432987a081e7078407981b1000617cc1b98d090ab206ec1738101000617cc232847885cf1be480f41758016039c1c28373000617cc13e817483630dcc1e083d103be0d641ab81b1114e03bc005804f03be078404b87212532180427686f1016e0804188871a8363000c2f981df03c20e141b980db036200b403d82e704fa490c080896127c211c463042e786ae0d641a081df03c2025c10f8429023213b417388a5104d1f260f38f9e8d931b2436946139e8e06ac72945f59cae067c7d045838b0606d40d68e2c85cf092c1d282e7041a471461f42e785ce1ba43e442e784960e94309868104fa17a410982e70faa4e7c2ac42e7874219dc8a7880f0ef20b9c3f285f50ab122c634b882681c722340718898915f118423e48ad83fe18e2455c6550c9e195c88448a5816e4b6410048a38d8a1bd405b889f91a208023bfc1c50efd222e99b87cd8f9a139229cc3ab0dc619cc29c84ed017914e681e85390f0f07ac56a45398a3a052c0f58ae3159614e42188786803f007c4454705803e1c12106c01f041902f600f80bc8b2f007c2cb4029803e00a2116c01f0459227600f8bb280c7007c0314899803e2732448c01f1519223600f8a029113007c5ce447d803e11f2443c01f1369221600f8c149103007c6004863803e2682272c01f09c9121600f84848907007c2414861803e2df242bc01f1741215600f8bbe9097007c5e94845803e291241fc01f179920f600f8be8906f007c5cb4835803e3032415c01f16dd20a600f8ae0902f007c5ff4811803e2fba3f8c01f18211fae00f8ac88fcb007c55747d5803e2a7a3e8c01f15791f2600f895a8f77007c5fa47b1803e2f623d7c01f16ad1e2e00f8bac8f13007c5094773803e2eda3b8c01f149d1dbe00f897c8e93007c5ae4741803e2dca39bc01f14f11cce00f8b608e4f007c5b54723803e279238dc01f167d1c3e00f8afe8e1b007c57846f5803e2d1a378c01f16711bbe00f8b2a8dc3007c5a2447b803e11ea36bc01f18051b5600f8bca8d87007c599465f803e2e62317c01f1705186600f8c0a8c23007c51e4607803e2b4a2f4c01f15cd169629284e90ace17a22ccc15d0d0a12ea2b8c07f00e2109a268c99309a1150e00f80bd03f607ac5128ab508d62afa268c1471ee111be273900488cf02a40938c388797007c0fd80bc872b07ec10543918e92460c26842bfa2064ba4883420b95822fcc1de820b0a850aee2ce933284171f241058bed057628bc0b885448577007c1058bed17ea1f2404f84ed0a8a2fb41de853b02da22740ed83550682213434b85988417007c5fa874b077a14ec27386910aae140c5f282bf013e492434b820b170e0aec5ed831b07e60ba632f88c306d50afe0f58a2e8417027c2a480db01de03b410581e885770ef4218853b0c5e1bc440d881f10421c3c3a583950a421e2212fc6e104be098473f4103806e163408140f58a3e14f421886311036207c41087890e1e1d2c1ca40bb8a4602fc8e185fd0862204440987af0e22112482e81e4802f0aec00b801f041a11bc00f82e8802f005c05d82bf07961dba05dc01701760e443b081ef0a7603d453492bd09d229821c8c01701760e3e393914e864301ec9e840bb81760c840f78aa106971bcc10840bb8722095c29186d107624ad440d873d10161f7c5bd81ef0ce60c4c2f9861909d2149434180b50ae217a2026c5270e45005e00b804d01760d2c1c781ef15c90e3e1a5914f101207bc89887e48697007c1a5838f0c860ec434b83cb256a206c40e880b0e1a119c0f78ae726ba1c6a233c6770daa194c36140bb803e0ba400b804d08ce190c37e832107624ad440d880b245e2dec0f785f3152e29b405d8592809b005c02680b7003e11bc0f78ae088df007c1d889b103de2b9a05bc01f1611013600b804d0c2202dc233c1ef15390e5629d83b90c5e038c23340b78e660e4c1d892b51036202c39e82df016e13a429281c30a020c8429186d7072a19cc2f984bb004a) (q (ReplayFast.packedGroup 6 0x299c5a083811691074e5338b3b0c822d220a7c6770cf2303a00cc17b00320f04196814f0e9a074a0a7c357068205ec0d9818900321a4c10f814f0cee4e0426a85570df23ab44fb421f82f60d040c480190d260e5c0a78677043e0d5c1a081b303121f642918239139e0e9c525423983d60a8210fc6f90aae13549c0414f86ae05ec1e093af029d06ce10f817b036606241e093af00321a4c59b915b10361ef4534823903d627a211cc24306862d0c2858b3c843f0f040bd81b3275e22ca0e9d2e922e106ce0c486770c8605ec1e093af00321f6410f832d25d200840e985c90f3605840d941d38c86074a10fc3c102f60f441b893410c864ebc00c92e9055a08e40e9d2950d4615b441185e5036722ac844864b212d06263ec8a5703120d5c3ec81eb13ad06260bd83c1275e006434987d926820f4495d838d06e22c2c45b81d3043e0a245ac81b31036202c15387df16a219cc0c480b30b490a26585869303664a14586424189da16dc04f82e3025d074e3ec817b25762c2c1e09341275e006434981d3043f2a8c5369145101244c48ad8a9883a71f640bd92bb16164d041e093af00321a4c0f58a1703a627b20bdc17b0fb202da107c7af23861e2a0bdc17b00321a4c19a86c483a70df48a2417b841a1bd200cc01902f502660f585e8803300641e093af01320d5c0a7c9e903d629a200cc09906ae1f640a7836703d61f6404c8357029e0d9c1a0801907ae0a8200cc019029e14941e093af0132190c107812d025e1a44273821f0a0214142838277279e090430e40198fb202641ab814f06ce0f049d7834101de006415481d30c860a248b6916b0d16295c29183a1029219dc8bc88bf10260b2c388833f03ca48ec05a86db0caa3d9a0e9c01905521f6404c8357029e0d9c1a082a105ce1d0c0b68a6303a6295a00cc7d901320d5c0a7836706820f5c00c82a196162b8c33b86528033053c29287d901320d5c1b380ef07ae0a2427385510a0a155c1e780ed007a148c1d083c1275e072c10f813122fe09fc07982d50db20e2c40482a122620cfc00c81370292297c3148f64866f4214323908685130e843ec85230be61b6440491310512006458542898742148c2f986d910261c443ec809906ae053c1b3814903ca02d41444019953a006454c428989ce155c37c86910a06140429283c1275e04c48e3886d10d2188210fc4e70aae0f3c34885070a0a14040e585250fb2087c94c812f119a013c054828901ad087e43681270482087c06b420f81de083c19b43d78df2139c2ab436793ae148c1d083410cee0d9c1d38a3b077a453c404913122d244f452586270df2198c33285570be6177426a86c8874f19dc38e43678cee02f429189cb271a26c426a8367069e1f1493743878a5208320bdc09906ae1d9a0a7c17b029e1f6436880990c4a0d5c0b28387074e05247b843a78da218947b8814b074d0e1e0bd87d90da20ce60f5831282f71f6404c835713ae145c4f0817b13c5053e04c8357029e1c8c0a782e183d61b12159c1e1007a0fba10fc25107ad053e04c86f9079e1f64368862506ae0594291834107860a1c07e821f161619dc8bc880f10261de4388904305660e1c0a78c7105963d2c66e8cdb07160b8412e824b09c627da10fc7d90da218941ab81650a460d0410f83390b0b07ac53043a783d62a6a19cc9c9141e45e43fd8a38843f424c4049131043e26e489d89de843f19d4271814b0cae3d2a023c21f24a2011c098433781320d5c3ec939101de1c2204cc09924320dc47f380db07860dbc19c816d074e0f642c283370bfa17a41f5874b10424c9c3f845fd82da1be457483eb0e9620849938c12866f161419b809924320dc47f380db07860dbc19c816d07b217f437c914f10121d141f58a668bfb026490c837107860dbc19c8fe701b60cdc0b6914f10121d141f586c48bf326c44144585866e026490c83711fce036c1e1836f067205b41d393410b0a17e448f83ea8bf3297c5298629228a2024898879114c5161659b82ed14d10cde04c921906e23f9c06d83c306de0ce40b683a707b21f6419b86f91616161455182ed176116163ec8a570fb20f6419b86f91616026490c83711fce036c1e1836f067205b49a0858516a60bb6176913a8b0b1f641ec83370df22c2c04c921906e23f9c06d83c306de4514404874522621db219bc09924320dc47f380db07860dbc19c816d0fb21f541f5874b10424c9c3b9409981320f6212fc25f105902661e187d924320dbc1d38337067208e415485f9016617f43b385850eee026409445fd8df2149c097916d22d61d6c080868b083a07da2fcd219074a0e9c1c686270cb61be445c85f78bfa17dc57a8b2e8bef17e42fb8aec8bfb2cb457985fd169122e645c8b2d169223cc53348b9917229742358a5e917344f440d880b16f622ce597846b166d196e90c83a7074a196c459800d0d2e1c6a45bc3c32595196e32d862091671bd438685fd0ddd1c261e18708915f110c454934e807700ec221811723c222a69bf8484914b06ac0cf8f3a912f38d40cc8e48912b052458544d18c4a0594268488b93263dc2443c49d1115221602d886388c23f6c457462b8c562cb2316c7a103d607ec512862d1505214e0f581fb156913860e681f309c116c62d881b903423efa2d8d0b103463ea21a8c4bb27be16c21a7c4f906a1) (ReplayFast.packedGroup 6 0x295206ec0dd01be2bea02bc057095619d428d83650f7e49b2073c0f301cd10d6330833712e910be09787ee866f22ac19b864b0ca2423a1fdd22503f60f760f5895287b707bc5f342a583aa0a921d6c8a51ce1098e13181b70346390a131cfbf033e398a083c107013e041c10683ad04c6015439783d7275e0f6c280837706f20efc13d818f012a102431d814284c7098c10691d50a850e5e85c864f20cd0a4e204888284c7041c1068263083a0a4a1c3c0b10259041e1cb8387020e10b430b820d23aa0f742e585e487bb041c2128397825e0e5c106807d09da04521cbc20d09ce0e5a1d5c1cd02e20c521cbc107072e08348ea8293275e13b42a14397872e030c0984397875e041c149820d23aa0e1c07d807b072e0f5c1df84ed0dee109c2ee80bd06820d7c1d58538876b07ac0e643ab8d1e11c45984397841a13b41d5820c85af008c00e80fa820f041c16b84af0769041e08383d7072e04ba1ebc20d0dee0f621dac131070e0eb40658580872f083408383970757475409883a78196150a1a8c0c706a10e5e28c8130820f041c0984351a356004a083c107075a0b5c8a880c7070e08341a783510b0201548ea811502ba005c39c42d7870e0eb437385f300061b8c8a8820d0a9604c40618581095a0b5a083c387075a041c25792db0b0204c2083c387075a04c40658581020e1a141b9839703aa0a6c1ad439786c60dce106836f8dee155a1a4c4df17f10c9632b8324868b2afc0b88bf084a7094c5f543358c26191c72a81ab1e910c96325906a814b14a4159400188f6165c3da8001014909161228888863f3d4c0d58e5e85431be4150431da7a21d5c20643198692276217ec3ab0de618ca16cc76f08823a4a168c53d0a5d0b3633a83b485671b4408942a989f2153a152c69501790a560b8816f16250a260f58aba84bf195c88742518cc21b82122c8910702197a010c3a516f24d342ce8020843f05f457e40ff81fe0c443f741858c0e18c444840ff841a03fc37d818522ae0de41d291c502264e7c38786c30d8a1bbc07a871a830b352c10688a281ff0c443f783a50e06083480f83d906b203fc28a889110c2234444440ff87b20d6410683a50e0603fc0c2884a81ff0f641ac820d0dea148c07f80b6830b215c18e86d482fb1a641db8345059a44c43be82950f0a1bac18f8891048a4eea0adc69712e1053e37c82108253053c585411386221bd4076c20d0fdd02ce1e28016810301141e093af05ce020403e86f9003216dc02380bd06be063c059821f161502ce35386250c420a2419a825f0d3e17dc0d08fca810304c403e804505ce1be41e093af00324e7c1d180810a961534159818f017a02cc09680ed09aa188413f842105a2203421c811303d62b7457183731561044e35388ab065a3a2c19a8325017e144c35082a90276052c79540b3825a03bc07684d5017a1884152916d22ca026c25e832501660cd414440b396da2d7c1b98b7081034e7c05e83a3107601f41e093af05ce1be43108131008a006409682b3069e03b4077827f01360b440598505010102ce168834f017a18842a884fd010312f41528081031e050c17e811301660f7457941138d4e0cb419a83dd034607ac079877509863eca040c4130832063c16880bd0c42050c17e86a7022622ac19685d11d160cd4040817a82272cb40b380b383d62b7426d8ae2810309940d18f9c80fb4d0412582e70df20f049d78019063202cc1af807d10fa1b3c040858e81670f0400c824b05ce1be418c83a5008a4e7c27685b7013e2004063812f0ea2229c112842f084a0b6413e8595055901f61e0801904960b9c37c8319268201149d7835f0ac2150443e8163114e032c0c286ed00fa02f499991cd06050116022824b05ce1be41e08019022613a418c80b3013e33ec43880219e120082089c0452682092c1d283c1275e006429284e70d220d3c2828507071604a425c8113004904a61fc83fb0fae19a425d40b38c9203aa022c4e7008a0944059812f026203bc94c83fb07e6035a059c01901660f04022837107a209440c7835f0ce209fa059c3c1008a0dc41e8825106fe1494274834f0166024c3bf40b384a204bc09880ef09ae1822022c0450a4a0b9c37c83c1275e0064059939f09d20d3c25d84b90f3616ac345916d086902ce02283c10032063c0948671016504a60948131025a03b413f41298032063c09480bd0782011443a87f3024e139c34a4129803204a49cf818f0ce206a2094c12905ce1be40be4129835200640c78045078202ce966836f10dd011629282e70df20f049d78019025202cc0ad80450eaa00b40ab813b0396306c1cb84e7096d0e5e0b092350869056e273815a86cf07ac34b8774865b003432384ce82b704a409780ef02620b7409d81570782149417386f9275e072c91b8c1b096d04a61e0832d02b603bc3aa812882b70cb41e093af05ce1be4292801902b604b409886490d4e011445381570276139c1af8367096a0e3620f81f686cf12dc4b18422866b1a5c3f6415b82aa056c45387f2865b0f0400c804b10ea035c07687f285cf084415042e3833e06ac79742cb82e205cc55442a98ebe22f45e342a1878200641644289801a07ac07942439e6e067c71841b3833e38b20c4c56d1b2d05ee0c08ff280330f040bd8019257606cc0c493af043d08e63cd9294843f))))) (q (q (q (ReplayFast.packedGroup 6 0x3fb47fd80311fe2065c35a8ff309864ae43d387cf09ca12543588ff90b3e1e943db8ffd104e03f42db804f08024b8421d8ff708be11f202dc403010a00c40534041806e16343a780bd0e2e10ec020403ba51e3f5a018c0e51c96073c273803b1fe6016c3288ff50212109c1e38e7d00623ff47f785b9024205ec32183e31d9e231c7fd866d1a5e3f5a084c0e51c96073c01d8ff300b605ec276840f06423fb47678209087602f40cf8f770ae24f4202dc0e51c9600ec7f981091d9e042c02d80291fde103c7f6858d006e4cb4725803b1fe63f5c2dd87e88213039472581cf09da00ec7f981091fae045c7f7840f265e11fc7f68f77006e12c421d87c2822f045c73e81091fae039472581cf09ce00ec7f9840300c2109c1e38ff50b123aec117411782123f5c0728e4b00763fcc08b88af1fda103c7f7900f045f034c7fb410981ca392c01d8ff30b76017c0848e7d022e00c41e9808b1fda1c6419e840f0f6e1f9c7f784850bbe403c222858b1a5e3fdc7fa8ff91ff617ac1cb410981ca392c02f803b1fe616ec0848fef081e3fb42c680370bbe1f9c19e822e8213039401d8e4b1fe616ec0e784e70806109c1e38ff50b12177c3f087e70c7a0cf4084828701ee03f422a808e81cb073c276803b1fe6107420b80051fda3fbc2dc80e507a610be22e8e7c81cb073c00284171fde10747f684ed00763fcc321817b0ca23ff47fa845d01a639f47eb934f01ca2014266418183023fdc22f859684a316d43e141cf839e3fb41288fef082e392c01b803b1fe6163421787e30fce461419e932909d6065c2d644eb892a13ba258c19f017911fe2da83211fed10be21782511fde00ec7f981cf1fda1634190818119663fda217c2511fde105c7258ecf021610ba128c1cf1fda00ec2018427000a3fcc2dc871b04a239f49a783d30f2e190c0bd863d01a63f5c94780e50d3a3fea128c1cf0076100c21380050086117409387ef248603fc45641cf839e1074725840f007613bc23f84b1017a06ac79f41cf883a392c2078fef00c200ec7f985b9032e13ac12881cf1e7e048401987ef011204c419e83c70fce3fd42c486510bbd09467f98feb0d6e1af47fe8ffb1ff24e8c992818104a1133629f8ff8807700ec2108e4a845f04840454041a30a478201dc4cd1cfa045c20a8fef08363fb422180410076478c2f28ff70b66117c11784dda3f611f201dc4cd1cfa106c7f680410b0e167401d8ff50c8e45ac7fb44cd882a3fbc26684e709da010420d8fed024213740cf81ab1eee49fc79f44dd806e018404480bd0e2e1c6421d91850f6e478423e858708be1e0a266c041082a3fbc20d8fed006e018404286e102421fbc0978455099a022438b8715230a4774864846b08be47849f38ff6808310547f7841b1fda048402044cd8b7a17147fb80d31fad0106321822d099a3fd42de8040899b190c1168ff50cb23fdc22f848323f608ba25cc4111fd91156725812f026206ac0cf8f3f00123dda1c8d3eb06d50a460a58316851f118c22f839107d50a3622a828f05220a347c8428f9d7a0a3c76344559f1a3e7c14c8ebe859f0b3c1d4882f0496150476983c3044609ea218c9e113c626e48b189e88697085468487a884ab09547ef845482b3052c0ac431789ba42ba17ed2b510210afe4a983bd12e2265c34b82bf1332122426c851d256a20748c184f8857f140c1a591c712a6158405a82fd13321fbc4b8895309d2159405a82fd13321fbc27492bd057d0bf615f834b12e2254c8b183e70a160bf44c642bf92e21a5c4a983bd132e14c495a881d23060afc4cc848909b2133428e8316857f1fbc273899712ea18a44b886970696140c27b850108620afc39d86fc88631fbc4a983bd12e24ad440d880b0696140c27b850109be24f425c850b0e76155a1a5c997132a0d2c1fbc46b12e90d2e4ca8971132e10c44a983bd06960fdc4cc434b8fde25c44a983dd127a13a41a585658a164c9c8b084b886971fbc1ee834b127915860f5893c89731fbc28087df229e19cc4c6815d0cf90e5e2e783fc86df1edc23d4313862607b44c941d18ac2027c1cb84b906ae07442b28a59076e0dbc53489b1104d15962b083970972027c1ab81d106de15940f689768acb23440f689668ac312e404f835914ae07b44b2455988263ca225cc09f0ab10c1e18381ff097115662ac894b03fe296a2acc1ed11f9153e0ff8ab68a77260c4c2898721ae262a1cbc39706ae266c1cb835706aa02cc31c41fd83fa3d8a1cbc53b0c72027c1cb453b86b202dc255c113040218dc38d4397878a266a06fc4ab01bd015e26c8056864b0c941cb435186a231da166c51b059905ee9aa817a8a73229444b40cd8be60332116c037045914b629685988a5f049c38042bb8cb20aea294d24f04191466052857c8a2f4af4106450b8416267217ec2fd056509d613a82b289ff232410644fd814a340a27cc53b09fd0a2e00c828a87ef14ec46c401180220fda160c4e7069e20c2070c2c101c1138e382870c89b7004c16b816289af41a43289066856b0ad42b28a82899f07bc4cb44b983da2ad225ad157074605741ac83770ab112be15986fe895b0e8429181eb0fca1f548bc817d10110ac615884c509863e82255c7b91f76132c87d44719f2e0ac4263907681e7092c1d283c10715037e7d890dd098e439206ec0dd10fe) (ReplayFast.packedGroup 6 0x9c391816d031e085400c86ab0696006405e86f702ee01cc22983f3243a05ea039c3c101d60064411827702c20dec8d083f500e60aba071c72300fa063c3558331244e0f7c31f823702ea03ca013c16d02ee063c01388990dd21fbc00c820d05fe2234071877107723bbc3a386551ac9009e0c7818300320f6417f80f90656009c4ea418382ee05b42ab84e7030311cc0bdc385128505de21f86e102f628fc52589cf077a0604510860b140a011427f8a4702ee29420c0c6e1077e1f649d78b0b136229420bdca2d03de273a0bbd163139d054632a825e826b0f0412583a5244e217401e8c7722a609ec177928682370db4967411988be118477c41178ade0bd2086c1230caa08b2084c5bd08be193c03a40e58222039408484c709963c0a084c1771d8103967828f11098a3b22053c44d05d1023e0e98b0a811b023435c86b11df5023679286bf1df902260f681cc80d3326c0fb405d98620e941bc886a80b7125c13a404183da153a01dc2bd16020adc5794033848a1452018c03b00b6392c0188ff1036e00ca01dc05b1c9600c47f8805d00be01847bb8fd71fde00ec7f5928d1fe61ad4034403b80b6392c02f8fd700c23fbc2ec805d1eee00c47f886bf0d723fe48dc8ffa806700cc7f9804100b600ec7f785cb104e4c6c097403b80623fc40448ffb0d623fe47fe80331fe6010402d8e4b00764b847fb845f147502267fe805b1c9602247f7803b017a10ec0198ff3008202342d092d50c86197408b8ff70f4a117c1b7408d80b600c4212408980663fcc020805b1c9600c47f884111fda02247fc929b09361f32044c03327163fca019c0311fe21aec7fc86b51ff61b047f58089236a3ddc2ea866b0bba010402d8e4b085a4abc79f8033026a023438a873525ce060a044c0310bba016c2154075839e4322034d1c11ff5016e03480311fe2016c0448075083e3fcc0188ff10d761ad47fc93191ff5022603480311fe206e47f5406980ea107c7f9803100d23fc203ac0311fe2022420c8ff30d763fe47fe86b51ff61b047f580411fda46d47bb808f1e7e0c040a881d100ea0d1c7f4811909820dcc1e6835f248200642b581a311ea02f46ae8474811f067444340899fda01040188ff11fde108c04780891fee117c20287a3230a029c7fc86b10b223fec7fe844f1fe9029e7f780310846023c02080891fee117c20287a70f9e1e943db8fed0b3e029c7f581d101ca190c32391b71ffa3fd42b986dd0c3610ec412847c81cb11ec2418443085e46fa053c59f008200c47f881b90d7213947fd8ffd092a19ac96b86890de60392044cfef0062108c0478fed00823fc49a68ff501123fe435f86b10b223fac7fd87970f8e47749098fd6811300c40448422811f00c47f885c10b7a17147fd8ff71fae1f1c7f586bf1ff202269708ffc80db11ac267895680b706bc79f404180623fc426f805b1fe60104034c6b50d761b047fd8ff91fd607449988fd7274602f421d800504d63fbc036818080b700c47f884df09b2016c0478419083e00147f784c3098a3fec7bb85c900d2211405e852b02f63fac35f8ff92746029a034c09f0fde046c4cd8e7d01fe14ba02dc0311fe20224086805b1eee13147f7841900d1016e2e480311fe2016c72581c5037e107c7f5834f0aae1afc9e68ff908b61bcc8db408980623fc408480311fe2137c05e843b09b207647bb84c51fde10642088e4b1fda017401b83ed0f3e1c7c044810b0bda3b3a0ecc0311fe24e2c7fc86bf1fd60cbc0c7408f808200c47f884df09b2023c42280bd07e614ac08685c903b23ddc0bd8feb0d7e4e2c7fc41d9811e00c47f884df017a10ec26c884507e63fb4725803707da1e7c38f805d011905ee8d9832f091a12da086c0311fe204267fd939b09863ddc3468fee811f0104725803100763fbc2e5808f273619bc7bb408f808201a60478e4a8083392c0188ff109be13647f986b50d761b047fd8ff91fd64cc47eb805f00d202f44f0804107e63fb2034c0311fe204247bb84c51fde17547f986bb1ffa1b047fc93a31fd61d649988ff7061e0d547eb85b502a201a47fa82330b1219141f841099fe600c47f881090baa3fbc01d8e4b03a205ea053c0311fe213147bb80a702133fcc0188ff10d761b047fc91b31fd5029e05e8ff70062107c22f86110aae1bc422793b2811f00ec7f784b900b63ddc02e819700623fc401b938b1ff20484958929a80b700ec8e08fee8077065c0188ff100763ddc262810900c2100c04280310856155c090811723ea023a01dc19700623fc401d81c11fd60484047805b0d7e3fe201dc0a700c2065c79f8033011a1c5431e810d00761a9a086c061032e3cfc019808d0e2a4774053808500623fc47bb81d9098a04342038fd708c21164767405b814e00c4042885900b63fb41fe87150c7a20e401dc30f066600ea0bdc6c11fd50426053805b1fda0184042819702123fac7fe840300623fc421585a1022e1e9c3e784e50d7e12540728ff8822f102c20385bd0b8a11847fb8fd71d9e197499d41099ffa029c02d8fed00c2065c0848ff9022e05ec106889d06b212ba0e7d1fb090505ee09087ee822f00c47f8849507f213943e591dd081616e42de85c51fe63fdc7eb865d1e1104260188ff10b56039424a84e50f96477420585b90b7a3fcc9708ff681cb0acc8c540a780b6)) (q (ReplayFast.packedGroup 6 0xc601980930226148c1d087e50fd600c43ef8b7b0ce609dc2f9809710361cf425f403180661f9404c8808803f00cc08983a10562007c3f2821f0fa9007e0198113056212b400f803101fe1d2446887ae80630c443f780bd05be057a00fc0330226007c0a2889f0066044c15884ad01260c44076878b0f12215c96f881b10161f7c33983051139007e12b83bd0226148c18887ef003e215c96f881b0e7a202c0158b7b04ca09840238030803f148c1d08677229e203c40988150ef21c4401580bf003e1e3a05fc36905d5024e21d80330562024c4049131017e03fc05e81eb012e1f9205fc09310261c4440491310066044c29183a1056202fc0158145018a03443f2817d0fa903460198093101244c496f8200817f10ec15980bf25be1d22062c0330876044c15880c5017a057c0f587e511be20a2062c3a306b2455c1bb8190812710ec01982b10226453c3ef9093238619cc049815f041e1c9c1d1835924a9026689880979f1e181a049c033056203fc17080bc8067024c3ec831101da024c3f7801900660eec04c80b7012e03142f4831b110202fc2908545062203b42f483990fde0d5c3f8932707ce206c41a873d03ca051442440c58bf203141238381102d03161c0882a812f02dc18880ed01261fbc00c80970bd206148a74097816e0c4407680930fde006401980d106ae0c443f785b70a92032406282d7012d034618880ed01c618c440d81eb1016453c3b84093992e026439f873301a2024c18887d1077a1fbc079812e81271f441de83110fde024c07540f381de03ae075916105f9034639f862f01321ccc3e880d101e619ea04cc099060207d204cc30106221fbc18b82df0032026419787eb0faa0614628432f86221fbc16f854481330c443f782df017a03b404c4317992e0c0639f8d4b0c7106168b0818485631b140f788550fa2204464b82b106221fbc17e88210e961e546464205840a152217ac35d11261b92115c2010e1e1b0c05b871b04561c32024c04908c90bb60b981711566015c55540e581ca09d2174c4dd21910b6605880a90ef504160828434859b422484086c120d90af615e82a712ea053c3f742bd857a0a9c4ba80bd03d602f44a889710d4e056c3f786f902e6063c7ea42bd854e25d43f7894b07921512153c96b08d60e8415388092262255c9938970857310842ab42b7869a194a145c28b09650ace39b80bf0fd50ac61de83b10fa10a2637982890a2d062e27684e7004e062c14e89e1093e07bc8b18a2e853b009c14e418b89da009c0c5829d91ca28a20c5c4ed017a1bcc3ce84ed017a139c26a818b0de60a2630784fb2766106c333418b804e062c5138a49071e283a0c5c0270912062c5048a2f08d20f520c5c7290316285a0dfc12f078e06fa13bc67514c103360668621001909d615884708013160c72d8009033e3e9a135cd4d2175097e72c81ab1e9d091612281b5035a389a122ce4f03563d1211bc4270c2a10aa117cf0b03463b12106cfb30346437a104c5ff219d017e02f9198811700d404541d99e221acc78740e783d6039a0e9ce390332389a0e7c0fd0a1602cc52641c5824e3bea0dfc6650642109a0dbc4ed0bda10920d9c1fb0511069e3fc8362833b111486c41839f6a3efc2618fd083032c6c58e83e7160505ee0f78b7b041505de58e8b030702296a0bac76f088a0b620b5c16b03560664720416b83663cca095c55d005503ce271863881d708343dd8b7b2126470c2f9883d0f620d0c1ff40e383d61842013c0e3004e1c8c4f180bd0d0227a434b86f90aae135495d8341090d038e05e80270d021c8c37c89cb13a2155c07184e714c1009e39180bd0a4e05dc07589c7004e27c40958a410742148c0f6894100fa032c43d87f702f616ba013c02701d628ec07989c702ee05ac5209145101244c40d381ed143600644a0416b804e03ac51d80f3138e13fc0f6894081e7271c29e817713fa0ae443d80f90f921da2075c17701d611cc49940eb81d61c8c0bb862901e644f440d881d103e202c8c1876b053a05ac0ba8019008a45145268a230ec629220bad145140d05ae39180550dee13fc1eb86730aae28041a084d505a103ce39180eb02ee272c07989d100aa1bdc27f83d70ce6155c0ba89bc81e7129c8a289c1101200648988631137903ae3918177017a149c07580f3137604ac03e80cb13a213243fb916902d61e62079c1770e4602f407586290a4e44f440d880b01e627cc095807d019629343fb8b7b02f717cc3cc40f38e4602f407580f300aa1bdc09584ff07ae19cc2ab89eb02eb0d0421b40f388621c8c05e80eb02ee18a489e881b1016011407989f916f617cc0e540f3819604b43fb80b1238d03ae3918177017a18a4075812b104e03cc4988949227a458c29183a11036250c273837481e711cc0bb40eb926a07b44dd40e387420b344608316804f1c8c0bb80bd004e038c413807d01d5038e3d5818f077e00649d789f3149a2804291839f1395009e01380e3128207b44e340e3804e063c1df80190fb24ebc2648a4113622832039c2ff025d009e0bb80bd00e6009c07180eb81960bfc09640e382da126417684731261009e03980bd02ee1c8c01386f705fe03e40b680e30a06152c075834b238e0602075c12f025a03ac9d9841f066d03ae0b0844d0721038e39180270dee1a44218407381c6) (q (ReplayFast.packedGroup 6 0x106c1dc886502d60eb431583ab0c8e11043c08fac829b0804331412981960532001c0cb074a085c001812910d605362f081508253000c2e483a501b203f41bf837904e20cfc170839f0ffe0cb48869045213200d473740038196000c1bc827105c2179400492c2800704a408383a510d617cc2ce80030c3609bc1c882730dbe087c1af4129874a093c435860527d503662e384f4807b02c41d2807d078200f4125885d01b24d345bc40d984960f0441d934d060502c61d280b100fa092c63b827b10fa085a058c3a501ee1fdc43b8131016202bc14080d9023e10841c8411f82a2179206cc41f00990326340838901a902160f5894a80bb017434b8a2880bb1a5c0d9404f8996011e0d9829c802b094c5e08bf10d8e2afa004c21f048e002400a8421008e013c0dd8363050a195426b404f8c4a1a7c32886552111011e00a841d0842105c123821f0772011c333820f040218941b18285009e03f483690a3217642ac4578063038a3a5a027c1fb1099011e1dc8b0b069a091c26a821f002a02141dc805d037604a4312841d012a0024023835f009e2cb40b2889508823d52027c019077e05f42298c91062244ac43982dd055a0954288850f05aa2282023c0fd2146013c220900b165a3244023405d850a094c28e8b0b04a605343578bf1068a06f438384a4802b087c1238165026202d400a824700ba2c2c59d83e71681017610f80eb001201741b180c880bb0174098812f0152087c07580090caa022c0c78019001d017610f801501d6002412383bd00ba195419a875b01b1017644a805d0c4a04a471840d99c4e3944328889481931954122408b833e06ac795405d83761e8200ac247043e03f4321801500ba103c20d8667041e08040644035806a03643a9808a819318944668363050a1a7c855826b201501761dc812f002a190c0048247043e03f4116805d04e60a140cf825f1a663e9202ec13106c60d7c0dd8201077e0c141708311023e06ac312869f1ea900563218009048e03f409883b9002a06ec10086250cce0c145a6841b00ba0c4408f869f1cc2110419988bb1c49013e2208332802b091c10f816502ea0ee40988009048e087c00a804f01920a14714825f088222ea00ac1750772005411f82c6802b05d4098812f01520ee41238077005a0054312869f042900561448014842b0c7c0d68e3082eb087c1b14009877a0ee40ba8131042a0ecc1e4800902ea1bf473681ab1ed50ece1e4817507650f260ba83c904020c14333812f08360174054831101ad0f260ba821f06c6160a10ac175043e08540b543bd843e091c0b243b9843e03aa004c1bb02ea087c1b18285043e04c4097800901d505d610f80fd082e108420e83b90376041c1b182851db2429c8509069216e401c32b806306663bdc09381748773091c210841d077a105c312869f07710ef631281270d3e03f4848910b21aa3aac32b88ae87734244874910b00c63c621d9c1bb048e189410f80eb02620ecc34f81ab033e3d9c7e5804b24650ece0dd86251cd204a472986570c9e39943ad8e66873f1ffc0064399843e07521cbc3971e66068c1238f5c872f091c0d781991f790e4610081f0838f071c09f8532871f0e5433a8584870f05448d04015802a008c08380d6870b2fc41f38b0a86eb091c0f8436f83d62b421b6c1ab0332391219dc33b070e45ca1a8c35105250da60fa83cf10be18821a9c3fb0ac50d3e3c98c9a868f146c369433d83da2b52199c48526fe08a2183cab708e62afa0ecc4731659023604681d91de501b64ba846b132d0106020897500da25aa020c30708da010201cc443007105de0bb820a86631c4c90c42f783de0bda034c5d500d10b662148b90803f0b6400f42b98572007a197d189003d06de0db801e8317062c00f42898512007a18dc559003d053e0a7801e862f4f3400f42c18582007a150c2a1003d0c469d9801e85530aa400f407d80fa007a040c081003d0116022801e8483090400f42e785ce007a186c46f003d072e0e5801e86174e1400f430589f6007a180c34f003d0bf6378801e85d7151c00f41c38386007a108c211003d0136026801e85d31cbc00f42e18e9a007a16fc553003d0ace985801e85631a0c00f4025804a007a156c593003d0a7e6ac801e80ab015400f41a5834a007a0ddc1bb003d09de924801e84e74aec00f42698d22007a132c77b003d09862a5801e84af13a400f424789ce007a115c525003d087e276801e841f1bcc00f42018df2007a0fac6f7003d07c62ab801e83cb155400f41918aa2007a0c2c54d003d05f6293801e82bf075c0e881d482a309cc083886682274c6c99682ae81ff117c2de82e881e705442fd40ed826204bc215842d00f611349e8833681d7009c08a40e3804e2892068c01f0a4a179a066cfb71f42018c76440c586a6051a05fc975054e25da05bc15b0199021e419801f8d8a07ac00f40318c96426a00fc723003e0c4407680871aa202dc043803106221fbc00c84aa8063021c01880ff045500c604383570061026622b812e812f0e8c1864093877e44bc24040338bde0ab2018c01f062203b49d2401f806600c41de81eb0562007c08983a106221fbc0f885370e4603fc9cf8093076620248498727106e20fc14f86d68127455c1bb83590746057425a830b04d219cc0b681c70fbe04bc40480db0f81) (ReplayFast.packedGroup 6 0x1f640208087002205a2010c0e3029607c40fa801702ba478c0179157017e021c3b280210b6e11340484021a2ae005c2f291e303e207d4058802102c202463ff808e8043005c0108003012102fe0a581f1002e05743b28189017e16dc003804901ad02fe0fa801700e2000c3ff8d11017d062600b8205008100be1e083cd005e076a0aec0e32585052e2e4801703121792071c5cb01c619bc0ed40e38e82104400b816f0162009417e81f10b960884188835901c6323c206408f865a023a038c07101aa339209fc83b021f0d64120801701120d6412080f7002e03e409f8125021e3baa09fc359048222c400b8359048225d48ab83af06ee03dc1ec81f50fb203e41d1809d027e1f4c2ad8309028a084c0a58ef91e3e1afc786414b87b207d407086eb103614ec29182670406258209fd15706ee0d641ec81f5002e03e41d1809d2202431c36086bf2226449c6788842816f1a9c83f906b0d724262044c0890951027612b80b706b202743c983a302ba0b04071813f0abe331c40c413f816e0d6412b815d03e20b0407193411a961a9c01740b784ae005c0f880b70df9038e15281d103ad02de180852c811b07d408f89af0a460e844ab838122c61c744c7848b134d015e16593e480ab065c071858501c6052c02a808d00ae0dba046c0e303d62b5a02ac0a5016e0794298813f09aa0234139819300aa0d041d783bf0ce611e49be4197816e0dd2071c01701c504fe05b81f081e3052c02b40e98cee0ada05bc201011b005c51240698b72177c3f0863d044e4a3c143830f0d5900be120802f00d101c60fa8201016d01a60348241104e087c03881dd026e065403f8201043e10940ee824103ea02c404683f3008102360a2808d01c21a5c02b8d1112dd01a610f81f501d201fc0ca813703ba104c18d806906d503a6120821f005e080407c80e902b612a48788f212226018c84c40e9824a422a038c18f0482087c17e80711032008c07880e9027e1c840fa8201083e321c18b804104ca0c44067827912f64fac3438c9b01230244092869f0cfd02460ad8090806b391c0068f89006a17d202dc10725de1d6c32e85c700b6002428b417b833e066471941799c8e06ac79c4177848e0f1a0bac0d710ea46ba0b6c2010cce06fc098414f88c63bc2095c69f04623d847a58eb700c63d62063c2f102c9005e0a7812b14b6031c0f680168257031c0ff8016818f053c3fa85b7016a090410f83010a2e027c1028549032e031c1aa81750166073c115844b0c122aec5d28523053619dc1cc81450255031e0a787f5043e145c53180c707b61fd40f7820b0a120df484940c7829e1fd410f85170602027c2a48a6304820d6c2db80db040a08ac134844b0c12057428285070a62031c0af84bb02da08f431182f3052e45042f983af03d21d1c405817a802f087c0a7819b0a2e09041a0801702ea0d540dd87fd101205dc40e9183037a29840e2848909b205e434b8ad70a3a13e20e2c20b0a124da20dec14f043e145c120801702ea0d542a480db02ee20843a586a7060216dc04f8205191a0fac0b68399194e012c0a988a700f609d4427880105ee2c3a0ddd13102ef4c9c530889b0e5234520bac14f0b6e02d40ba4117843e027c102801301f60b5c0b485c2802f087c0f882fd060216dc04f82050a2e15240a7822b089618240dd85e30bc2197408b81bd002e05da0dec22b02ba32ea0ddc22b043e027c1028549089616dc180860904d214c405a80db0a2e10b467d83e908064cb403d83210c02159c07d831d02da12ec8b885f30ce60ebc34b92b51036207441087ad1016460c3a584d307d613cc27886d308922b320cdd1e5029e25a20c1c2010cc904ae0f7812b0415060606a804b040a035a0bac0170301016e02d832e823f0af44d7404182ea047c0208787017905d608f81750082151208fc11f03b225aa0bac95708ee2b0a0b7c1f503e1010610f81f1008207d4094c12912d62cb423981ed158504a608f8129067a25d2094c477054e26ba08fc46b08da25d206cd1fd0d5101e603c8bd102de2b8a058c963236e0d641a740979a2202462548993224d001e00183a500fa04bc09680430196030c04880070b462d3413682b90fb208043ad85e5013e108404a92bf017a12f40c783cd076a16c2048c003025e04b4065841f018601f408383a501b202c40e880bd0572080408f8421012a09fc13e8f3d06fe02440a293dd012e258c0128164812f04bc20c87d90ce21c2c1da809702520a3416c8b9a8253068c1f2836e812f0bb40c1409188420c0420f83170122211c04b40918842107c180831703a202f41a0841912c6001419c8091062a073426f82d081233c7c87790db20be446c0489096823f1674100811e81630e9413983d10336167408f403d9c8606ac79a4003816202a401e80f7024e003c094800327d60e44100814f0316091c26d8538829b06647174003825200f407b80b1002602a40078c7b024e03ec02c807b0006032c16b858f029a0e441398201048e0d6426d8539017905363ec875b0bca1c2c0ba856d0ad6168421c81bb084904a601e80f70162004c054800f18f6049c07d805900f6000c06582d70aea15a42b985c90b8e10e4094858f029a05d40dd82a50eca10040ae80eb076a098a0ddc24704c206141dc821f10ca47343924175829a1f640f883750422)))) (q (q (ReplayFast.packedGroup 6 0x3b2c7e982990216118c0898984803f01040be843b00020fa42108419034a0a7c7dc850308a24d3400f897b1fa63b2c7c5845f0b7a019c114927921910106045804100b60004045809300de10841548fc107d2005c05e84c10e623cec18b8e7b093a110c1a440939d9610647dc846100aa0102000c0970126000204bcfc71cf602347d140939f8e195c7d140018002024c1f48fc7012e3b2c0148fb9082e07c204bc12710f1024e7e38e4900b600dc21d809191524742000cfc707d2024421d80011c92109c01b810b1d960c841288fd280033f1c1f480011f821e3435a8fd48003024421d8fc7043e105c7dc800108c21174765409181fa016c0f88417008201547dc846108ce3b2a046c657023a22ba045c1f100b63e8c07e841708423ee47e380630cae3b2c45781271cf5016e724803701163e8c0868fcf03e2016c046408fa69a3f4a046ce4907d23f1c21381030111016e07e84151f7207247e9805b0575022e72481211c9200dc1f4896b08823f3c0f8804100aa190c0458fc7084e16349968f950b7637ba045c4150cb23ee422f8fd280a710741dc841b1f8e103c7dc85b9048e087c72481210a7206d40298fab011610ec4428ecb011a08dc09891ef02c502367e786511a9a09647c5408b861a10047c585a71a9a19447e74089a65a3e52028c1fb077200ae28b808b07222aec1c8808b0416014455a851f00560edc55283bb15060d9400b89c305222ae40468a95011e29bc1d4821d0111023e115830101760152046c67722f23b340d840518722022c01583bb15060d94105801713862aec1488ab901d20b040d48157152900ae1c8808b15760e4404592b51036202c3de873d0416005c4e183010a4626c40ac83a10fbe2dec54a8ab90ce617cc11584bb0eba05140ab8ab50056111c05a8a6f02620ea4028408b802e022c4e883910729022e1c880170116298439480468117022c0fd8017017a0fcc247830b05ba07c40e58095014d022e1d88391002e022c4d88046811707ec4df4089859e092c06188b70afe0a0a01ac32d00f200d2041c08b03a501c6123864c8097012c1238071031501fe0f58ae2804303ac00483370fb21e0403c818f004101262f085e3009101de03b8f9b0c963e7a03bc64f0cae3f0a038c1fb0416161414881b280970e841c9820a803f007c89a404982fa09bc89586030bc900ee194818e80630ce41b68242805f05ec0bc402d86ea05b2010c0cd1f890076018908c802b087c008801704ee087c2db801d0106027c097842b085a00841e3807b0482081400b810701ae0c848c980ed005a0d543b08014805b087c04f85b7003a020c01080170022081408380d701da094c05a80b30709008610f85b7003a020c04f8205025e10ac03d802d0482004404e834306b5007610f809f040a0c0409785b70022005c00e822b089609dc0838608803b087c04f8205025e09042db8011002e00740af804b004212840a982f900f6109442783c70d4a09da010c5b7013e04bc01d821f003a057c04f85b7009605a409c8c8f04820044097820505fa00840c0831101f616841ad801707863c241624021843e027c00e815f0b6e012c09780cb0bda213a00ec21f03e2090400b8021003a1b7496b92e107360d5400a81ef14ce1ffc1964015813e04bc06d8011002e0054284832c8043027c09785b7004200bc27e803b878e06da017c21f0022005c13b4021813e04bc03b8241040a00441ad8187005a01240db4011843e004200ec0170042258c2cf809d0d110046008809f03a20f640fa8827003a00ec3ec802e8077004404f801d03a20f640ad86a70076005c4ba882703ea12a407c9101218e03dc790808d01c2456c35f90c28077004404f801d03a220ec1ec882703ea027c017c94b12ee0e044b2401d803a05f40c8801103a2027c00b807101f200bc1d28481024a022405b402f802207441ec8071021e07d40178239013e03dc01d85c901ba3bd201dc01103a20f640178071021e07d411c80170d46008401d8635059900be00881d107b2027c03880f7243a010c0678023021e07d403f8819012635842e6802e80ff00440e883d9013e01c407b921d0086033c0118d09021e209c0fa81d701ca05a4209840d0f360092038c3c1003a00440e883d1268220ec1ec817d013e07d400b80710a5e15e408d92e90ba645ac8b681010d160e32038c01d002207449a0883b07b2140c0fa801704ca0ac460d882302c21a8c1c6401d8022027c00b804080230044159801d0022024403881c3040a16dc0978049022e01f406b407180220b7c00b8128803b0d6409f4011802210ac05880bf01220d6446686a7002e07c40b783cf00fe0754428808f003a01ec097816907e60fe4038801b10bd023e048807f10a2075405f81f1079e0f340b780b125c60d6428385050022005c20693d10aea15a43cd82db0716023c016824d040a02bc05581610209023e0b78091017e0d6405886a70022005c0aa808e80ff05bc05880bf25c602441ac86a709ee1404008801703821c8403f8d3f032a10342b4879b0976023e20080970b6e03b4226808e812f1a9c8f782af0ffe025a05fc0b1002207740ed8137032a01fc21540b180220d5c0ed842b23824cb4049408f8f02023a048c011085900be3cd81f6804315b44204011802e038c0a58021077e0d5c3bb824103ba) (ReplayFast.packedGroup 6 0x5426f8037071e014402e9380803f137c02a802b21c205c414740098076002487190750c9e00540138183003e00641da401f831e01e47d84009800a0054004804701d600ec0fa801f009e3f0c0d1819921ee3d7c123816505ca0102027c45f002a03ac1b783b500321a9c02b86971f89007e002803b03ea0054004804701d603f40c780190fb20bfc010843b00e20ce43128f1520b244442df801e808f0014011c01504020452004c005002a018c0bf800900aa080422f846122263c4c17f804f1f8500260318d610ad2025411d817f000a026c00a80eb00ca07d43ec82250046019c1e78047066e002406f807e808f15cc2b4809b012a18740a880cb008e0a4a033c3bf09460f42011cd61000a07d404a823b0fb21e6c1df801501d6086417f818d0656008c8ac83ef02c2072c0954065802a03ac04a823b02fe06cc270911309963f0c10c832b1ebe06b485c4063802a018c37285d700ca019c1b0801501d6063c27f807d02c20cdc03c87811f89019e01d83d700fa0cc441d8161024e0024158808080cb001400a805504020d8422f83192171018e00c803a807f04c401f8426809b04bc47781308067186c026861c8007167400a82e7054213fc00183c122ee00cc1bd405183e60142030c00d0caa3e8202fc07700830a54020405b801a19542fa40539e9206bc83f404b802a01cc00c818e808f008c3fb404382e20ad2020c2ed14c500fe0bb842a803b008400e83910077005408a4021803a005405e812d025e02540028021020e15fc204803b02a2201c13c836b081a169c137827700fa358471b803f193e0f9457d403f834606e403b8325027a0f342cd403b802a02f419b8e36804300741808015017a04b41f780ab00420cdc596803b04ee3f9c020839d03d600fc5308ae305222ba2020cb75169e2dc45b480f514f500fe115839d03d62b5405d8ae880770dcc3d04021802a18841b98542803b04b409780050842105c1308021018600ec10082e90c42007201dc247025e0084011812d018602b40f0800504c20614210803b0a26124c2b685750af600fc30f80090a321bf201fc6610a52334a01dc12f000a1b2c02586fc804304bc0028261030a105c1238421025a010c13f80d703be00ec33081830c1a25ec19d8279004200fc2894021820e00540a0849102761a2497881a7004100fe0978421007619842f9812d0086035c30680550306041c12386cd0d1210741238015017a0e541c7858510a6011c28f83471b5a10f4465403b825a04bc02180d7020e105c1238421002a02f4002803f10ce25ec403833b017200ec351804102ca04aa020c07d025e001413f81df04c2061420b8247084202540968043002a15dc97887d927ba340428980410f0201e40668df48083367c03b83ab1bd900fe09784170842005405e83370f4200760048015003900ee083812f0dfa001201bc0fd0a1600541ca88d680430a14010402984020dd2010c0550232053c854401d80421f64353400b8c320822002c1f10082016c20e8421002a002c09383b927ba00dc002907100c63c02002c05b084201040058127077200549ee80370b7203f4002801f1dde3ae432b803f01210016210805b0082002c09383b9002a4f7401b858d0876110400e8eef1d723c7401f897b00a6001200ec0fd08c2018c0148055003a0e1c84a403781fa423478b8f6300ce11840d6810900aa42fc88a8037003e01d421d838701e500de2d985c51d1a416a005c0950016010402d841d0842026c00a8305077204b429982651a6600dc0fe8015025a34cc09e803b00be078c7ab405f811a078c7a6403b802a04b46998e9f1d2239e42c6803f035a3a640298e830076088a029c0650fc6052476b404180b6107421080fd000201ac02f8127077201bc2dc80411d3e3a442c681091d66034c742825b0fc218f48ee805304650106037830504ca00dc02090710332068403490a500c20f8480d40418b7201ac07e808d115e4d3c02093870c861e5c069817302a2491431e9051050e08d2037c30504ca00dc868908d1d4e06640d08f63217e0184124903e806f03f433380f3165a01bc221803721a101be74f84411d5d01a67ab8f63011a39e2030c5a91c79017e000805b083a108402f806100d23c5c7778ee71e4e3c042dc86570b1a03642ef406988c2015409981e715aa446432b909e80c301ac07e80c11e2e3bbc7738f010cae04242c680691e45017e210805b00020ee420b8061012a1f1c02f40618182068477f405f8002017c05084cb213e018c793405f80be06cc1b782e7075603e4396405f802a19948f382a1008d016e20b841d048e108404a80151b9a41e46e790cb21ce023432b8ea1024e0ee478389a920aa016c00081990342079c7ad90ad0f8e43cc02f866505ea479c19382a3018d017e34b8ae280b7105c21090e720f21074865808d1d42049c78389a920aa0ee432b801527ba071c299928b1eb643cc0d690ad06460bd43c0405382e6102a020c8af011a007201bc453165a22bc0ce40118022009a000c0011f5e014c0f8401f80ce218a000cfa300020ae4724810d1f9e023c000801f0572392401b8fa301fa010402f80891f71007e00f8e490002016c20a8fb900823f4c7d1810d269a3f3a020c061008210ec09080fe80b7007c724804100020fa4212829f11864cb42f6934d1f2a)) (q (ReplayFast.packedGroup 5 0x1ec005842b0772091c009800f05ae00540b1801e801700240978003002604c4054800f05ae0054006800b04c6007c12381628017002c00680030769002e00481310016001c01480550c86003409780a9000603ec03d80590026003c63d82d7002a03f443a81630876020c24287b30c7a007400fc03d033e053200ec45f203a0b8c726400d802a03aa005c01501d60034004812f026202a400180fb00f6007400f8875010e002a00fc0550682002409781310152000c07d807b001e041c01582470366098c22f801e803b00240988015074e00542a18009025e04c4054800301f601ec009800f05ae005404381b302c618b404180430079003601d8009025e04c40548003001e00541ec820101d60ed442d400b86820a24015400380760b9c10081f5008a0064001801501d600240c786a706ce00bc0a28015031e03ac02f8e36800701f400c804505ce002409780ef0016000c9dc837f06e2486400a820101d607d40048131025e03f4025800d05ba1a9c2f6869b003a40643ff8034803b1a540a1841b0585003607388b502d5002e00c80988013002420f842105fa00ec0038047000a07d440183110136274c00a80eb0832039c00585c9001a0074096808105fe0ed41068ea92082434c1038fc8803b00ec0048007008e00140fa8803002a03ac20f842105fa0c44073800b0b92003420c85cd0136049c0ba82af041a08bc1da846102663f22005c015008e03ac004803b000e107c21082fd000a07d4401831101ce026c8db80250016049c06b88b501563f9c1da90fd035e3d92005c0090842107c023803b236e00942f28587002a03ac00382fd000a07d4401831101ce026c4e9809501fa04b404084db076a03ec0298ea92082434c051825d007100260028023002a045400a80eb0012025420685730ad2464c20b82fd082600140fa8033066e0c445968021024e02040058167076a0bfc0d186b51fa1002600280150076009c0c1801d0fb2063c3538009048e09a4022807105a619c417e84230a0e0ed41ae802104fe0fe42d885db024e02bc1e6826f05de0da42f840098076001400e87d90d4e00540c18027001200dc03e8e37066e192c32b926b0a6a426201bc6a7076a38dc32b87ff2131007601d800503ea060c00a8027001200dc027807d076a0074312833900a222547b6401d8076013c03e83a50136025412380710602007406882d706a1013e01b803b000a07d40c18015004e00240278057008a01c417f862101ce0e5a02bc625067238dc028c64b0a19013e01b803b000a07d40c18015004e00840388625025500de01d8183002a23d40b2804500e20b5c010402b8366) (q (ReplayFast.packedGroup 4 0x8c41c140078006001410082fb0016002400386810c4a005c0b283130006005c7a5811102463adc3ed8e308017000c0048005000e1a0400b820109a1001e001800d000e00141008009002e003c17d8165028e002c312888a801f000400282010782005c164400d8006000400283c10402035400d824b09660a2c09a87dd243e0aaa005c001111e0012003c003002e001c90e400980520012003c7db19c900060018009000a08040038247002e209c008800b05f6063c000819905d9002e00180050402004400383d9048e005c0b2835f067218941df8c3100160d2c39580308017000c10083d901ee005c90e80c51ee10026001800501ee005c0528681017a032490e8084800f07c41008005802e0452001c01501d6000c00a8009001600ec15082010722313c002802d009a001c20d804910e9002e0048047026100260018015001204c4002803b03ea03e48b5916d008a006403e9165031e1ffc8bb8e3700c2066402040098076000c00a80f922d645b427f80450782006403e91650d1245dc0048095024e1bb421987dd023648641af8caf031e0d9c71b814500820182004c00322d603e427f807d22ee00648b69165002a063c1b3805b1c6d000e004812f026202a400180fb00f6002c215803f0cc20ee41da8009025e04c4054800301f6) (ReplayFast.packedGroup 3 0x3000a000410f821a800b000c008400180020014175400383f2001400482e900060024003800b023d002600080030012001c036896a80170004001800707ee25aa004c009000a00041e2821f05d500261e58007800a0acc001821f000e0f141a940078006001c004821f07ba24f2004c0050565001e00282b3000a000c1748247002225c44bb80f112dd00160038003000a02140084007800a07e400840058006045400b8005000e0c1c15f4007800600140ff894a800b07b400181ef057d000600280170402001c00083c10591001e002820105f6001c0018009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36224 : (runProg 6 (evenMask 217) (s36224,get4 s36224 0) p36224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,Z7513,(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z792 14) 16),(R Z4973 u107 107),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1763,Z5809,Z1763,Z1763⟩,⟨Z2762,Z6680,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z130 65),(R Z4236 u79 79),(R Z7670 u88 88),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z5223 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2054 40),Z6092,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2989,Z6952,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z355 16),(R Z4590 u103 103),Z7828,(R u16 Z355 16)⟩,⟨Z1349,(R (R Z5336 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7136 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z534,Z4811,Z534,Z534⟩,⟨(R u93 Z1494 93),(R Z5534 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),Z6512,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7314,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,Z7534,(R u65 Z27 65)⟩,⟨(R Z931 u84 84),Z4998,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1864 100),Z5966,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2784,Z6746,Z2784,Z2784⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4286 u20 20) u84 84),Z7692,(R Z188 u84 84)⟩,⟨Z1186,(R Z5243 u79 79),Z1186,Z1186⟩,⟨Z2154,Z6136,Z2154,Z2154⟩,⟨(R u63 Z3018 63),(R Z7008 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4656,Z7846,(R u40 (R u16 Z371 16) 40)⟩,⟨Z1383,(R (R Z5369 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6398 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3368,Z7168,Z3368,Z3368⟩⟩,⟨⟨(R u16 Z571 16),Z4871,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5593,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2551 113),Z6548,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3642,(R Z7341 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4034,Z7557,(R u1 Z45 1)⟩,⟨(R Z986 u84 84),(R Z5034 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1936 40),Z6012,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6774,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z270,(R Z4346 u107 107),Z7724,Z270⟩,⟨Z1217,(R Z5266 u79 79),Z1217,Z1217⟩,⟨Z2188,Z6184,Z2188,Z2188⟩,⟨(R u60 Z3072 60),Z7059,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4743 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R (R (R Z5404 u20 20) u84 84) u107 107),Z1413,Z1413⟩,⟨(R u45 Z2397 45),Z6436,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3456,Z7206,Z3456,Z3456⟩⟩,⟨⟨Z594,(R Z4925 u79 79),Z594,Z594⟩,⟨(R u93 Z1581 93),Z5659,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z6586,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3715,(R Z7382 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4100 u107 107),(R Z7629 u64 64),(R u1 Z92 1)⟩,⟨Z1111,(R (R (R Z5201 u20 20) u79 79) u84 84),Z1111,Z1111⟩,⟨(R u40 Z1984 40),(R Z6054 u88 88),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6845,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z310,(R Z4448 u107 107),Z7778,Z310⟩,⟨Z1321,(R (R Z5298 u79 79) u107 107),Z1321,Z1321⟩,⟨(R u60 Z2254 60),(R Z6230 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3206,Z7093,Z3206,Z3206⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4784 u20 20) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5459,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u49 Z2494 49),(R Z6474 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,Z7280,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4945 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2660 100),Z6648,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3793,Z7495,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,Z7518,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5839 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4256 u20 20) u84 84),(R Z7675 u88 88),(R Z163 u36 36)⟩,⟨Z1149,(R Z5228 u79 79),Z1149,Z1149⟩,⟨(R u45 Z2084 45),(R Z6100 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),(R Z6975 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z359,Z4604,Z7833,Z359⟩,⟨Z1355,(R (R Z5347 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7152,Z3320,Z3320⟩⟩,⟨⟨Z546,Z4822,Z546,Z546⟩,⟨(R u93 Z1498 93),(R Z5551 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3593,Z7318,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3985 u20 20) u84 84),(R Z7538 u64 64),(R u65 Z31 65)⟩,⟨Z936,(R Z5006 u107 107),Z936,Z936⟩,⟨(R u100 Z1868 100),(R Z5982 u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u63 Z2795 63),Z6753,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4294 u20 20) u84 84),Z7701,(R u65 Z221 65)⟩,⟨Z1193,(R (R Z5250 u79 79) u103 103),Z1193,Z1193⟩,⟨Z2158,Z6148,Z2158,Z2158⟩,⟨(R (R Z3049 u107 107) u124 124),Z7027,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4688 u107 107),(R Z7851 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1392,(R (R (R Z5384 u20 20) u84 84) u107 107),Z1392,Z1392⟩,⟨(R u109 Z2358 109),Z6408,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3382,Z7174,Z3382,Z3382⟩⟩,⟨⟨Z575,(R (R Z4877 u103 103) u107 107),Z575,Z575⟩,⟨(R u93 Z1531 93),Z5618,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3649,Z7349,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4056 u79 79),(R Z7565 u64 64),(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),Z5040,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1949,Z6020,Z1949,Z1949⟩,⟨Z2844,(R Z6778 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z286,Z4356,Z7730,Z286⟩,⟨(R Z1227 u20 20),(R Z5280 u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2204,Z6196,Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),Z7066,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u14 Z471 14),Z4749,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1423 60),(R (R Z5413 u20 20) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6444,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3463,(R Z7234 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z601,(R Z4930 u79 79),Z601,Z601⟩,⟨(R u16 Z1623 16),(R (R Z5681 u103 103) u107 107),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2603 113),Z6594,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3722,Z7388,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R Z7638 u88 88),(R u1 Z102 1)⟩,⟨Z1119,(R (R (R Z5206 u20 20) u79 79) u84 84),Z1119,Z1119⟩,⟨(R u40 Z2032 40),Z6062,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u49 Z2895 49),Z6875,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z323,(R Z4482 u103 103),Z7788,Z323⟩,⟨Z1330,(R Z5308 u79 79),Z1330,Z1330⟩,⟨Z2281,Z6244,Z2281,Z2281⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7111 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4788 u20 20) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1477 29),(R Z5484 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R Z6482 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3538,Z7285,Z3538,Z3538⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4950 u20 20) u84 84),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u49 Z2682 49),Z6656,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3800,Z7499,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,Z7524,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4985 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1847 100),(R Z5855 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2775,Z6702,Z2775,Z2775⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4266 u20 20) u84 84),(R Z7679 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1158,(R Z5233 u79 79),Z1158,Z1158⟩,⟨(R u109 Z2128 109),Z6116,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2998 u124 124),(R (R Z6981 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u40 Z363 40),Z4616,Z7837,(R u40 Z363 40)⟩,⟨Z1362,(R (R Z5354 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,Z7156,Z3337,Z3337⟩⟩,⟨⟨(R Z562 u107 107),Z4831,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1502 29),(R (R Z5560 u103 103) u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),Z6528,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3613,Z7328,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3996,Z7549,(R u1 Z36 1)⟩,⟨(R Z959 u20 20),(R Z5021 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1873 45),Z5990,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2810,Z6761,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4306 u20 20) u84 84),Z7714,(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R Z5254 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2177,Z6156,Z2177,Z2177⟩,⟨(R u60 Z3055 60),Z7032,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4734 u79 79),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1400,(R (R (R (R Z5391 u20 20) u84 84) u103 103) u107 107),Z1400,Z1400⟩,⟨Z2382,Z6416,Z2382,Z2382⟩,⟨Z3390,Z7181,Z3390,Z3390⟩⟩,⟨⟨Z579,Z4885,Z579,Z579⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5630 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩,⟨Z3684,Z7364,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R (R Z7577 u64 64) u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5052,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u104 104),Z6030,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2852 40),(R Z6823 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4390 u103 103),(R Z7758 u64 64),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),(R (R (R Z5286 u79 79) u103 103) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2214,Z6212,Z2214,Z2214⟩,⟨Z3158,Z7084,Z3158,Z3158⟩⟩,⟨⟨Z483,(R Z4772 u79 79),Z483,Z483⟩,⟨(R Z1434 u20 20),Z5434,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6454 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3488,Z7243,Z3488,Z3488⟩⟩,⟨⟨Z611,(R Z4935 u79 79),Z611,Z611⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5694 u107 107),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6630,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,Z7393,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4208 u79 79),(R (R Z7651 u64 64) u88 88),(R u65 Z116 65)⟩,⟨Z1131,(R Z5213 u79 79),Z1131,Z1131⟩,⟨(R u40 Z2039 40),Z6074,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2942,(R Z6880 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z347 u79 79),Z4506,Z7792,(R Z347 u79 79)⟩,⟨Z1336,(R (R Z5322 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u45 Z2298 45),Z6258,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7119,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z519,(R (R (R Z4793 u20 20) u84 84) u107 107),Z519,Z519⟩,⟨(R u93 Z1486 93),(R Z5495 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R Z7291 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4958 u103 103),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R Z1736 u36 36),(R Z5739 u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩,⟨Z3818,(R Z7505 u88 88),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7529,(R u65 Z23 65)⟩,⟨(R Z907 u20 20),Z4993,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 Z1854 100),Z5956,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2780,(R Z6712 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z178,(R (R Z4278 u20 20) u84 84),(R Z7683 u88 88),Z178⟩,⟨Z1167,(R (R Z5239 u79 79) u103 103),Z1167,Z1167⟩,⟨Z2146,Z6126,Z2146,Z2146⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6991 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4636 u103 103),(R Z7842 u64 64),(R u16 Z367 16)⟩,⟨Z1374,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1374,Z1374⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,Z7164,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z566 16),Z4852,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5572 u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3633,(R Z7336 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,Z7553,(R u1 Z41 1)⟩,⟨Z980,(R Z5029 u103 103),Z980,Z980⟩,⟨(R Z1920 u103 103),Z6002,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2835 u127 127),(R Z6767 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u14 Z256 14),Z4336,Z7719,(R u14 Z256 14)⟩,⟨Z1205,(R Z5261 u79 79),Z1205,Z1205⟩,⟨Z2184,(R Z6166 u64 64),Z2184,Z2184⟩,⟨(R u60 Z3062 60),(R Z7052 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4738,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R (R Z5398 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2393 45),Z6428,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3433,Z7186,Z3433,Z3433⟩⟩,⟨⟨(R u16 Z584 16),(R (R (R Z4921 u20 20) u79 79) u84 84),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1567 29),Z5645,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3696,(R Z7369 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R Z4090 u103 103),Z7620,Z88⟩,⟨Z1096,(R (R (R Z5196 u20 20) u79 79) u84 84),Z1096,Z1096⟩,⟨(R Z1976 u104 104),Z6046,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,Z6829,Z2867,Z2867⟩⟩,⟨⟨(R Z299 u78 78),(R Z4438 u103 103),(R Z7762 u64 64),(R Z299 u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5292 u79 79) u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2245 60),Z6220,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7089,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z499,(R Z4777 u79 79),Z499,Z499⟩,⟨Z1451,Z5441,Z1451,Z1451⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6466 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3496,Z7262,Z3496,Z3496⟩⟩,⟨⟨Z615,(R (R Z4940 u20 20) u84 84),Z615,Z615⟩,⟨(R (R Z1657 u80 80) u88 88),Z5720,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6638,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3741,Z7490,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4222 u79 79) u103 103),(R (R Z7659 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1141,(R Z5217 u79 79),Z1141,Z1141⟩,⟨(R u40 Z2050 40),Z6084,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u60 Z2962 60),(R Z6916 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4528,Z7820,(R (R Z351 u79 79) u103 103)⟩,⟨Z1345,(R (R Z5331 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u109 Z2314 109),Z6278,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3310,Z7124,Z3310,Z3310⟩⟩,⟨⟨Z528,Z4804,Z528,Z528⟩,⟨(R u93 Z1490 93),(R Z5524 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),Z6498,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7309,Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4964,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u100 Z1752 100),(R Z5796 u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2749,(R Z6672 u64 64),Z2749,Z2749⟩,⟨Z3830,(R Z7509 u88 88),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7515,(R u1 Z4 1)⟩,⟨(R u16 (R u14 Z793 14) 16),Z4974,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1765,(R Z5818 u103 103),Z1765,Z1765⟩,⟨Z2763,Z6682,Z2763,Z2763⟩⟩,⟨⟨Z139,(R Z4240 u79 79),(R Z7671 u88 88),Z139⟩,⟨Z1146,(R Z5224 u79 79),Z1146,Z1146⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6094,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z2990,(R Z6958 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z356,(R Z4592 u103 103),(R Z7829 u64 64),Z356⟩,⟨Z1350,(R (R Z5341 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u109 Z2319 109),(R Z6354 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,Z7138,Z3317,Z3317⟩⟩,⟨⟨Z536,Z4814,Z536,Z536⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6514,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3582,Z7315,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7535,(R u65 Z28 65)⟩,⟨(R Z932 u84 84),Z5000,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5974,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2785,Z6748,Z2785,Z2785⟩⟩,⟨⟨Z194,(R (R Z4288 u20 20) u84 84),Z7694,Z194⟩,⟨Z1187,(R Z5245 u79 79),Z1187,Z1187⟩,⟨Z2155,Z6142,Z2155,Z2155⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7017,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u40 Z372 40),Z4666,(R Z7847 u64 64),(R u40 Z372 40)⟩,⟨Z1388,(R (R Z5371 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6400 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3370,(R Z7169 u64 64),Z3370,Z3370⟩⟩,⟨⟨(R u16 Z572 16),Z4872,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1527 93),Z5601,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z6550,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3644,(R (R Z7342 u64 64) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,Z7559,(R u65 Z62 65)⟩,⟨Z988,(R Z5036 u107 107),Z988,Z988⟩,⟨(R u40 Z1937 40),Z6014,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2840,Z6775,Z2840,Z2840⟩⟩,⟨⟨Z276,Z4350,Z7725,Z276⟩,⟨(R Z1222 u20 20),(R (R Z5277 u79 79) u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2197,(R Z6186 u88 88),Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),Z7061,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z455,Z4744,Z455,Z455⟩,⟨Z1416,(R (R (R Z5406 u20 20) u84 84) u107 107),Z1416,Z1416⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6438,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3458,Z7209,Z3458,Z3458⟩⟩,⟨⟨Z595,(R Z4926 u79 79),Z595,Z595⟩,⟨(R u93 Z1590 93),Z5661,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3716,Z7384,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4102,(R Z7632 u64 64),(R u1 Z99 1)⟩,⟨Z1112,(R (R (R (R Z5202 u20 20) u79 79) u84 84) u107 107),Z1112,Z1112⟩,⟨(R u40 Z1987 40),(R Z6056 u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6865,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z320,Z4454,Z7783,Z320⟩,⟨Z1322,(R (R Z5299 u79 79) u107 107),Z1322,Z1322⟩,⟨(R u60 Z2258 60),(R Z6232 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3207,(R Z7094 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4785 u20 20) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5473 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u49 Z2497 49),(R Z6476 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3506,(R Z7282 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (R Z4946 u20 20) u84 84) u107 107),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5728 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2666 100),(R Z6650 u64 64),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3794,Z7496,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,Z7519,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4982,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2771,Z6694,Z2771,Z2771⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4258 u20 20) u84 84),(R Z7676 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z1153,(R (R Z5229 u79 79) u107 107),Z1153,Z1153⟩,⟨(R u45 Z2090 45),Z6102,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2994 u124 124),(R Z6976 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u40 Z360 40),Z4606,Z7834,(R u40 Z360 40)⟩,⟨Z1356,(R (R Z5348 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u109 Z2323 109),Z6366,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z7153,Z3328,Z3328⟩⟩,⟨⟨(R Z559 u79 79),Z4824,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1499 93),(R Z5553 u107 107),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z6522,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3594,(R Z7319 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3986 u20 20) u84 84),Z7546,(R u65 Z32 65)⟩,⟨Z953,Z5007,Z953,Z953⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5984 u88 88),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u63 Z2796 63),Z6757,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4296 u20 20) u84 84),Z7702,(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R Z5251 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7028,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4704,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1394,(R (R Z5385 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u109 Z2360 109),Z6410,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3384,(R Z7176 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z576 16),(R Z4878 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1533 93),(R Z5619 u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),Z6558,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3651,(R Z7352 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4058 u20 20) u84 84),(R Z7566 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R Z5043 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,Z6022,Z1960,Z1960⟩,⟨(R u40 Z2846 40),(R Z6794 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z289,Z4364,(R Z7740 u64 64),Z289⟩,⟨Z1254,(R Z5281 u79 79),Z1254,Z1254⟩,⟨Z2209,Z6198,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7067 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z472 14),(R (R (R Z4768 u20 20) u79 79) u84 84),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1426 60),Z5422,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2467,(R Z6446 u64 64),Z2467,Z2467⟩,⟨Z3465,(R Z7235 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z605,(R (R Z4931 u79 79) u107 107),Z605,Z605⟩,⟨(R Z1628 u64 64),(R Z5682 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2604 113),Z6596,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3725,Z7389,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4190 u20 20) u79 79) u84 84),(R Z7639 u88 88),(R u1 Z103 1)⟩,⟨Z1120,(R Z5208 u79 79),Z1120,Z1120⟩,⟨(R u40 Z2033 40),Z6064,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2921 113),Z6876,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z325,(R Z4490 u107 107),Z7789,Z325⟩,⟨Z1332,(R (R Z5313 u20 20) u84 84),Z1332,Z1332⟩,⟨(R u100 Z2283 100),(R Z6246 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7114 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4790 u20 20) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5489,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2507 113),(R Z6484 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,(R Z7286 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4952,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R Z1733 u36 36),Z5734,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2708 113),Z6658,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3811,(R Z7501 u88 88),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,Z7525,(R u65 Z20 65)⟩,⟨Z883,Z4986,Z883,Z883⟩,⟨(R u100 Z1848 100),(R Z5858 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2776,Z6704,Z2776,Z2776⟩⟩,⟨⟨Z172,(R (R Z4270 u20 20) u84 84),(R Z7680 u88 88),Z172⟩,⟨Z1160,(R Z5235 u79 79),Z1160,Z1160⟩,⟨(R Z2133 u107 107),Z6118,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2999,Z6982,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z364 16),(R Z4624 u103 103),Z7838,(R u16 Z364 16)⟩,⟨Z1368,(R (R (R Z5357 u20 20) u84 84) u107 107),Z1368,Z1368⟩,⟨(R u109 Z2328 109),Z6380,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7159,Z3339,Z3339⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4836,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5562 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2528 49),(R Z6530 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,Z7330,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,Z7550,(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R Z5023 u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1886 45),Z5992,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2817,Z6762,Z2817,Z2817⟩⟩,⟨⟨Z244,(R (R Z4308 u20 20) u84 84),Z7715,Z244⟩,⟨(R Z1199 u88 88),(R Z5256 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,Z6158,Z2178,Z2178⟩,⟨(R u60 Z3056 60),(R Z7033 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z406,(R (R Z4735 u20 20) u84 84),Z406,Z406⟩,⟨Z1406,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2383 45),Z6422,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3413,Z7183,Z3413,Z3413⟩⟩,⟨⟨Z580,Z4887,Z580,Z580⟩,⟨(R u29 Z1564 29),Z5633,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R Z6566 u64 64),Z2575,Z2575⟩,⟨Z3689,Z7365,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,Z7585,(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5193 u20 20) u79 79) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u104 104),Z6034,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2853,(R Z6824 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z296,(R Z4392 u103 103),Z7759,Z296⟩,⟨(R u93 Z1287 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z6214,Z2215,Z2215⟩,⟨(R (R Z3179 u61 61) u64 64),Z7085,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z488,(R Z4773 u79 79),Z488,Z488⟩,⟨Z1440,(R Z5435 u103 103),Z1440,Z1440⟩,⟨(R Z2484 u80 80),(R Z6456 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3489,Z7245,Z3489,Z3489⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4937 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1654 u88 88),Z5700,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),Z6632,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R Z7394 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4210 u79 79),(R Z7653 u88 88),(R u65 Z117 65)⟩,⟨Z1138,(R (R Z5214 u79 79) u103 103),Z1138,Z1138⟩,⟨(R u40 Z2040 40),Z6078,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2946,(R Z6889 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4520,(R Z7796 u64 64),(R (R Z348 u79 79) u103 103)⟩,⟨Z1337,(R (R Z5323 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u45 Z2306 45),Z6260,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3304,Z7121,Z3304,Z3304⟩⟩,⟨⟨Z522,(R (R Z4794 u20 20) u84 84),Z522,Z522⟩,⟨(R u93 Z1487 93),Z5501,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,(R Z7292 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u16 Z783 16),(R Z4960 u107 107),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u100 Z1749 100),(R Z5741 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2734,Z6666,Z2734,Z2734⟩,⟨Z3821,(R Z7506 u88 88),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7530 u64 64),(R u65 Z24 65)⟩,⟨Z926,(R Z4994 u103 103),Z926,Z926⟩,⟨(R u100 Z1858 100),Z5958,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2781,Z6713,Z2781,Z2781⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4280 u20 20) u84 84),(R (R Z7684 u64 64) u88 88),(R u100 Z180 100)⟩,⟨Z1170,(R Z5240 u79 79),Z1170,Z1170⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨(R u60 Z3007 60),Z6994,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z4644 u103 103),Z7843,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1377,(R (R Z5366 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u45 Z2335 45),Z6390,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3355,Z7165,Z3355,Z3355⟩⟩,⟨⟨Z567,Z4854,Z567,Z567⟩,⟨(R u29 Z1507 29),(R Z5573 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6542,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,(R Z7337 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4018 u103 103),Z7554,(R u1 Z42 1)⟩,⟨(R Z983 u84 84),(R (R Z5030 u103 103) u107 107),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R Z2836 u103 103),Z6768,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4338 u103 103),Z7720,(R u14 Z261 14)⟩,⟨Z1210,(R (R Z5262 u79 79) u107 107),Z1210,Z1210⟩,⟨Z2185,Z6170,Z2185,Z2185⟩,⟨(R u60 Z3066 60),Z7054,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4739,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R (R Z5399 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6430,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3451,(R Z7187 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z585,(R Z4922 u79 79),Z585,Z585⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5655 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,Z7377,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4092 u103 103),(R Z7622 u64 64),(R u1 Z89 1)⟩,⟨Z1101,(R (R (R Z5197 u20 20) u79 79) u84 84),Z1101,Z1101⟩,⟨(R u40 Z1978 40),Z6048,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2868,Z6834,Z2868,Z2868⟩⟩,⟨⟨Z300,Z4442,Z7763,Z300⟩,⟨Z1304,(R Z5293 u79 79),Z1304,Z1304⟩,⟨Z2246,Z6222,Z2246,Z2246⟩,⟨(R Z3183 u61 61),Z7090,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z500,(R Z4779 u79 79),Z500,Z500⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5448 u107 107),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u49 Z2490 49),(R Z6468 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,(R Z7264 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4941 u20 20) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5723,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2626,Z6640,Z2626,Z2626⟩,⟨Z3756,Z7491,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4224 u79 79) u103 103),(R Z7667 u88 88),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R Z5218 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6086,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2965,(R Z6931 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4532 u107 107),Z7821,(R (R Z352 u79 79) u103 103)⟩,⟨Z1346,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1346,Z1346⟩,⟨(R u109 Z2315 109),Z6282,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7125,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z4805 u103 103),Z531,Z531⟩,⟨(R u93 Z1491 93),(R Z5526 u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3570,Z7310,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4970,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u100 Z1753 100),Z5797,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2750,Z6674,Z2750,Z2750⟩,⟨Z3854,(R Z7510 u88 88),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7516,(R u1 Z5 1)⟩,⟨(R u16 Z802 16),Z4975,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R Z1786 u36 36),(R (R Z5823 u103 103) u107 107),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,Z6684,Z2764,Z2764⟩⟩,⟨⟨Z141,(R Z4248 u79 79),(R Z7673 u88 88),Z141⟩,⟨(R Z1147 u88 88),(R Z5226 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z6096,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z2991,(R Z6970 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u40 Z357 40),Z4596,Z7830,(R u40 Z357 40)⟩,⟨Z1353,(R (R Z5343 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u109 Z2320 109),(R Z6356 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,Z7143,Z3318,Z3318⟩⟩,⟨⟨Z537,(R Z4818 u103 103),Z537,Z537⟩,⟨(R u93 Z1496 93),Z5538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),Z6516,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,Z7316,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3976,Z7536,(R u65 Z29 65)⟩,⟨(R Z933 u84 84),(R Z5004 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5978,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2786,Z6750,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4290 u20 20) u84 84) u107 107),(R Z7696 u64 64),(R u1 Z195 1)⟩,⟨Z1190,(R Z5247 u79 79),Z1190,Z1190⟩,⟨Z2156,Z6144,Z2156,Z2156⟩,⟨(R (R Z3047 u124 124) u127 127),Z7022,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4668,(R Z7848 u64 64),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1389,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1389,Z1389⟩,⟨(R u109 Z2356 109),(R Z6402 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,Z7170,Z3373,Z3373⟩⟩,⟨⟨Z573,Z4874,Z573,Z573⟩,⟨(R u93 Z1528 93),(R Z5602 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3645,Z7343,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,Z7562,(R u65 Z63 65)⟩,⟨Z1042,Z5037,Z1042,Z1042⟩,⟨(R u40 Z1940 40),Z6016,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2841,Z6776,Z2841,Z2841⟩⟩,⟨⟨Z277,Z4352,Z7727,Z277⟩,⟨(R Z1224 u20 20),(R Z5278 u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2198,(R Z6188 u88 88),Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),Z7063,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z459,Z4746,Z459,Z459⟩,⟨(R u60 Z1417 60),(R (R Z5408 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2435,Z6440,Z2435,Z2435⟩,⟨Z3460,(R Z7227 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z599,(R Z4928 u79 79),Z599,Z599⟩,⟨Z1606,Z5673,Z1606,Z1606⟩,⟨(R u49 Z2591 49),Z6590,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3718,Z7386,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4104,(R Z7636 u88 88),(R u1 Z100 1)⟩,⟨Z1114,(R (R (R Z5203 u20 20) u79 79) u84 84),Z1114,Z1114⟩,⟨Z1996,Z6058,Z1996,Z1996⟩,⟨(R (R Z2891 u88 88) u104 104),Z6869,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z321,Z4462,Z7785,Z321⟩,⟨Z1327,(R (R Z5301 u79 79) u107 107),Z1327,Z1327⟩,⟨(R Z2264 u36 36),Z6238,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3208,Z7100,Z3208,Z3208⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4786 u20 20) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1468 29),Z5474,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2498 49),(R Z6478 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3527,Z7283,Z3527,Z3527⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4947 u20 20) u84 84),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6652 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3795,Z7497,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7520,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4983 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5845,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2773,Z6696,Z2773,Z2773⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4262 u20 20) u84 84),(R (R Z7677 u64 64) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1154,(R Z5230 u79 79),Z1154,Z1154⟩,⟨(R u109 Z2115 109),Z6106,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),(R Z6978 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z361 16),Z4608,Z7835,(R u16 Z361 16)⟩,⟨Z1358,(R (R Z5350 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z6368,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z7154,Z3333,Z3333⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4827,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1500,Z5554,Z1500,Z1500⟩,⟨(R u49 Z2525 49),Z6524,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,(R Z7320 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3988 u20 20) u84 84),Z7547,(R u65 Z34 65)⟩,⟨(R Z957 u20 20),Z5008,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5986,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2797,Z6759,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4298 u20 20) u84 84),(R Z7704 u64 64),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R (R Z5252 u79 79) u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,Z6152,Z2164,Z2164⟩,⟨(R (R Z3051 u107 107) u127 127),Z7029,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4714,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R (R Z5386 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2361 109),Z6412,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3385,Z7177,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z577 16),(R Z4879 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1535 93),Z5620,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3672,Z7360,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4060 u20 20) u84 84),(R Z7571 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R Z5045 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6024,Z1969,Z1969⟩,⟨Z2847,Z6809,Z2847,Z2847⟩⟩,⟨⟨Z292,Z4386,Z7749,Z292⟩,⟨(R u29 Z1255 29),(R Z5283 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,Z6200,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7082,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z475,(R Z4770 u79 79),Z475,Z475⟩,⟨(R u60 Z1429 60),(R Z5423 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2473,(R Z6450 u88 88),Z2473,Z2473⟩,⟨Z3471,(R (R Z7237 u64 64) u88 88),Z3471,Z3471⟩⟩,⟨⟨Z606,(R Z4932 u79 79),Z606,Z606⟩,⟨Z1639,Z5688,Z1639,Z1639⟩,⟨(R u113 Z2605 113),(R Z6598 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3726,Z7390,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4192 u20 20) u79 79) u84 84),(R Z7640 u88 88),(R u1 Z104 1)⟩,⟨Z1127,(R Z5209 u79 79),Z1127,Z1127⟩,⟨(R u40 Z2034 40),Z6066,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2928 113),(R Z6877 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z329,(R Z4492 u107 107),(R Z7790 u64 64),Z329⟩,⟨Z1333,(R (R Z5318 u20 20) u84 84),Z1333,Z1333⟩,⟨(R u100 Z2286 100),(R Z6248 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7115 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,(R (R (R Z4791 u20 20) u84 84) u103 103),Z512,Z512⟩,⟨(R u93 Z1484 93),Z5490,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R Z6486 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3543,Z7287,Z3543,Z3543⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4953,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R Z1734 u36 36),Z5736,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2713 113),Z6660,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3813,(R Z7502 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,Z7527,(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4987,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1852 100),Z5864,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2777,(R Z6706 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4272 u20 20) u84 84),(R (R Z7681 u64 64) u88 88),(R u100 Z174 100)⟩,⟨Z1161,(R Z5236 u79 79),Z1161,Z1161⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6987,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z365,(R (R Z4628 u103 103) u107 107),(R Z7839 u64 64),Z365⟩,⟨Z1369,(R (R Z5358 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u45 Z2332 45),Z6382,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4850,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u29 Z1504 29),(R Z5564 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R Z6532 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3620,(R Z7331 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R Z7551 u64 64),(R u1 Z38 1)⟩,⟨Z962,Z5025,Z962,Z962⟩,⟨(R u109 Z1905 109),Z5994,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2820,(R Z6763 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z247,Z4314,Z7716,Z247⟩,⟨Z1203,(R Z5259 u79 79),Z1203,Z1203⟩,⟨Z2182,Z6162,Z2182,Z2182⟩,⟨(R u60 Z3060 60),Z7039,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4736,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1407,Z1407⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6424,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3422,Z7184,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z582 16),Z4894,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1565 29),Z5636,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R Z6568 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3690,Z7366,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R Z7604 u64 64),(R u65 Z71 65)⟩,⟨Z1091,(R (R (R Z5194 u20 20) u79 79) u84 84),Z1091,Z1091⟩,⟨(R Z1974 u104 104),Z6036,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2856 40),(R Z6825 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R Z297 u78 78),Z4416,Z7760,(R Z297 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5288 u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2242,Z6216,Z2242,Z2242⟩,⟨(R (R Z3180 u61 61) u64 64),Z7086,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z489,(R Z4775 u79 79),Z489,Z489⟩,⟨Z1442,Z5436,Z1442,Z1442⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6458 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3491,Z7254,Z3491,Z3491⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4938 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5717 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),Z6634,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3737,(R Z7397 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4212 u79 79),(R Z7654 u88 88),(R u65 Z118 65)⟩,⟨Z1139,(R Z5215 u79 79),Z1139,Z1139⟩,⟨(R u40 Z2044 40),Z6080,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u60 Z2958 60),Z6897,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4522 u103 103),Z7818,(R Z349 u103 103)⟩,⟨Z1343,(R (R Z5325 u20 20) u84 84),Z1343,Z1343⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6270,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3305,Z7122,Z3305,Z3305⟩⟩,⟨⟨Z524,(R (R Z4795 u20 20) u84 84),Z524,Z524⟩,⟨(R u93 Z1488 93),Z5504,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3550,Z7307,Z3550,Z3550⟩⟩,⟨⟨(R u16 Z784 16),Z4961,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u100 Z1750 100),Z5745,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2736,Z6668,Z2736,Z2736⟩,⟨Z3823,(R Z7507 u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,Z7532,(R u65 Z25 65)⟩,⟨Z927,Z4995,Z927,Z927⟩,⟨(R u100 Z1859 100),Z5962,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2782,(R Z6719 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z4282 u20 20) u84 84) u103 103),(R (R Z7686 u64 64) u88 88),(R u100 Z182 100)⟩,⟨Z1172,(R (R Z5241 u79 79) u107 107),Z1172,Z1172⟩,⟨Z2151,Z6132,Z2151,Z2151⟩,⟨(R u60 Z3009 60),Z6995,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4652 u107 107),Z7844,(R u40 Z369 40)⟩,⟨Z1380,(R (R (R Z5367 u20 20) u84 84) u107 107),Z1380,Z1380⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6392,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3357,(R Z7166 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z569,Z4857,Z569,Z569⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5579,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2549 113),Z6544,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,(R Z7338 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u103 103),Z7555,(R u1 Z43 1)⟩,⟨(R Z984 u84 84),(R Z5031 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u40 Z1925 40),Z6008,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6770,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4340 u103 103),Z7721,(R u14 Z262 14)⟩,⟨Z1211,(R Z5263 u79 79),Z1211,Z1211⟩,⟨Z2186,Z6178,Z2186,Z2186⟩,⟨(R u60 Z3067 60),Z7055,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4740,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R (R Z5401 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2395 45),Z6432,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3452,Z7202,Z3452,Z3452⟩⟩,⟨⟨Z589,(R Z4923 u79 79),Z589,Z589⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5657 u107 107),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2587 49),Z6582,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,Z7378,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,Z7625,(R u1 Z90 1)⟩,⟨Z1107,(R (R (R Z5199 u20 20) u79 79) u84 84),Z1107,Z1107⟩,⟨(R u40 Z1982 40),Z6050,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2871,Z6835,Z2871,Z2871⟩⟩,⟨⟨Z308,Z4444,Z7776,Z308⟩,⟨Z1307,(R Z5294 u79 79),Z1307,Z1307⟩,⟨(R u60 Z2248 60),Z6224,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3195,Z7091,Z3195,Z3195⟩⟩,⟨⟨Z501,(R Z4780 u79 79),Z501,Z501⟩,⟨(R Z1462 u124 124),Z5449,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2491 49),(R Z6470 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,Z7273,Z3500,Z3500⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4943 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z6644,Z2628,Z2628⟩,⟨Z3763,Z7492,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4228 u79 79),(R Z7668 u88 88),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R Z5220 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6088,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z2979,(R Z6947 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z353,Z4536,Z7823,Z353⟩,⟨Z1347,(R (R (R Z5334 u20 20) u84 84) u107 107),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z6286,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7126,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z532,Z4808,Z532,Z532⟩,⟨(R u93 Z1492 93),Z5527,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,Z7311,Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4971 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u100 Z1754 100),Z5798,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2754,Z6676,Z2754,Z2754⟩,⟨Z3858,(R (R Z7511 u64 64) u88 88),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,Z7517,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4977,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5824 u103 103) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2769,Z6690,Z2769,Z2769⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4254 u20 20) u84 84),(R Z7674 u88 88),(R Z162 u20 20)⟩,⟨Z1148,(R (R Z5227 u79 79) u103 103),Z1148,Z1148⟩,⟨Z2083,(R Z6098 u64 64),Z2083,Z2083⟩,⟨Z2992,(R Z6971 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z358 16),(R Z4600 u107 107),(R Z7832 u64 64),(R u16 Z358 16)⟩,⟨Z1354,(R (R Z5345 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u109 Z2321 109),Z6358,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R Z7144 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z541,Z4819,Z541,Z541⟩,⟨(R u93 Z1497 93),Z5540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6518,Z2522,Z2522⟩,⟨Z3591,Z7317,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u79 79),Z7537,(R u65 Z30 65)⟩,⟨Z934,Z5005,Z934,Z934⟩,⟨(R (R u100 Z1867 100) u104 104),Z5980,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2787,(R Z6752 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z218 u13 13),(R (R (R Z4292 u20 20) u84 84) u107 107),Z7700,(R Z218 u13 13)⟩,⟨Z1192,(R Z5249 u79 79),Z1192,Z1192⟩,⟨Z2157,Z6146,Z2157,Z2157⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7026 u64 64),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z380,(R Z4680 u107 107),Z7849,Z380⟩,⟨Z1391,(R (R Z5383 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u109 Z2357 109),(R Z6404 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R Z7172 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z574,(R Z4876 u103 103),Z574,Z574⟩,⟨(R u93 Z1530 93),Z5606,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3647,Z7348,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4054 u79 79),Z7564,(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z5038,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6018,Z1943,Z1943⟩,⟨(R u40 Z2843 40),Z6777,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z285,Z4354,Z7728,Z285⟩,⟨(R Z1226 u20 20),(R (R Z5279 u79 79) u107 107),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2199,Z6194,Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),Z7064,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4747,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 Z1420 60),(R (R Z5410 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u40 (R u16 Z2450 16) 40),Z6442,(R u40 (R u16 Z2450 16) 40),(R u40 (R u16 Z2450 16) 40)⟩,⟨Z3462,(R Z7233 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z600,(R (R Z4929 u79 79) u103 103),Z600,Z600⟩,⟨(R u16 Z1620 16),(R Z5674 u107 107),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R Z7387 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4108,(R Z7637 u88 88),(R u1 Z101 1)⟩,⟨Z1117,(R (R (R Z5204 u20 20) u79 79) u84 84),Z1117,Z1117⟩,⟨Z2003,Z6060,Z2003,Z2003⟩,⟨(R (R Z2892 u88 88) u104 104),Z6874,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z322,Z4464,(R Z7786 u64 64),Z322⟩,⟨Z1329,(R Z5305 u79 79),Z1329,Z1329⟩,⟨(R u100 Z2279 100),Z6242,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3209,(R Z7106 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z509,(R (R Z4787 u20 20) u84 84),Z509,Z509⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),(R Z6480 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,Z7284,Z3531,Z3531⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4948 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5732 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,Z6654,Z2681,Z2681⟩,⟨Z3799,Z7498,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,Z7522,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4984,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1846 100),Z5848,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2774,(R Z6698 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4265 u20 20) u84 84),(R Z7678 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1155,(R Z5231 u79 79),Z1155,Z1155⟩,⟨(R u109 Z2116 109),Z6114,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),(R Z6979 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4614,(R Z7836 u64 64),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1360,(R (R Z5352 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6374,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7155,Z3335,Z3335⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4830 u103 103),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨(R u29 Z1501 29),Z5555,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z6526,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3596,Z7323,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3994,Z7548,Z35⟩,⟨(R Z958 u20 20),Z5010,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u63 Z2807 63),Z6760,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4300 u20 20) u84 84),Z7712,(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R Z5253 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2176,Z6154,Z2176,Z2176⟩,⟨(R u60 Z3054 60),(R Z7030 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4716,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1396,(R (R Z5388 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u109 Z2363 109),Z6414,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z578 16),(R Z4881 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1553,Z5623,Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z6562,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,(R Z7361 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R Z7576 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5049,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u104 104),(R Z6026 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2850 40),(R Z6818 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z294 u78 78),Z4388,Z7754,(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7083 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4771 u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 Z1432 60),Z5427,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2482 u104 104),(R Z6452 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3472,Z7238,Z3472,Z3472⟩⟩,⟨⟨Z607,(R Z4933 u79 79),Z607,Z607⟩,⟨Z1645,(R Z5693 u107 107),Z1645,Z1645⟩,⟨(R u113 Z2612 113),(R Z6600 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3729,(R Z7391 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4204 u79 79),(R Z7641 u88 88),(R u65 Z115 65)⟩,⟨Z1128,(R Z5211 u79 79),Z1128,Z1128⟩,⟨(R u40 Z2038 40),Z6068,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2933 113),Z6879,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z332,Z4494,Z7791,Z332⟩,⟨Z1335,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1335,Z1335⟩,⟨(R (R Z2291 u107 107) u124 124),Z6254,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7117 u64 64) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4792 u20 20) u84 84),Z518,Z518⟩,⟨(R u93 Z1485 93),(R Z5494 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z6488 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,Z7290,Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4957,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R Z1735 u36 36),(R Z5738 u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2714 113),Z6662,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3816,(R Z7503 u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7528,(R u65 Z22 65)⟩,⟨(R Z906 u20 20),Z4989,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1853 100),Z5954,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2778,(R Z6710 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4277 u20 20) u84 84),(R Z7682 u88 88),(R u100 Z176 100)⟩,⟨Z1165,(R Z5238 u79 79),Z1165,Z1165⟩,⟨Z2145,(R Z6122 u88 88),Z2145,Z2145⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6989,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4630 u103 103),Z7840,(R u40 Z366 40)⟩,⟨Z1370,(R (R Z5364 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6384,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3352,(R Z7162 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z565,(R Z4851 u103 103),Z565,Z565⟩,⟨(R u29 Z1505 29),Z5567,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3632,(R Z7334 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,Z7552,(R u1 Z39 1)⟩,⟨Z979,Z5027,Z979,Z979⟩,⟨(R u109 Z1906 109),Z5996,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6766,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z255 14),Z4334,Z7718,(R u14 Z255 14)⟩,⟨Z1204,(R (R Z5260 u79 79) u103 103),Z1204,Z1204⟩,⟨Z2183,Z6164,Z2183,Z2183⟩,⟨(R u60 Z3061 60),Z7050,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4737,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2386 45),Z6426,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3427,Z7185,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z583 16),Z4899,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5638 u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2577 49),Z6576,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3691,Z7368,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z87,Z4088,Z7614,Z87⟩,⟨Z1095,(R (R (R Z5195 u20 20) u79 79) u84 84),Z1095,Z1095⟩,⟨Z1975,Z6038,Z1975,Z1975⟩,⟨(R u40 Z2859 40),(R Z6827 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z298 u78 78),Z4422,Z7761,(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨(R (R Z3181 u61 61) u64 64),Z7088,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4776 u79 79) u103 103),Z495,Z495⟩,⟨Z1445,Z5438,Z1445,Z1445⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6460 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3495,(R Z7256 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4939 u20 20) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5718,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6636,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3739,(R Z7489 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4220 u79 79),(R Z7658 u88 88),(R u65 Z125 65)⟩,⟨Z1140,(R (R Z5216 u79 79) u107 107),Z1140,Z1140⟩,⟨(R u40 Z2046 40),Z6082,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u60 Z2959 60),Z6899,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4524 u103 103),Z7819,(R (R Z350 u79 79) u103 103)⟩,⟨Z1344,(R (R Z5328 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z6274,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3306,Z7123,Z3306,Z3306⟩⟩,⟨⟨Z525,(R (R Z4797 u20 20) u84 84),Z525,Z525⟩,⟨(R u93 Z1489 93),Z5516,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,(R Z7308 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u16 Z787 16),Z4962,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u100 Z1751 100),(R Z5792 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2748,(R Z6670 u64 64),Z2748,Z2748⟩,⟨Z3824,(R Z7508 u88 88),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,Z7533,(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R Z4996 u107 107),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1860 100),Z5964,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2783,(R Z6736 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z4284 u20 20) u84 84) u103 103),(R (R Z7687 u64 64) u88 88),(R u100 Z185 100)⟩,⟨Z1174,(R Z5242 u79 79),Z1174,Z1174⟩,⟨Z2152,Z6134,Z2152,Z2152⟩,⟨(R u63 Z3012 63),(R Z7000 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u16 Z370 16),Z4654,(R Z7845 u64 64),(R u16 Z370 16)⟩,⟨Z1382,(R (R Z5368 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u45 Z2337 45),Z6394,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3359,Z7167,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z570 16),(R Z4868 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1509 29),Z5589,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z6546,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3641,(R Z7339 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4028 u107 107),(R Z7556 u64 64),(R u1 Z44 1)⟩,⟨(R Z985 u84 84),(R Z5032 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z1935 40),Z6010,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6772,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z267 14),Z4342,(R Z7722 u64 64),(R u14 Z267 14)⟩,⟨Z1216,(R Z5264 u79 79),Z1216,Z1216⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨(R u60 Z3068 60),(R Z7056 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4742,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R (R Z5403 u20 20) u84 84) u107 107),Z1412,Z1412⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6434,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3454,(R Z7203 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z593,(R Z4924 u79 79),Z593,Z593⟩,⟨(R u93 Z1580 93),Z5658,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,Z7379,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4096,Z7627,(R u1 Z91 1)⟩,⟨Z1108,(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),Z1108,Z1108⟩,⟨(R u40 Z1983 40),Z6052,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2877,Z6836,Z2877,Z2877⟩⟩,⟨⟨Z309,(R Z4446 u107 107),Z7777,Z309⟩,⟨Z1315,(R Z5296 u79 79),Z1315,Z1315⟩,⟨(R u60 Z2252 60),Z6228,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3198,Z7092,Z3198,Z3198⟩⟩,⟨⟨Z505,(R Z4782 u79 79),Z505,Z505⟩,⟨(R (R Z1463 u84 84) u124 124),Z5450,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u49 Z2493 49),(R Z6472 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3501,Z7279,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4944 u20 20) u84 84) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5726 u103 103) u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6646,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3765,Z7494,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4232 u79 79) u107 107),(R Z7669 u88 88),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R Z5222 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6090,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z2982,Z6948,Z2982,Z2982⟩⟩,⟨⟨Z354,Z4540,Z7825,Z354⟩,⟨Z1348,(R (R Z5335 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z6288,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7127 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z533,Z4809,Z533,Z533⟩,⟨(R u93 Z1493 93),Z5533,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6510,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3574,Z7313,Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4972,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1756,(R Z5802 u107 107),Z1756,Z1756⟩,⟨Z2757,Z6678,Z2757,Z2757⟩,⟨Z3859,Z7512,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36224 ok36224)
