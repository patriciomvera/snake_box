import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s32764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 117661435084876) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 107762541953032) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 891820483057057800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 783718703803252752) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 95668786495534) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 85222217744406) (lf 15906480325) (lf 15906480325)) (node (lf 16309182643) (lf 9003074035555431710734) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 774702703623634968) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 94565516771372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 1130511270958104632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720439936224313406) (lf 1044943972181000224) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 31337759301641) (lf 14228455508) (lf 31337759301641) (lf 31337759301641)) (node (lf 499739) (lf 8265105214304626065460) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 140754334629998) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 8781695123058330501190) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 13087653934) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 15033303136) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276964839618) (lf 698136016963354636) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906726059) (lf 1108013059601661960) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 819734302253563920) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485265) (lf 105564391194688) (lf 3154485265) (lf 3154485265)) (node (lf 15101173905) (lf 107762541953056) (lf 15101173905) (lf 15101173905)) (node (lf 1135041812513980628) (lf 1107966880112705556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235077) (lf 7527091320773662916632) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 1135001672419770412) (lf 101717107957927) (lf 101717107957927)) (node (lf 794697) (lf 1044942876092203076) (lf 794697) (lf 794697)) (node (lf 3383707) (lf 140753461166112) (lf 3383707) (lf 3383707))) (node (node (lf 12349284500) (lf 138550008840236) (lf 12349284500) (lf 12349284500)) (node (lf 1400987) (lf 8265105215404137693238) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 891790796242665480) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 9076897090125446414440) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 878301994572759086) (lf 11074183301) (lf 11074183301)) (node (lf 127555698237606) (lf 783713201815928862) (lf 127555698237606) (lf 127555698237606)) (node (lf 1035945575395639430) (lf 1130534357749841932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598604) (lf 7305649320498383061004) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 43433863667727) (lf 94568200896536) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 1008922876038611028) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 747687708499165220) (lf 5704818709) (lf 5704818709)) (node (lf 135805122822326) (lf 7305658333195195957270) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47832447049751) (lf 954846689524039704) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 864786793483468846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1071965573368102982) (lf 2056415) (lf 2056415)) (node (lf 3522835) (lf 1153029267886997542) (lf 3522835) (lf 3522835))) (node (node (lf 999886538786652302) (lf 12080234548) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 1135023662652096584) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 747680004065902600) (lf 7852564549) (lf 7852564549)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 86868935426078) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 1098963530759962638) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 7231862345302922264590) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908614) (lf 711652308840333336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740181) (lf 8264952087519248678956) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667591) (lf 1130511269750145062) (lf 7986667591) (lf 7986667591)) (node (lf 2072701) (lf 1107976775717404704) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 10603790366) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 1008901981559586862) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305037) (lf 140753058881640) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 1153052358839484472) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919787536) (lf 112163071557696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819292319) (lf 1135023662652325972) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 135247849324552) (lf 7047274535) (lf 7047274535)) (lf 3342697)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 8412526040113757855906) (lf 14227767374) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 127553751547912) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 1098986069003108360) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 6420241635954756255760) (lf 13624270987) (lf 13624270987)) (node (lf 7449468943) (lf 1008901985317683246) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415253) (lf 9076897040647423164430) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161191059) (lf 9297933715856727310360) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 8265060173910305767468) (lf 31339772796951) (lf 31339772796951)) (node (lf 712789) (lf 1130531062167699512) (lf 712789) (lf 712789)) (node (lf 141304157438144) (lf 140750776483872) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759285257) (lf 16912810108) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 7896071254737473241142) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348640) (lf 639588113840177160) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277113) (lf 9003074066341757288518) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 1597512) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 783718704742776862) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 738675560435449868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722712141) (lf 1108015258624950280) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 774698310208405636) (lf 864770300809052176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583686673) (lf 11274928200) (lf 7583686673) (lf 7583686673)) (node (lf 1835152) (lf 138004279394336) (lf 1835152) (lf 1835152)) (node (lf 1135041811574325428) (lf 8781541973183208931348) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954846693886673028) (lf 864774696171208728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505339063) (lf 7896017207143898185774) (lf 135802505339063) (lf 135802505339063)) (node (lf 761931) (lf 1071964473856475204) (lf 761931) (lf 761931)) (node (lf 3260681) (lf 7305793448880598712356) (lf 3260681) (lf 3260681))) (node (node (lf 221195) (lf 11677532206) (lf 221195) (lf 221195)) (node (lf 1548349) (lf 105560633049152) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1098956382188716040) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 9076870070726705397868) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 756688309945827344) (lf 1105927) (lf 1105927)) (node (lf 3154468875) (lf 819741998432305182) (lf 3154468875) (lf 3154468875)) (node (lf 7047028807) (lf 698139315632504846) (lf 7047028807) (lf 7047028807)) (node (lf 9298226494919463764140) (lf 8707754992490189996044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81605370723245044590043142) (lf 105563317338136) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16308953267) (lf 1135024765116842070) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913337) (lf 8707908120375079010326) (lf 7986913337) (lf 7986913337))) (node (node (lf 84023517546408279781031942) (lf 7896161310237346398232) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558581) (lf 95665028399150) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1107994370387132486) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 1153049059096592422) (lf 3277079) (lf 3277079))) (node (node (lf 18144022437905) (lf 12080513076) (lf 18144022437905) (lf 18144022437905)) (node (lf 4362592287) (lf 112157702864972) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 1071939182068416520) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 9664315408) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 9298167906335885885470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 738675560972320788) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 8781478919489890746382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143082831885) (lf 9297870665461944008728) (lf 18143082831885) (lf 18143082831885)) (node (lf 103916265447589) (lf 819749695013699628) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1130531060959739942) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436585126035516) (lf 1062950674377408544) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107875993) (lf 8264961099116549947444) (lf 101717107875993) (lf 101717107875993)) (node (lf 16980353229) (lf 1099008061853302892) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 8707755023276515573828) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 123158187999296) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 137998104625160) (lf 4362592313) (lf 4362592313)) (node (lf 7986798631) (lf 1062939679260966920) (lf 7986798631) (lf 7986798631)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 16912449614) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 130852286480392) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542568) (lf 1062958370958917640) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 42334217707533) (lf 774698308261478416) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 954862088324022324) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330887) (lf 1062934734277804054) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727329169461) (lf 738671705165398036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 783709903281045528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 94565516820524) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 1098979474550980664) (lf 6510272537) (lf 6510272537)) (node (lf 3162371) (lf 1108013059601661984) (lf 3162371) (lf 3162371))) (node (node (lf 2214797321) (lf 105564659515436) (lf 2214797321) (lf 2214797321)) (node (lf 2056381) (lf 100060793208886) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 891789696731021320) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 9076870049835984470086) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 878296495940796446) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 1008898686111711262) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435608825863) (lf 882790748511567884) (lf 43435608825863) (lf 43435608825863)) (node (lf 68726792233005) (lf 140753863868424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 918813496337596432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583834129) (lf 11275206728) (lf 7583834129) (lf 7583834129)) (node (lf 14430150867) (lf 138004682096672) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 9003083046053221351444) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087250813060) (lf 8265006119719660945432) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 100617327796375) (lf 7822239238048180518958) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955020955674) (lf 1107993270875504708) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3457291) (lf 8707755005684329529380) (lf 3457291) (lf 3457291))) (node (node (lf 1302559) (lf 117659421818926) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 105560633098304) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 882786895388639240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 9076897093423981297774) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764803079) (lf 684626313029550096) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 8265006123018195828766) (lf 11745452171) (lf 11745452171)) (node (lf 4899512329) (lf 882790748645785614) (lf 4899512329) (lf 4899512329)) (node (lf 7584211023) (lf 1153052355886694412) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387271) (lf 116558433779736) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 6715398563727063498796) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1062939682415673380) (lf 134704470204565) (lf 134704470204565)) (node (lf 958569) (lf 882795691481792544) (lf 958569) (lf 958569))) (node (node (lf 87421443301511) (lf 9298122867041077215256) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 918829989012013102) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1062977065811017832) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 1153052357631524902) (lf 3490079) (lf 3490079))) (node (node (lf 53328528793617) (lf 112162400469046) (lf 53328528793617) (lf 53328528793617)) (node (lf 516151) (lf 1008918474234003532) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 91262015504392) (lf 15906676933) (lf 15906676933)) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 9664593936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 94569274867756) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124504285601153036) (lf 1130511268542185492) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 8560172033800502018062) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731791) (lf 864783497632940056) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 819749697698054188) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130534359494672422) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 140749836845088) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7896026205551422750854) (lf 11544100908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288604825) (lf 954862082686779444) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338079) (lf 1130538762238869612) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 8707908145663846449220) (lf 3391789) (lf 3391789))) (node (node (lf 10773132750418740527108) (lf 639048) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197728441) (lf 85222217662472) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 891803990382395400) (lf 15638257863) (lf 15638257863)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 135250333057032) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 140750776483848) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270329483274) (lf 783705505234534416) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071961176664260750) (lf 963870387090407478) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423038629232654) (lf 90170355646496) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664461525) (lf 891794094777696276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516071190675) (lf 6715425574329711493144) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 8265105209906579554348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794709) (lf 140749837656120) (lf 794709) (lf 794709)) (node (lf 3449251) (lf 1108015258624950304) (lf 3449251) (lf 3449251))) (node (node (lf 101165338640532) (lf 116559775957036) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056383) (lf 7896125297933001785398) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1107962482066030600) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 9076861061328427384936) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 878297596391964716) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513444) (lf 8264916051025648255006) (lf 101166412513444) (lf 101166412513444)) (node (lf 127008023044231) (lf 1044920335097200652) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590605) (lf 1062926485121400844) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 1008885488885170192) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369155863667114000) (lf 1135019267558703180) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 14430134419) (lf 135250333057056) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 1071939182068498454) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447000599) (lf 963853888912949272) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 864786790799114286) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1044943975603830854) (lf 2056413) (lf 2056413)) (node (lf 3293453) (lf 1153052357497307172) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798350) (lf 100067638165556) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953559213) (lf 1135012667536048192) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 1071938082556772360) (lf 7047258181) (lf 7047258181)) (lf 3408207))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 86868935376926) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1130531059349127182) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 1071934784021987342) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 138548666662936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 8264925065921484406828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098995421161226388) (lf 1107975678689460260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693418338862825528) (lf 140748494503968) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118207768879239) (lf 95668115193886) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 95665028448302) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 1099005862830047336) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 9076843020541638803512) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575607) (lf 117655261069390) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 127550328406024) (lf 15369543845) (lf 15369543845)) (lf 3309923))) (node (node (node (lf 1138699) (lf 711647910793822224) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 1008900885806055468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980237) (lf 1062934734143586324) (lf 13758980237) (lf 13758980237)) (node (lf 16443662547) (lf 9003056021156922195982) (lf 16443662547) (lf 16443662547))) (node (node (lf 2214731785) (lf 1008898685709058072) (lf 2214731785) (lf 2214731785)) (node (lf 6936804533563976614036) (lf 7896071249239915102252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 1130538757541249062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652382) (lf 1071964470836232224) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1677910037) (lf 12886278208) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495894168) (lf 918833287546896436) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778319) (lf 1108016358136594459) (lf 778319) (lf 778319)) (node (lf 3309873) (lf 9076861041537218084932) (lf 3309873) (lf 3309873))) (node (node (lf 99517413531813) (lf 917576) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922748) (lf 137999715434504) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911015) (lf 882806686598234120) (lf 16040911015) (lf 16040911015)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 123158993305676) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 138001863180296) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1044942872669356040) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 864783497096069136) (lf 11476770955) (lf 11476770955)) (node (lf 3154468903) (lf 95668786544686) (lf 3154468903) (lf 3154468903)) (node (lf 13758931085) (lf 738675561106538518) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056519836713138) (lf 9076861011850404134926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82814444134824463330082835) (lf 7895981166252251250712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 1135001672419442732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 891813891691561016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 1062958370958917664) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1677910025) (lf 14362673238) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 963869283820683316) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 140754334679156) (lf 14967038111) (lf 14967038111)) (node (lf 3408183) (lf 9076843028238220197958) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 12214362166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 138553498501216) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284410613892) (lf 698139315498287116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040943819) (lf 140753058463752) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 864770298527350800) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583686701) (lf 1008911880922333248) (lf 7583686701) (lf 7583686701)) (node (lf 1835212) (lf 108862053597216) (lf 1835212) (lf 1835212)) (node (lf 1135041812513980596) (lf 140747420729364) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136316053) (lf 819738700300075032) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 810743595270570030) (lf 101717107957911) (lf 101717107957911)) (node (lf 794649) (lf 1130531062973005892) (lf 794649) (lf 794649)) (node (lf 3178761) (lf 1108019656671526944) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 98967723868206) (lf 1269787) (lf 1269787)) (node (lf 2056363) (lf 963870383332311094) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 1044913185854963720) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 1153055660595642472) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 107214061568046) (lf 13221666949) (lf 13221666949)) (node (lf 127555698237604) (lf 8264925058224903012382) (lf 127555698237604) (lf 127555698237604)) (node (lf 4899528773) (lf 1098963530625744908) (lf 4899528773) (lf 4899528773)) (node (lf 1135037413930598572) (lf 8560117989505461846028) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81604190059559036492267526) (lf 95667712540696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 1135023665605214292) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 828752501791981604) (lf 7852433429) (lf 7852433429)) (node (lf 1112522164304265398) (lf 8781478923887937257494) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84022336846697872777953286) (lf 963853888912998424) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 95662746697774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1130534361642156102) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 8560181054193896308774) (lf 3195157) (lf 3195157))) (node (node (lf 999903581552459926) (lf 116560312827956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 1008923970718318664) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 891795194289242120) (lf 7852564517) (lf 7852564517)) (lf 3473755))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 1134993975838097438) (lf 7315234853) (lf 7315234853)) (node (lf 15772246155) (lf 1107970730014720014) (lf 15772246155) (lf 15772246155)) (node (lf 16040935598) (lf 7231871352502177021966) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206178758790) (lf 7526983234382605828120) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 810742498443296812) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839052823) (lf 891803996086911014) (lf 5839052823) (lf 5839052823)) (node (lf 1711436585663037532) (lf 882806686598234144) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118208171532423) (lf 112160789856286) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 9298167915131978907694) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 140754334580840) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 9076897063737167347768) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 12885540928) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 1008923971792142422) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 17180131336) (lf 7449927751) (lf 7449927751)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 14362001486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 138004279394312) (lf 1728707) (lf 1728707)) (node (lf 15638249700) (lf 1107993268392067080) (lf 15638249700) (lf 15638249700))) (node (node (lf 13624500363) (lf 6715389541134645952528) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 95668786823214) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 891797948437413910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 675621310113693716) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 6641611576436974796824) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 918828889500385324) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167513) (lf 1062950677531951160) (lf 5839167513) (lf 5839167513)) (node (lf 141304157438144) (lf 1062977062656868384) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1677893641) (lf 95669054717996) (lf 1677893641) (lf 1677893641)) (node (lf 1548467) (lf 8265006136212335362102) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 675616911396012040) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 9076861042636729712710) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 639043) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 864783498035593246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 747682759690207244) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 140753326931976) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918813498284261508) (lf 79170072281104) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362444817) (lf 116559507521608) (lf 4362444817) (lf 4362444817)) (node (lf 1728595) (lf 129752774836256) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 7527136356769936703512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107859607) (lf 8264952088618760306734) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 1130534361507938372) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 8707745998485074772004) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 7896125303430559924288) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 675621309442588680) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 1153052362329145452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 6346364587667236257808) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 819742001116659742) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 698140415144149006) (lf 4899528713) (lf 4899528713)) (node (lf 1135037413527748780) (lf 9003056020057410568204) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87420906365067) (lf 10201137176) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 123156577517664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319253) (lf 1130512369127571492) (lf 134704470319253) (lf 134704470319253)) (node (lf 974953) (lf 8781695096670051434518) (lf 974953) (lf 974953))) (node (node (lf 87421443301523) (lf 8265096191712208519192) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 1135002771931070510) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 1130538759688732742) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 8781713119864653971494) (lf 3359007) (lf 3359007))) (node (node (lf 35736342749209) (lf 138550545711156) (lf 35736342749209) (lf 35736342749209)) (node (lf 532543) (lf 1135019264605536332) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 1098960780235292680) (lf 15638241477) (lf 15638241477)) (lf 3375457))) (node (node (node (lf 891803995751956615) (lf 116557896908816) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 130303739125925) (lf 1134993975838375966) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153092) (lf 747682760227078164) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211053) (lf 9002839848374808018958) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973581) (lf 783718704340123672) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 7527091331768779194412) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1062940781927301158) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088509751603462204) (lf 1071957873766367264) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7896026205551489900690) (lf 123155906297886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703145) (lf 819754095744565300) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8781541999571487998020) (lf 3260711) (lf 3260711))) (node (node (lf 1400995) (lf 12885819456) (lf 1400995) (lf 1400995)) (node (lf 4362543137) (lf 85221680726024) (lf 4362543137) (lf 4362543137)) (node (lf 6912794663) (lf 1098968476816801800) (lf 6912794663) (lf 6912794663)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 117661971955796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 138004682096648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638249640) (lf 1071965570347876360) (lf 15638249640) (lf 15638249640))) (node (node (lf 9887652990688889487364) (lf 9297933711458680799248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 1008905283852566580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232104501263) (lf 1071941933532561430) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664576213) (lf 747678904554356756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 7895990173451506008088) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1135001672419491884) (lf 65424633258007) (lf 65424633258007)) (node (lf 712777) (lf 1130537659237564472) (lf 712777) (lf 712777)) (node (lf 3187075) (lf 140753058463776) (lf 3187075) (lf 3187075))) (node (node (lf 3825475609) (lf 11543314476) (lf 3825475609) (lf 3825475609)) (node (lf 1564851) (lf 963870381587365942) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 1044912086343319560) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1153052359779008582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 100066832859171) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 92369580851230) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 1130511268005314572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016382146554406048989228) (lf 140753998102536) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401540) (lf 9298077826646756917264) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474180087824) (lf 138549740404808) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 16309199059) (lf 134150821412896) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 9076870022348193775636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 864774698855563288) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 7896026214343152943150) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 1130538759554515012) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8781541981979301953572) (lf 3178765) (lf 3178765))) (node (node (lf 18144022421519) (lf 123156980039726) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107765) (lf 963875880890449984) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 891794094777597960) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 1153056760509939822) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 684626313432203280) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 864777997390446622) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 1130511268139532302) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 7231799294908138962958) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 117657945423896) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 783720897994670124) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 1071946881670430756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852597305) (lf 1062939679260966944) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985504407) (lf 1134990677303492632) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 954858784151945262) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 1130533264412213352) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 7305793459875714990136) (lf 3522847) (lf 3522847))) (node (node (lf 53330676293663) (lf 12214452278) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 9298167931624653324364) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 101158828113928) (lf 15906676901) (lf 15906676901)) (lf 3539297))) (node (node (node (lf 9740205143286557491204) (lf 138548129792016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 918828893258481708) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601103884) (lf 891797948303196180) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1990771) (lf 8707745986390446866446) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 92369177870360) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702591025301) (lf 9297978762848117375020) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 1098969578946330662) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 891820483057057824) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 11678318638) (lf 1253401) (lf 1253401)) (node (lf 864792845495992488) (lf 1008905279020531764) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054863) (lf 140754334613612) (lf 6376054863) (lf 6376054863)) (node (lf 3178801) (lf 8781695121958818873412) (lf 3178801) (lf 3178801))) (node (node (lf 10773348927599370608674) (lf 14227767368) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115624304824) (lf 10402136072) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 1062940778772611080) (lf 15638257831) (lf 15638257831)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 1376419) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 123159664394326) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 138005219033096) (lf 125908377247941) (lf 125908377247941)) (node (lf 13355938164705535279146) (lf 1062977062656868360) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9887797121270329483268) (lf 783705507516235792) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176664227982) (lf 1008906383364194358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920480632667160590) (lf 91269867290656) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104664461493) (lf 1062930883167911956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108257235091) (lf 7084360455804573614104) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 963864885774172204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696393) (lf 140754334187576) (lf 696393) (lf 696393)) (node (lf 3482023) (lf 140753326932000) (lf 3482023) (lf 3482023))) (node (node (lf 10268885140) (lf 117659287601196) (lf 10268885140) (lf 10268885140)) (node (lf 1466539) (lf 918834387058524214) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 78067473170440) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1153051262549065832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 810742495423397932) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 774706004842872862) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 126458200121538) (lf 1130531059214909452) (lf 126458200121538) (lf 126458200121538)) (node (lf 139104127590573) (lf 1098955282677235724) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863553039) (lf 1134986279256981520) (lf 43433863553039) (lf 43433863553039)) (node (lf 3691421747) (lf 123156577386574) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 138005219033120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805928259766) (lf 1107967979624333334) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 30238650327059) (lf 1008889885857742872) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 864786791201767470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 1130531063107223622) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 7305793449980110340134) (lf 3162383) (lf 3162383))) (node (node (lf 86441664369572064459407374) (lf 105565196386356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 112157702848584) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 140747420631048) (lf 7047258149) (lf 7047258149)) (lf 3457359))) (node (node (node (lf 4764917767) (lf 11275468816) (lf 4764917767) (lf 4764917767)) (node (lf 3020251173) (lf 918821192918990878) (lf 3020251173) (lf 3020251173)) (node (lf 7181279307) (lf 1062934733740933134) (lf 7181279307) (lf 7181279307)) (node (lf 110620845065368920025317422) (lf 1098956382188863502) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 711647915559436422) (lf 756691609017630744) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 783720900679024684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 140748495478820) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072827) (lf 882796790993436704) (lf 2072827) (lf 2072827))) (node (node (lf 118209782161559) (lf 98966650126366) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 7896161322331974303790) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 1130537662458789992) (lf 8389369941) (lf 8389369941)) (node (lf 3277089) (lf 9003074058645175894072) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293649) (lf 12214730806) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 123152819290190) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 129749620097032) (lf 1892455) (lf 1892455)) (lf 3178857))) (node (node (node (lf 1006739467) (lf 711647911196475408) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674252) (lf 94569275195436) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 1071938082556829716) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 9076842997451894620174) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 92369178198040) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 864785693971841068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 140748629696550) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652350) (lf 1098986069003108384) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143619768329) (lf 1376328) (lf 18143619768329) (lf 18143619768329)) (node (lf 864792845361676440) (lf 98963563331636) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6375989279) (lf 1108016360619688046) (lf 6375989279) (lf 6375989279)) (node (lf 3195187) (lf 1153051260133146692) (lf 3195187) (lf 3195187))) (node (node (lf 95119098552453) (lf 16912449608) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922744) (lf 91269867290632) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781959) (lf 891813885987192840) (lf 16577781959) (lf 16577781959)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 13691125836) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 108862053597192) (lf 1614019) (lf 1614019)) (node (lf 7584161895) (lf 1062957271447273480) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624254603) (lf 92368640999440) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 954858789789138990) (lf 3154436111) (lf 3154436111)) (node (lf 15906480269) (lf 747682760361295894) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 9003083042754686468110) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 8264916047727113371672) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 918828887218683948) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 1130512370469748792) (lf 6510272597) (lf 6510272597)) (node (lf 17249042656) (lf 1071965570347876384) (lf 17249042656) (lf 17249042656))) (node (node (lf 18143619751945) (lf 15033761888) (lf 18143619751945) (lf 18143619751945)) (node (lf 417835) (lf 9298167918430513791028) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 140753998405750) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 1153049061244076102) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 1335368) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 16912449648) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026932878448541828) (lf 698140415009931276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234301610) (lf 1071986461069115400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 7822284257551779889168) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362461201) (lf 105564391473216) (lf 4362461201) (lf 4362461201)) (node (lf 1671312) (lf 138001997414432) (lf 1671312) (lf 1671312)) (node (lf 1135041812513849524) (lf 8781388850795878055956) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283269) (lf 7896026202248525037592) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669491) (lf 810743595673223214) (lf 135802102669491) (lf 135802102669491)) (node (lf 598041) (lf 1062957274601717828) (lf 598041) (lf 598041)) (node (lf 3211529) (lf 140753863868448) (lf 3211529) (lf 3211529))) (node (node (lf 253979) (lf 100067235512366) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 1008906379606097974) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 1062927584632881160) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 1153056760107286632) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 783713204097630238) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1107970729880502284) (lf 57729259987013) (lf 57729259987013)) (node (lf 1067481769849749676) (lf 9002839847275296391180) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81605370723237347941498886) (lf 98966247473176) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 1008923975550238806) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 882795697320525860) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 9076626829067826954262) (lf 7986913385) (lf 7986913385))) (node (node (lf 84023517438318590189256710) (lf 83570400542744) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 963865983540854830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1098987171132375110) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 8781541983078813581350) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459918) (lf 117659824472116) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 117655261069384) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 1044917583901540360) (lf 6778560549) (lf 6778560549)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 963857189192777758) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 698140415546802196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040902830) (lf 1153012773601722382) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 711652309242986520) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667543) (lf 1130512369261789222) (lf 7986667543) (lf 7986667543)) (node (lf 1711436585663037500) (lf 891813885987192864) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782210711) (lf 10603839518) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 1135002771931398190) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832804045) (lf 1071986464089030764) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 1153056756886061112) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 116561118134336) (lf 319523) (lf 319523)) (node (lf 864796144030826654) (lf 1135030259722092640) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927719) (lf 882795691481792520) (lf 7449927719) (lf 7449927719)) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 15033172046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 129752774836232) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 140750642249736) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7453250302387237781643) (lf 7084324422609508073488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 864790095776448564) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 1044920335768289302) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566517) (lf 8707538824106122330132) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 7084333434206809341976) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 9298077842039919706156) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272585) (lf 1071957876786708536) (lf 6510272585) (lf 6510272585)) (node (lf 17248813248) (lf 1071984262045827104) (lf 17248813248) (lf 17248813248))) (node (node (lf 3825410069) (lf 98967589650476) (lf 3825410069) (lf 3825410069)) (node (lf 1548459) (lf 864791191529979958) (lf 1548459) (lf 1548459)) (node (lf 17248821469) (lf 76967961526280) (lf 17248821469) (lf 17248821469)) (node (lf 3391803) (lf 1153051260267364422) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 92369580523550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 1130494775330652172) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 1108016358136594440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046280383705464964) (lf 79172353982480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583834157) (lf 117659019165768) (lf 7583834157) (lf 7583834157)) (node (lf 5839167571) (lf 130849265942555) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 8781695095570539806740) (lf 974935) (lf 974935))) (node (node (lf 7822230218758660702340) (lf 864774696573861912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 810743597954924590) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 1098986071620747332) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 9002893903664964468772) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 11677581358) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 918839884616663104) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 81366008102920) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 9076897092324469669996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 6420151563962208682000) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 864777994706092062) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 738675560569667598) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1153049057351761932) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 112160387203096) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 138549740404848) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1044925283906158628) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815033) (lf 1153049058022850582) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834835) (lf 9298113859841822457880) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 918829986730311726) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 140750777180230) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 9076861025044543668262) (lf 3440927) (lf 3440927))) (node (node (lf 53328528793625) (lf 105565330604086) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228309039) (lf 954875278705459276) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 140747554865160) (lf 15638241445) (lf 15638241445)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125901) (lf 783720904437121068) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 828747553519894548) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211049) (lf 9076626824669780443150) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143082831881) (lf 810740302104395800) (lf 18143082831881) (lf 18143082831881)) (node (lf 134702859493557) (lf 7896026213243641315372) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 1130533259983028262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719085) (lf 1098979471933243424) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026202252887867526) (lf 10604118046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 8265006135112823734324) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338127) (lf 1108015258624950299) (lf 6510338127) (lf 6510338127)) (node (lf 3309863) (lf 9002902928456405270596) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 138551351017536) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568160) (lf 137998238859272) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 140748494503944) (lf 16040927463) (lf 16040927463)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 123159530176596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 134150821412872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638233256) (lf 1098987168514752520) (lf 15638233256) (lf 15638233256))) (node (node (lf 9887797105876965343236) (lf 7084333429808762830864) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260774) (lf 1135006073419169844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 1098963531296833558) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 828743699054985236) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801155093) (lf 783709905562746904) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 954857686519414828) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839069209) (lf 1107986671322202139) (lf 5839069209) (lf 5839069209)) (node (lf 3195139) (lf 1071986461069115424) (lf 3195139) (lf 3195139))) (node (node (lf 3825410057) (lf 112161729380396) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 1008906378532159542) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 1062926485121237000) (lf 843843) (lf 843843)) (node (lf 3375425) (lf 1153056757825585222) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 11275624520) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 1134999475678314526) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 891797947766325260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639757) (lf 639588115048153100) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 1008885487811280912) (lf 1171471) (lf 1171471)) (node (lf 1369155862459154448) (lf 963882481718313036) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14295916691) (lf 138005084799008) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 1044917583901622294) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650343447) (lf 9298023787849274884120) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 8264961095818015064110) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 140750642962500) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 1153049058962374692) (lf 3195149) (lf 3195149))) (node (node (lf 86441664234464075638292494) (lf 11677859886) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8389107757) (lf 9298122889031309770816) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 1044916484389896200) (lf 7315726437) (lf 7315726437)) (node (lf 3490125) (lf 1153056760912593012) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 7822104113566684741648) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 86866653675550) (lf 15771984011) (lf 15771984011)) (node (lf 7047028745) (lf 891797947900542990) (lf 7047028745) (lf 7047028745)) (node (lf 62129856700463) (lf 747675606019473422) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 123155503644696) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 7822203208151649861676) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 1130534359360454692) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958521) (lf 1071946878649925664) (lf 958521) (lf 958521))) (node (node (lf 118208171548823) (lf 11275583518) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 963865983540903982) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 1071984265065775208) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 8781695115361749106744) (lf 3178785) (lf 3178785))) (node (node (lf 35736342700049) (lf 116560447045686) (lf 35736342700049) (lf 35736342700049)) (node (lf 516143) (lf 1135019264605814860) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 107756703186952) (lf 16443547845) (lf 16443547845)) (lf 3162467))) (node (node (node (lf 9740205143287027277830) (lf 6715326490739862650896) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846771849111306380) (lf 94569274916908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980293) (lf 1044920335634071572) (lf 13758980293) (lf 13758980293)) (node (lf 7986913395) (lf 8781532962685419290638) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957193) (lf 92369177919512) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 7527136367765052981292) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 1130537658029604902) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 1044942872669356064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143619768341) (lf 12080971828) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845495992472) (lf 98963563282484) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 1099009161364930670) (lf 778327) (lf 778327)) (node (lf 3211569) (lf 1153049061109858372) (lf 3211569) (lf 3211569))) (node (node (lf 10773348923200854310916) (lf 14362001480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 16844587016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 1071947978161569800) (lf 16577847527) (lf 16577847527)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 11544059948) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 14362214486) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 17181138952) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 1071984262045827080) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 7084369458605781860368) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 100066833334326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 101165472088096) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664330421) (lf 1071938082556870676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 8264952076524132401176) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 1008900882047959084) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704851481) (lf 891820488761327684) (lf 5704851481) (lf 5704851481)) (node (lf 3514795) (lf 1099009158747635744) (lf 3514795) (lf 3514795))) (node (node (lf 101165338640532) (lf 123156845821996) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466523) (lf 963870381587415094) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 738668406630367240) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 9076870068527682142312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 918841537910636588) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580068) (lf 9297933719155262193694) (lf 127554691580068) (lf 127554691580068)) (node (lf 117661100425350) (lf 1062934733606715404) (lf 117661100425350) (lf 117661100425350)) (node (lf 130307497500845) (lf 1107962482066194444) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863536651) (lf 86871619387416) (lf 43433863536651) (lf 43433863536651)) (node (lf 7717969971) (lf 11275206734) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 17181138976) (lf 1744981) (lf 1744981)) (node (lf 135805928128694) (lf 140747554947094) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47830836371475) (lf 83570400493592) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 7896071250339426730030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1062958374113345606) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 8560172046994641551398) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 12080185396) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 7516831816) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 82465519747080) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 94567664025616) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 9298077834343338311710) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214667) (lf 1071941932995690510) (lf 5302214667) (lf 5302214667)) (node (lf 16040935654) (lf 1107963581577822222) (lf 16040935654) (lf 16040935654))) (node (node (lf 783705509597364358) (lf 6420178589958019465240) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 810742495758942252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 140754334023716) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056435) (lf 1071947978161569824) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 100066161770526) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511056563710617616408) (lf 954858786031042606) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389369933) (lf 1108013062084804712) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 9076861034940148318264) (lf 3178789) (lf 3178789))) (node (node (lf 10625612834976808763408) (lf 138550679928886) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953575583) (lf 138546787516494) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 130849265942536) (lf 7449944167) (lf 7449944167)) (lf 3211625))) (node (node (node (lf 2885804043) (lf 8264852992934283558928) (lf 2885804043) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 1135001675372658732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1071941933398343700) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 1153049057485979662) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731948684) (lf 6420241640352802766872) (lf 9731948684) (lf 9731948684)) (node (lf 9002857885867424759956) (lf 94563235069996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 140754334040102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640521278) (lf 1107993268392067104) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 31338296188951) (lf 13691584588) (lf 31338296188951) (lf 31338296188951)) (node (lf 516157) (lf 8265096207105371308084) (lf 516157) (lf 516157)) (node (lf 778271) (lf 1130538762373087342) (lf 778271) (lf 778271)) (node (lf 3375413) (lf 1153052359644790852) (lf 3375413) (lf 3375413))) (node (node (lf 125905692598437) (lf 13690847308) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 137999849668616) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781927) (lf 1062950674377408520) (lf 16577781927) (lf 16577781927)) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 138552156323916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 138001997414408) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 1071964470836232200) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476787339) (lf 92368641327120) (lf 11476787339) (lf 11476787339)) (node (lf 7449468967) (lf 963865989043896366) (lf 7449468967) (lf 7449468967)) (node (lf 130306960629957) (lf 882790749182656534) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679253) (lf 1153052356020912142) (lf 7852679253) (lf 7852679253))) (node (node (lf 12013707411) (lf 774702706307989528) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 7822338316140471222316) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167561) (lf 1044936279022436408) (lf 5839167561) (lf 5839167561)) (node (lf 17249042624) (lf 1107994367903711264) (lf 17249042624) (lf 17249042624))) (node (node (lf 2214797333) (lf 1376368) (lf 2214797333) (lf 2214797333)) (node (lf 11584834534455200006170) (lf 1135006070466281524) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321697) (lf 140754334695542) (lf 6510321697) (lf 6510321697)) (node (lf 3522871) (lf 8781713137456840015942) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 589891) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 774711505488019486) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 85221546655756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 1099008059235991560) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 8265006115321614434320) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834159) (lf 112161460944968) (lf 7583834159) (lf 7583834159)) (node (lf 15034056848) (lf 127553751547936) (lf 15034056848) (lf 15034056848)) (node (lf 1103514964915290292) (lf 8781397857995132813332) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 810731505810817156) (lf 819738702581776408) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 7822230230848925761582) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 1130533261996294212) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 140753998102560) (lf 3227913) (lf 3227913))) (node (node (lf 221203) (lf 105564793733166) (lf 221203) (lf 221203)) (node (lf 9224227824150015983770) (lf 105558351347776) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 1071934784021839880) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 9003083094431732973676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 882795696851353733) (lf 5829855753602429288464) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154485291) (lf 810734801861902366) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 140747891376140) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930401964) (lf 8560172032700990390284) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 81605370723245044590043146) (lf 100065759117336) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12282388627) (lf 117659019378774) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 1130511269615927332) (lf 134704470319301) (lf 134704470319301)) (node (lf 974965) (lf 1153030366324899862) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 1134990677303214104) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1008901980485648430) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1130537660177088582) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 8707908129171172032550) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 138546787516488) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 1062931982679457800) (lf 15906709733) (lf 15906709733)) (lf 3539291))) (node (node (node (lf 13355901063) (lf 9664266256) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1008893185466564638) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 85222083526676) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 8560117990604973473806) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 711652311524687896) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 7084369473998944649260) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 1044926383417786406) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436585662906428) (lf 1044936275599491104) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 6715326495144419672198) (lf 116558836432926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 7084369478396991160372) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353237) (lf 1130534364192292972) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 8560181070686570725444) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 117660629778496) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 85221546491912) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 891802890870751240) (lf 7986798663) (lf 7986798663)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 917582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 138004547862536) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108541542568) (lf 1044943972181000200) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1155085) (lf 7527046280379342618640) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 98967321378868) (lf 131404458746023) (lf 131404458746023)) (node (lf 43435743043599) (lf 1130531059885998102) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852433461) (lf 1153003977911222292) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161436819) (lf 783709902878392344) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 1008900880974069804) (lf 65424767508503) (lf 65424767508503)) (node (lf 794711) (lf 1130534360702631992) (lf 794711) (lf 794711)) (node (lf 141304157438144) (lf 1099005860212703264) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31338296188937) (lf 100067101294636) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548443) (lf 9298023804341949300790) (lf 1548443) (lf 1548443)) (node (lf 140752589668572) (lf 828739301008310280) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473723) (lf 9003083073541012045894) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 917571) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 92369580572702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 828747552983023628) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129722466349) (lf 140753461166088) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401546) (lf 1134986279256653840) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583670289) (lf 123156577386568) (lf 7583670289) (lf 7583670289)) (node (lf 5704933395) (lf 130852286480416) (lf 5704933395) (lf 5704933395)) (node (lf 974903) (lf 9076861015148939018260) (lf 974903) (lf 974903))) (node (node (lf 954862087049461892) (lf 7896071238244798824472) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 819750794927980590) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 1130537660042870852) (lf 680011) (lf 680011)) (node (lf 3391755) (lf 1153029267752779812) (lf 3391755) (lf 3391755))) (node (node (lf 1269899) (lf 116559910174766) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 963875879145553984) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 828743699054886920) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 1153056760375722092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 7084234350616960499728) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 7047028805) (lf 747682759824424974) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 9076861010750892507148) (lf 7584211047) (lf 7584211047))) (node (node (lf 87420906365063) (lf 10201186328) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 6641611587432091074604) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 1130531060825522212) (lf 121510330671253) (lf 121510330671253)) (node (lf 974905) (lf 9076861016248450646038) (lf 974905) (lf 974905))) (node (node (lf 118207768879251) (lf 963853890657894424) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 7822338317239982850094) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 140754334302278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 9076870032243798425638) (lf 3473695) (lf 3473695))) (node (node (lf 35736342749201) (lf 12214403126) (lf 35736342749201) (lf 35736342749201)) (node (lf 4228309023) (lf 963882477960216652) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 90162369658888) (lf 16443613413) (lf 16443613413)) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 123154966773776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 864785697729937452) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 882790749048438804) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194665) (lf 7305793436785970806798) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973577) (lf 819747501359153176) (lf 1140973577) (lf 1140973577)) (node (lf 101716973625493) (lf 8264961094718503436332) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1071947981182058534) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 1107986671322202144) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026205551489900678) (lf 138549069316126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973658265) (lf 98961281581108) (lf 101716973658265) (lf 101716973658265)) (node (lf 794719) (lf 1108015261108060268) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 1153030369411907652) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 13690830920) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 85222083428360) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577798375) (lf 882796790993436680) (lf 16577798375) (lf 16577798375)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 14227996756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 138005084798984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 1107994367903711240) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 783705504831881232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 100066833006646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339946054) (lf 140754333909014) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 134706483601589) (lf 882786895388737556) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840614172431630340) (lf 9297942723055982067736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 9298113870836938735660) (lf 65424633159703) (lf 65424633159703)) (node (lf 712729) (lf 1130538758749208632) (lf 712729) (lf 712729)) (node (lf 3219847) (lf 1099008059235991584) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 11543363628) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 100063074910262) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1098955282677071880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 9003074085033454960744) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 783720904101576748) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 7527046288075924013086) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821735768159698950) (lf 1130512367516958732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127639725) (lf 738667307118886924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 79172354031632) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369155863667130384) (lf 1008918477992099916) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 16309215443) (lf 135247849324571) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 1062931982679539734) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836387863) (lf 954846689523990552) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 819750797209681966) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 140754334285892) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 9076861023945032040484) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550798358) (lf 138550143057966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559221) (lf 1008911877164236864) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1062930883167813640) (lf 7852597349) (lf 7852597349)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 684626315713904656) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 963857187447832606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1044920335231418382) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 882783596853854222) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 10201464856) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 7895990184446622285868) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 1098968479434702884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 860217) (lf 1107975676205760544) (lf 860217) (lf 860217))) (node (node (lf 100615582834823) (lf 94568603549726) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 1008901980485697582) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130534363923857512) (lf 8389402717) (lf 8389402717)) (node (lf 3211553) (lf 9003056044246666379320) (lf 3211553) (lf 3211553))) (node (node (lf 53328528744465) (lf 117659958689846) (lf 53328528744465) (lf 53328528744465)) (node (lf 516127) (lf 116555749425230) (lf 516127) (lf 516127)) (node (lf 16443547813) (lf 108856349032456) (lf 16443547813) (lf 16443547813)) (lf 3195235))) (node (node (node (lf 9740205143287027277828) (lf 7084261372214724771856) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1062952877763674276) (lf 963864889532268588) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480331) (lf 1130531059751780372) (lf 15906480331) (lf 15906480331)) (node (lf 16577896691) (lf 8781695092272004923406) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214731789) (lf 963862689435271192) (lf 2214731789) (lf 2214731789)) (node (lf 134702322458773) (lf 7822284272944942678060) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1107976778201088038) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 1062957271447273504) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13745439023113) (lf 12215189558) (lf 13745439023113) (lf 13745439023113)) (node (lf 833265998702641304) (lf 1135006070465953844) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054815) (lf 1130537662861443182) (lf 6376054815) (lf 6376054815)) (node (lf 3244337) (lf 8781713136357328388164) (lf 3244337) (lf 3244337))) (node (node (lf 10773348927598900822020) (lf 15033172040) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 90170355646472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 1098969576328445960) (lf 16040911047) (lf 16040911047)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 13087637548) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 138552827412566) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377182341) (lf 17181925384) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726091) (lf 1099005860212703240) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 819734301850910736) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362461229) (lf 918839888374759488) (lf 4362461229) (lf 4362461229)) (node (lf 12322920488879339913230) (lf 138001057775648) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 134705544077493) (lf 1098959680723746836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516071190661) (lf 7084369463003828371480) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 9298167914032467279916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696345) (lf 1130512371275055172) (lf 696345) (lf 696345)) (node (lf 3547567) (lf 1108016358136594464) (lf 3547567) (lf 3547567))) (node (node (lf 12349284502) (lf 11543642156) (lf 12349284502) (lf 12349284502)) (node (lf 2056371) (lf 100063074959414) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 882783596853706760) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 1153052362060709992) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 107213927071788) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 783713201413275678) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 126457193447558) (lf 1071941932861472780) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127393965) (lf 140746883858444) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863536647) (lf 11275534360) (lf 43433863536647) (lf 43433863536647)) (node (lf 92487031301390908245950482) (lf 138549740404814) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433477) (lf 17181925408) (lf 7852433477) (lf 7852433477)) (node (lf 1112522164304265398) (lf 7231862349700968775702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832446984211) (lf 9298077831044803428376) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1130533262130511942) (lf 1827019) (lf 1827019)) (node (lf 3260687) (lf 8707745999584586399782) (lf 3260687) (lf 3260687))) (node (node (lf 855771350710796430) (lf 112162266251316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 1008922871206674504) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 738672804676943880) (lf 7315693605) (lf 7315693605)) (lf 3359067))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (node (lf 4094009381) (lf 1008893184392675358) (lf 4094009381) (lf 4094009381)) (node (lf 15772262603) (lf 1130534357884059662) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 140747018076174) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908618) (lf 7084261376612771282968) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 882796796832153638) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 1098969576328445984) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 105563719991326) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 963865985285799982) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1130538761970434152) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 9076870042139403075640) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164884619280) (lf 12885491776) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819292335) (lf 9298167936022699835476) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 134148203479048) (lf 7047274567) (lf 7047274567)) (lf 3309929))) (node (node (node (lf 80396297311661228071944203) (lf 774711504548495376) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1062952877763625100) (lf 864786797241565230) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 1130534358286712852) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 8781713106670514438158) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 963864884029227052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 882806692436803640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210014103650366) (lf 140750642249760) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2214797335) (lf 1376334) (lf 2214797335) (lf 2214797335)) (node (lf 499763) (lf 954862084565925940) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 140753461534830) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 8707908146763358076998) (lf 3391797) (lf 3391797))) (node (node (lf 99517145063557) (lf 116561923440716) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 101165472088072) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1071957873766367240) (lf 15503777959) (lf 15503777959)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p32764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x428e2d886dd0cfa153a3fac5ed0c191c6638c87f4882b0ffc20a50a18ff21e9a84fc1e303e942764ef89610396232a84dc2930cc1426610d8660a12f425c5f8817517dd425e0c2817b18c942562f6860aa1231b7484850938e6e1d82848c6790a9d423e16885bb006a07da846c69d0de502ce0828128815f02bc00780b2947f0f8451f508b834a0f3c09a81b6a11306941e980c103711be634c86930b6114a635686f888e70ed431886e8838706ac0e1446f88de14a4239508783ae074445e46f591aa07544f443fd8ad21bd2098c6db0de61bd433b85cf0b6104ae095801102610fee1fe838907f51c5e0218422804312e4010801909fa13ec2fd843e8e2b002c38b8714a10b188c2325083810a11e4056444180ce1102840c5890dfe41fe7e387ca8883101c27b85fb088141f62e58420a0f71734119860ea0f307a41958235045941de2dd81f4a0eb12c409744cd898e13342a750738b921832838c2c9074d41be02184d1025941b6082816c9cf741ac73d86d71cd941ae36786cb1ccd1e263f48788a0d310140f380450045419e258854ea0cb092c13a47438ff61d0a3f3c7f90fcd317e62f8c5d0a9d418e82f87dca0c3176402284248f471f243d1505f8ff61d7a82ec6770d7d416e2f89056a0b3041c1d3408d835e023221ec4070879415e203843ea0ab17dc829c5ff0529413e203904e8ea707ec011471f8ea6162438f87d2a08b007c0b8474ba08a1d2a43cc64d0531126624c874f8e361d3a3ddc8790f75414630e865ca09f17fc21f504d8bfa08b2825c1e9045d41260858166a08f04140b3504590161f2a821c11b0242008a820c24b053140fe2b284d4a07b101c2204f159e2a162281dc4070bfe110281cc1e90bfe08ba3d0c7a10e6f1fcc39b47b790161eda3a2c7e90e8940d633b86a0a0671b6c37a50318ff61e7a809c5ff04591c6e38d87ba8ee320043b84f158ffe1f323dec7190f793c2e2b4848a97530ee480347218f3e1fec3ee4665835606bc06d463d8942199431e87211352202615488668e4322b45de8b49017615e41ea86590dfe202440887210e361ff43dd849d0a523c2c1528ba89e171c0c5e3889f16ea3f0c558489f8d1a0ecc373463d8b16128433290130c7a40c41f9834712f63f0c1b8836510ce27c44de88cb139e15e40e483d10d5e0aec4b086fd0356070c40781330e321e1418d463da0261c0c33284a10b1615844bd903107e63f0c1b2863d13f219b4337889f08ee3c543688f0a9e2f17d481486ba9e2b173c35186dd0cf240a4657854e9e173c74365861d1e4622be2fa865c913f3c5458190290da21a8c78b463d8c7a40bc4fc889f0b9e2c0c785866b1e19227e6548ca70d521a8c25990290a9e3c3423b866b1e1518f631e859d0b4a1b7481488af0c163c3465390350cd619f478584770a9d18f631e88af206640d4305821d0bda227c81bc24b052940d678786c71e2140ce35d85a30bde17f42fa8f0d052a19ac12586431e1522be5e38b75172e1a343578f0f1e4622ae2f7860a8c7b166458186bb0c7a227c5e38b75172e1a343578f22913f227c15788aa8c7b092c31e81fd04ed22ae4578add15fa2ba434686510d5e3ec244fc8ab113e19443578f1ea0630ee44fc8867055e264a817c5c90d461694305502d8b321aea30ac6d10daa3b9a309c6130b321852815ceed0dae3c3a814c5a50b561972581c5990b361972457c8af055e2c0a813c5791fb140962fa86ba8fdb202440587ec8fdf1c6c3f750238dfa40867e387fca03f15e432886f8a03b0ee41f9501b877240661b883f2a02f0db47e0501586fe0c6a809c4a12023277c807d00b13f140361cd829ca0170ac4433500983d607b41d35005a00a0fb2803c24b04f540167de86fea00711842a75001871a0a527ffc6db078218fc37b4ffd83360b840cf47818e421e0418d4fe3878a3f8a7fdcfe707d93fe624282769fef07e41de82749feb035c0e24ff3821a070a3bfc8010efd3fc6204840b0a9d3fbe20e80229fdb0b047f44feb875e27ea7f4c24b077a0e9a7f3c7ff0f2d3f961de827a9fc70aec18d4ba786d2067a526c123034128fe0d58153038521462e4860a8fab175421347518eba1c763fc87648ccb128442888670faa19941f182b1054a2d22332c2b10e39198e33185a30cc91c761e18bbd14b2069405c857b03721d4438e881307861bfc37e86590d5e2d241ef8b968fab1f545d48bbd07ba0f641ed8a59172e037c5a4865901721abc72c8e5d0bea19923eac7d5149a0f6c51f47d583620f743ea4a3f947e03841548b42949b2e9c52680e181723f3206fc0df002e0382428c4a110a2219c7f181cf13bd3f8e7f189f88f331c7c3cc4fe38942214443382b10fa93f8632986af0df53f7e32885790d5e1be23eaca4d07c60aa459c47138e261f542cb48798fe22042428c3c307ba0fbc1ec83db1fbe22b44558879113e225c2bd8651034a030437f88130e3a1d440dd8133026a067c4284fdf93f20aa44d44a3f855228fa7eec6531fb715f437f4fd98ca21bfa7ebc10500453f560d581c49fa712c426b47ff90021ffa7e8c7951f9f202c3a54fcd8af6069432883d70dfe06e47e5c8131f931f443a84fc7901620227e2c38b06793f0e1b58fc1876e0fca7dfc3bd04ed3ef6404880b0f293eee2b685889f7306942b883c9036d3ede31283a10a9d) (ReplayFast.packedGroup 6 0x14c21c3c78f070d1c463c68386857f1dec15f41038e82040a03fc73100fd002e388800aa22b1bb42e79114a26f17dc21d512580ae453287ac05d2249430622591368607101c181422f83d208ba844c1e721e907d62df81f4a10b01748604409881242121fec6db07f941f62bd90888e2f101438b507b87b640727dcc40520f91bce2f9907a822306b408846838dba1a0a12bc1eb04ad08ae0f4822a845307a4114446588121192378c1d31f71083e0f3820e841b079c106420983ce0822105c1e70415089e0f48226884710142114429880a10a2312c6df0c4912ee36d86f285971b6c37841ed83da0b2a205c40b0975081e0f38206838306ac0e041c78356071a0dfc1ab037d1bde36d86f6884b10142124421880a1082826c065209941e60329078a07301a481c5061880a41827ffc5691ffd465e2418424a32b0e6c1ca833ca3271abc43150fb8522198a87cc4b109f109fe0a5802284f309e41c6827e828f01640f2814721f243ea885c44f221546462fd9056a31f00dc885518d8bee415a8c5c61d0c8144ee2e8913a9fdb0f7c7f6518984b2024a096c2cd0259236e0d988da8edf1e4c3b751878a6a13e28c2c5f50d7142ae0f282870cda42aa854d0a90c1142062b79080a09b07a419c904ca30707a411781bea30307a419685fd045144c60f49130a2ff0b3408b510b87fe16e48855171880245c28bed0910a9e043425d517b80d240ea879c1090a9d133e26790f2a2f307941458214882f0ffc20b421783ca085a8bbc5f521e145d60738070a1c701940f4833921c544ae2e7912aa02707a480951738052062c039517189c610d288cc1e52231404e1959012a2df1784891516d80c640f28b5c5b90bba19b4304516981ea01c2899c6770baa44ca898c5fd22611cbe24e807f0f72200439751678bfa1ae28b2c61f0a9d458e30e86ed0c811f8639687e10c1145863f0872ca2bf19bc304515d8f3e01ca0a3c10102f2051a8add0b300dd13be27a84eea2b3159426b443f880e01a421f47e58ff61f9239dc7f90e7518ce13285bd08d218ca8abc7650569455600f80e28fd7196c3b787930fd5050e00381428f17202c3c58386a2a717c474a515183ca03bc14280012166084a891c1e522451dce2718772a29f171c03a514d8bc612542194773880217ac3b9914b8616449282ec6770d7513760f4901289b3136429a84dc8f5717bc82e4427880a109a3b9d11d08691cf6062873d0f551d963b98764a29318442ce86b8a28f0f6419d838b07e51d1e3fc8746a277101489d42e185d60b841d3407783ca01da319c6190c654516179812aa28704040a351418b4e16a4011513f8502037289ec401062e1cac892911da23a1eb289dc03f09121092277c4ef0a9d44e60ad819ea26f01442f343378cf60e9a199c333066e0e9a3ebc7fb0fae165a116c1e9045944d62e58610a267134417986a6a193007c05840778bd2432203ac61d0c89000603a800100ed44c6196822ca25f0ffc0168416a0db065c836512d8bda198288bd1170dda092c7fb864aa227444c320512b8cee1bb435050ad84a60e9a3cfd0ad0f3d44a60168500a24f07942f48317042d44960f285eb042d41e62f99078a16b07940c0830b216a01d2891c2850429448614080e2816700ec05945e78802179c2708434a23f40c43d4511d8f921db288dc5f5204a16ac3335119850e085288bc6ed222b190c889c5ab0d4114061ff85c1097e105a27fc4ff0a7a1402888c069209d443e25884fca21b19dc2ea85b0a217130420b47d5880a1f52882c317220944260c184e312711cae2f384eb08690d0e3e4872a86830d041c98342a20f014c0d98144a11f078c847510583ca43ea881c7690e7b1fcc39e5101802200340b350ff801a05a287ec1e5042a42cc03950fb8bc2016410b443b880e10ea87cc76b0e931fa43a4430380c610fa17fc30307160bfa809c069202543de0aa858309f93a562e5860a82df06540c58e9482d705bc00c816a8d53079c01e82068d4b0414093464b8d52167435246478c96166c32350f58bb2083a879c4c90a9d43c630e865ea1df02040544e798cee1a8a0e2c38f071216040e24e6786520c941d3422f87c20f8c1174e4b87be0cea722ce791ccd390e7258e451c8543b62cc859b0cbd399e73386d11cd539e636b86d51cf143ae28c88d08fc31e4c3f050e985ce049a725c6d70daa392a722c6d11c8907d60f1803104ce07d2056c08101591b06082808100451af635e85a50d81439e31f87049fe706ac7f9854ea1cb07a4871c5fd045d43861ed9040a1bf0e5413b50db880a157c2b08428a10f421c86d4791902a0e1c3cd8790a1bb0c6c3fbc80f0f0b1fdc3c250db91aa07244b550d98d761ae419c84faa1af0cbc27d46f58dea076c0eb88c8a1ab43540ea81cf1179435646481c912bd434e04080aaa1a306bc05550cf8102036a866c1eb049a008a853c051214d432e2f6865ca1930c3410b50c787b60fca862c2810cc1430e00d85b0a18317ac219c40108653d8e36886d71ec542fe2fb865ca17b100402e8434a1770b041d350b9871e0e8413a50b783d217e42d84f43809e01447a150b5842e42ce38e8722a1630a0433150af80e21d7e3af90ad8ff61c923bbc7f30eed42ae304821521531c743ed47738ff21dca853c40108661e9e03887a70ff21c8a852c24b0525)) (q (ReplayFast.packedGroup 6 0xfc01d8f791d5e488c912c4c12299488e0048f990cda3ea290ed1171e99486e7148fa900123e642ee921b1d06125490b80ed214d486e714921b005a488a90dcfa91c5201440048f990bba3c6490d84330922123421a808f1ada4874757818500e61c94818921f24473de4910c48321a5487678c921b0102487290fc5b90ee1487671480511f5200247cc85dd032245c40398ecf0e460d0c02f81050fbe44fc7a681e900461014336910d1ef1486e71480510f5e1cb490b80f900e1485e714802b005a3cdc7bc920f8bb246b28e8c4d1237d00267148009223303e478c45938b9646b2004ce290b263e2c2258fa90b263e2c2f18e2900a244647bc85cb00123d3414382150eda0d0c8d68071004e393a004d1191ef2164c7c58e2900a200246b88d6f00c24744167c045059d47462e591ad1c9e38a479b802b00e21c9482f827904c247ac0f88a710b8608d47d68f5d05a23abc8e6c04322f946b601f87e2a2333ea42c98f8b0bc638a40288d6d005a429c038848d09221c94391903120be1c7485080c7086a3d343798f370b8a47ac3b8c417082a156425684710f621e322c9d21100110b3e11991cc818f179488c40099f5238a4741828901de00247ae82cf0e3a1cec0628f4d20f23b3c8d68495018d0b3e0048f5d057e38a4077804b0e461ccc038806f059e393c03d85930c9f47fc7574593859e393c714830907d311447bc4309857e172c02182b7084a3cdc2338261012d0b3e8ff8eaf007647442288e28857f38a4012802b00523cdc75782b7846e1734134c2ef04190026714921b1c9e0024012802b005a3cdc7bc85cd0fc5031e8fe8f8a8013486c7278e2901de3ea402592190e46428406380091f15031e8fc9124818b17943e8407d85a6483a004cfa91ada0a2471480ef2436012c90c87250e461c9c3bb92170e76031c0628009000e01f4134871d0c9e448c8fe8f4c84d3417c15a82b7075a0fac1f4857d0dfa203440987710e223f2413482cf036e07dc1848593057d486e71480ef1f520a24025802700f64864391873b242e031290cce29032a01ba90bce2901de012c7d48495242e3e2c767905b030201a40378f4d0e46179438e87d0a42f12547c5921580ce416a909c5c5082948462f88302a40b179401380e72409483e2e181f6a41b064478c51f99c5247e4223803f1ef11d163a2876aa417063c78c52099c520094015820b1e6d481e2e58f78a40b0a2c901c07121660852900c1851e3118462f88610a3ff062c71451fd80d2416a8fdc5ff045503b60768f18a3f338a422391d0a3ef38a48fac17b1e3147ce2f9860ca3e3184c7cc51ef882a1c8430451ed88ce128a8d6d1ad1e3147ae0188261213d47a601b82d103ed479e2eb820ca3cb14cc27e51e3877a401a8f0c1231fa5477e0a78110a3bb173410551db87b63f0a8ecd05f0fba18220a1c0530e761d1c0a180c2a3af1d8439b8092a3ab01742f59118a3a7130420b51d19ef2172c3f151cf836621628e6c5f30b9a472e116822b041a3fb410551c98bb208328e3c3b907e647161ca827aa387176410551c188ce1292096c039082e07dc25e812ca37f1b447d651bd8f060c6a8ddc04f22e544fe2f5805d0e3a44fc10a51b9852217e48254ff585223fd28dbc2cd025545c602d91708eb70d9c1f9408384da188404143f587b20fd239ec057224a0a2439e40c984a616c2063c0c9000a031a39fc75b0e7d1bbe377864aa36b134421442578b461902041c08304ad46b602991aca3670f741fc51b18bda43c23d0c5bd00f600cc13280970f4210528d7c53d09a946a62f691a8a35b06cc06451ab8e76030a8d4c5c70c190b2e2b182caa34f0c8c0b651a58abe13523e7c61d0f9d468e08e811094af170420b4a499492295c09a8b92949304e409b8a48a23b085c88e8434a34304e421a519f8b721fea8cec3890689466e2e58424a0ef0a1483b519987ba06fa8cbc5910829463e88f8434a30716040e0517d89a21f528b7c4610119457e6648ccb0a9d11f6042847d0811453688685b9006e1f748188416a297143c2918938a27b01548b751178bc20852886c5b90c11442688e90f4a207171c305502ba056421287ec5d1084943a65819094a1b340a48c250ab8b023f52846c5ed20a141de0629103042940ae3d7876f04293fd62fc822a9fc7173c88b4fb79fe245f2405c5fd21b1200602790fc8ff7178485547f98b6a457a3f9c1ab23051fc622591088ee701743b947e98dbe3eda30ac61520551f8e20291968fb3012c8b746338cd618ca3e8c04f22451f3e202910c8f93017489e472b88021caa3e3c05d22951f1608390e88f87078c83b47c18db64232294c5750a5106e60d281b883e7078c0f941f183c607c20fbc1e303ed104e1ff841288330ffc20c47bf86923f8a0ddc1a5037506de0d281b6836b06940da421383ca084a21ac401086908560f282148f6b0f8c7fa4437880210da3cdc44f231d040e3cd81028f0f1e6c3c347418fa21d023d9c7d10f9d1e4e3e887b48e5b1e4c39647ad8f921eb239cc7c90e7101fe3f8807e8f631fc43d9461b9002186a398c8010e611c4640087108f1f20043d8477b90161dea3adc7e90eb51d663f98758857f1fec15f47358ff61cd2005c7f90015186e3f1861a8b2f1f642cb45318f8e14c23c6c7c30a611dee3df85308e831f1429847318f82) (ReplayFast.packedGroup 6 0x3d341f48f3700820adc18443e99c5202547bc802d04de3a0c025920900e21c94818906f11d645f428083e9032e3b3c0b9834720be044c07f8f4d1ada427c0fb83b104b6454418883150f161df416e517d84de38a4741804b012a3de4016920900e21c8c38e80ff1e9a448c837826f1c523a0c02580951ef200b490480710e4a417c81888eb01fe3d342c885eb0bc23e2c7cc81431e6e47ac727803b025a006482d506f9eba09bc7148e83009602547bc802d241201c4391871d01fe3d34142913d20de3e621f4c26f1c523a0c02580951ef200b490480710e461c7407f8f4d0b22448a137ce29012a0fa20a4c7230e3a1f62076c483246d025604a8e4f01da164c7cc40ed9c523a0c22a80ed04de0524714426f81fe3d347148e830e461c7413783098fb23e62137c26f012b23ac02180951f3245f48df409591d638a41848f8b0896172c74180e700f6009c021842508ce45d439287350129488e03384fc861323ac0048e831c52039c03d80270096416c0338ecf0cc6060c140806f0e4a1c8c39a871d061241bc7ae51ff805211448e941f185a207c2837c0ff1e9a38a4741804b20de0852475ceaf1c5223ac7ae818901fe3d340148e83009603bc14291ff00de3e64391871d224641be10985eb061641bc7c548eb9d5e23ac8ff8f98a413482474152198bb248a28ffc0ff1e9a38a40148e83009603bc89e876d0686062c03748eba3fe23aa8e5c4471d2a3de2475ce2923963cdc0148e83009603bc4758fad0b924254004520981da38a28e5c237219317343fa8008a0df485476748eb8b860b5c03787f38ebe07da0a1c041056d03fe07f8f9902863d74147c2350c25050e07f8f991c52050c79b802b1d06012c07792190e4a417c03e828f1f5904b62e2812c8fe3160c7ea414381fe3e640a180088ddf17343fa4331a19204ba147c5c9001217e4305428d8cf607b2137c5931c9d050e2e682330fe903fe7148e8301de00242fc8d711ade03fc911826f02e6000439287230e5240c43c48f190fe608ac1168281051e0a3418287f111d63de42dc8417097a050c767920d06623d741d383eb06ba0b343478faf0dde3eb247dc03b025d050e0d9814291d700242fc92231c5203bc0b980010e4a417c6b88d6f11d63cdc91c8e4f235a17548df48eb8bb201148e547f1801217e47148d711ade0094015802d1e6e3de42ec92090fe208323f9ce8300d23e2c2ef92231c5203bc137817300021c8c850806522e23b3a3f8c22b1fda08b2137c0ff1c5200242fc8d711ade41bc75787f31e6e1fc4032920d045608b47ae828f051a0cc40c483a71c523a0c07788491e3203f41f5803d04de23c41db82068fe7488c7148e83009603bc8378eaf005201c4392905f01fe00242fc85bb211e07dc3e18f5d059a4834767817711f60a8c475837704461fca906c065065608b2837d22301fe38a474180ef001217e40258d711ade1fc40328105045608b4147828d06560cc41d38f5d05ea3cdc01585bb241a01c4392903120be04b403e81f71ef23eb4166906e85eb010417a86a4a44700242fc92231c511fc67678e290fe601a47c584ff0fe14836714803b0086393c7bc923908a61d8c1a1917491b701042eb82f704191fce76780ff1c5200242fc8e831e321fcc0bd88da81ff00242fc80ff241948ee01f8422887f17e421f5227a41e393a07fc5df1c52113474180ef0096489c39287232062428421a80ff1ef200b42dc8509082d03fe714844d0bbe3a0c02580ef244e1c8c85091711d9e019421a84df0e761c9482f8401001217e436b8f5d04620cac79b904b03c600ac3e1923905020964727803f090648ec07f8007018606c40b8523b8e2a01e405852279c5201c4000802b032a489c79b52398b7647aa91bc5d9008a10a2204c085081148d63bb82b4a467177c226802b246316ec90d52079c52111c903860ea4471134906c43f1f153ea60168072828b16ac2cd86a680133ea40048f99028a393c90692231e6e48ae2dd85dd0cda47648f55175804e012c8ba5223a4561c8c38e8fa91c52488c7a6922f809e031a911d22324560d0c3ef920d1f5200247cc85dd221a18247bc85b30b6e1b5c0228fad1eba0bc4118820ca45b08c4809522ba41a05147278e2901ea05260a48000a4530114213521da3ea01ca90dc7e100e1485e82f91eaa41b38a400484551f3105160048f991c5211547d480091f32177471481451e6e16ec0a4866d0c121f7c1a19119000140ee2338414829348347144145a42e38a40a28e8300960524076807082933ea40048f990bba0d0c3ef866d221a18247bc85b3235905160a48eaf007a079c90b921b1f16101c0048f991c520204031802301fe03ec86781b123fe40ec03987230e3a1d1c90e84df02be0514767503b9c5201340278ecf1e9a057c81d522784623d720a4d2271d0603ec714803d24363e2c20381e7244e3a0c031808100460414767804d242e48a403887230e8e1c7407f80091f32433c06e921d03620a0426f8145222e05240c08f4d060a3d7411884dca43b018c06e903d050217fc90e5229a23238a2913c03d242e38a40258fa900123e642ee866d051203bc038872706861ddc3ef82b5221a182412c8f790b6e422417b8faca4373ea40048f990bba38a490d80e5244e485c8535227892a03ec741521b9f5200247cc85dd2436))) (q (q (ReplayFast.packedGroup 6 0xf6c1fc452b87b60a6212ec45d09422c843758b9b17922de45ea857907a20ec415d834d0d1a3a04406877f0ffe0b6c37386e50a56097438846eb8dd62892760c6b30df91bae5078b2113920ed4318855d08ba1a3437587fd1f8e3abe4ed8e838af23a061e886af0df939fe2bf858e9c9f034c8554e298abe163a6f8c37107f52c8622e84a116162bc45888b2115c615742bc83d10d5e408c44f4dc381a60a626e0c631144935c63c98804908f11942a7445d87b211741dc884707e535b613a824f0c812e1e26b84d314af010c87e4a478082295a49eca47127a144c4a74a478a2e14945e247898b9e1a8c2d5864088bb128422e8801148e16343818b2d0c8e261c1b28241048608648308b870cc6267c507878913912e1e32585d7041e1a8c020867909a92cb61ec835f1f81291e1fd884786ca261a400c4a11409081e020820688bb0f6425083f707f60fcc381858d0c260e341db83b908ba4844502902f0c8e267c4fc8a25139218c434687b19c4e112c7c44789936a1e24512445da05e128432390ab01fa023c2c98a0508fa198c22e8a4514c228ec5238a6b0f131964318868d1f4d117622e8663165a2b8c5c38b7b018219643188e7e88fb0864149445d8cc611745888b5917ba18c43468fa705123a0222ec663034a15ec22c845d178e2d941c386591cea11446d3445d8aba227c3fe88030ef61ec4255846d08e2134c3188b01081e2c521fbc3650c250e1e5ee80c116c90c562e682088623030454542bf80ce10f212fc3d906ce0fda124c24904be017402d8dc084bf09246f880591b850926026804f00a23b020dec5c523d504b6429884d0182211a07fc04b01de01ba076c18923d21d7c00040958a6a132c7db40098012025407f80ed0dde3e2c09685eb1e9a08d40de412d9f5a3d7479b82bf001202543778f8b049203b407f80b51c5235b40968ecf0e5206f411a8f4d243a01fe0f184010e4a1c8c82f871d2142427c87a8433086a097c12d8315062204fc1c3871508ba01fa0dec0951e6e07bc07f800921f608e2096c009012a1bbc7c58e830e461c743c4872520be40c47cc8eaf020a017c7d68f5d1e6e07bc15f824901da03fc7148d711ade1ca472780810076038c0de847d1ef204b40cb815305ea08e223ec03b0b9611f44004e839eba0afc1248e829f5b002407685ed0b66182a7ccce290316002404a86ef1f1603b47ae82bf049217b471480730e461c743c486610b36182a7aec009012a1bbc7c580ed0bda472c7144f379e6e002407687738b9a425215fc009012a1bbc7c580ed01fe38a4012802b005a00a401382bf1e6e3de47578e4f1eba079c1198405010247e47a687731d9e3c6602f8fd69003133c213478984920254004828105223d343acc5eb04291ca68f580f5215d0d76082812e8493002404a8e2900a21bbc7c540ed9c523e641248f3701da013402780511d9e3d347c5922d0dae3d7215bc10703d903b607688011f1503b61248f371f3238a415b802d0052009c7bc8eaf1c9e474407642b79c523e6422685df1d061c8c8509171056d0bd603091b8856f3c6404a8f990bbe38a42268e830e46428421a84df1d9e1c7415b8f4d21ea0c1488b82810c9e06c4393875905ea0d72327c05f22aa05c21aece2901f2143c0ef42b7812a017c1248f371c523e642268e830e461c742ef90a1086a0bd439487890e4e1d64392873501fe00248dc829104623d741248f371c523e643698fad0bae0c1404a805f1e320fac1ae82cd01f2193c15b8e4e8c9f0fac0ee81b101c6003c03c9189041d0bd626f82491e6e03fc7148faf1fea3b3c327823105e9193e07f8f4d048243d4182906d0c9d3fd607f8e29030204e47ae90f504623d327d7c09500c2017c7a68ecf027243d2741ce29223201c252bc109024d092607f809503de0924030823c84933e644008f8b0492393c7148051089a28b601580f5215e48e2124c1ef01fe02540048081047a0a4412448eba3720a440b280e2900300242fb830301291e3607a8000856f0204124c0fb01b903fe8f882b704923cdc2dd80ff01ca12a4252863d1f5d03fe15b8e2904923cdc0158009012a03fc7a6804f110a01c407d8725242e393a15bc095001238a43778f8b089a0adc7cc46ef80c6463215bc0090bda481a124c0091c52092415b918d1f16113437742b78492002415b918d1f151df68ae85008e5f00a48b9879f22150ade00482b70ddf1bbc7cc44e9898a295a184c4df060a447215bc2b71d5e236c8df42b7856e002404a80ff1e9a17ac1848e2887d31c748588214861300a48588800856f38a415b82f5a4163d7215bce29056e0bbc9008eae856f05cc8fb8ecf0c9e09240f380950082041417a820d040e167c01190cd010209ea124ce29012a017c76791f51c5202540318f8b21923e64226800901fe3d342f5805f1d9e013c15b876d21ea09240008723214210d40a08885019e28b2137d031009e079401685b90e2a105c20a845d0ab2127438d878c8493002404a80ff1e9a018c7c585eb1c52013c02f8ecf21923e6422682b70eda085487a840103ca02d43268d6d155209bc03987250e46428421a84e9027e1c5478c845d049203cc397426f84de38a215bce29068601cc137c02d004e489c7bc40ff80c23fd204ad06f04de38a4741804b012a3de4016920900e21c8c38e88eb01fe) (ReplayFast.packedGroup 6 0x157423951f7870a096c16d447188b211c28fac2231c9547c61e590158aea40528d9c3cb0df9127624e89608eb70f643ad518986ca0fca87dc1f905860be284ecfc7101315bc740449d901212744ef502387ae40527fac0a123653f667e388258af60f5c7ec449da04620241e481cf213a3fd4433849d0d0a20944de868d13f60f042b184a112f61bdc4fc862713e215f4328868f03421bfc4f98a57054e204426989a90fde12c487d86710d7a1b147b14825839e219c41289f8893b408c24e89bd077a27e48c4897aa3a307e417c51cb8be6182a8dfc6530dfd20964128829054e25ec4d481f9049606840cf82391fee047c08c806523670274011518983f20a9c1218239135217cc125860b0b8e09da8bec1f9047112760e788091fea4274811835710ce27c41d583c9094227bc22c897b0342044c4fc857b0ca21bfc40688110efe1c6c16e849d057603044e790fb1351455615389a8a1f7092c1ef82190472090414a81fd2129408e4048ff510124274811915521f545ce2be8e80a2ab0aec4de836f12f543ee811834721f612844f789f913e211642bd83cf0d5e194437e880f10221e1438d831b0366127287dd0fb22a945763f68670a2ab20244ef515184220c6288ec3cf0aee050435881bb06361d363c2874ca0eb003400c857f09f641d40cd51198baa1092885c06105312d9635786fd16ca1b6287dc1cf10cd408e40490232139437e25a8110a193088c837c0d10525408e4e7836912f5405635686fc9feb277c0e989f69faf15ec06081ba9f83174c1064f9986e2067a532d0e3048120261dc8f9910120fcc1ec839507260fec382857d07ae273c35786fd101e1e144bd8fb7137a0d3415d8a650632180c10882409f6f07e47d78fad8dda09da532c3b91f320fcc1ec89cf0afa0f5c35786fd12f6203c38c87850726299436c86851f5e3eb44de4faf83f20bea7d6c2bb06363e9e099819e9f332f745324f8b87721baa7c4c4b109f53b3e3fb83189c9f1ab43578b92901329944048bdd07f52026532880917bb0dc44bd480993f241ec2be83d710122de437f4809901241ec4d448098e0620244fd4bc788b21272404c80d0ffe0ee440483f307262f1c5eac4a113dd2eee37486e50ab61a143468bba978f1574315889f0dc61a143458bbb93e626f45cfc12305f92e6e030802296f3194c3288b4296e31a2c3468b7094cb232c0b981cd14ca2d445bc909c96f7029413d4b7996f212844fb4b7993de27dc4fc8b6b0afa0f5c37f880d101e204c3ff87851f922de41fd83f30e060f644fd89cf0aba18ac09a83530d5e40543744b7987ae0d1c5bc870313f61574315889f0dd226f41bf8b2d139e04d4357831a96f315f41eb83f90dd60f644d489cf026a06ec06089f096d719444f84b518392219a590c74f093929961dc909c94b7160451f4a598d660aec5bc478187761baa24cc3e31c9d11761eb86fd070f3f2c0dc43818bf610ea12ec45d13b609741dc8381070e1e0437591b307f20f0c52d8e7f141e116424c8a59148a299435785790cb210b45a84a4b8f76125a24cc49901822d242898b5e893315ec5258b4909322d7a525c6af0cb22eea3c0c703144915462bc84ab88b22002235c0b501f90e1e1c0825d077212842a8858d0abe158c8d986eb07f22f845ee8bd5178e29ac59083950af211642078387093a1ee43c7846b0f0211b21c0c25d077211741c085510b1a46cc4b684ab13b615f47c44781811e189c13d44ab87021634767438184ba117425083811f16162c2558f990f022e7c5cd8b6b149615e422c889f07ba1ff485587b7016a034c24e8659166d1e067cc83d10d5e3e9c2bc8b7b14c20aec44f834d07ba070c3fe81330f011dee32c86fe89573e640d283d70afa12ac7d38b6b1746227c356902289573e647d38b9f17362dac22c889f0ffa3f1c3bd86ff0dfa12ac32686590d562cdc27e84f907b6092c14a806720ae087426e4fa79f323e267c48e809f170e0412e83b909421bac8d98f8a893315ec0a0842d093206ea5a8cb51092d3e2e1dc83f907863e2c7ccc55d14093e2e4b68f370afa1bfc7c4c9c91ef320347aec7ff113d3cde79b8a0e9d5f2af432c8a8a90031bfc3dd849c8703200412e84a108ba0e045e4c9f90a36285a1c0c381141d24f61808731873609da1c0c9db08b215741dc85791d0220343c787ff179224f434286e30dce189c1c087310956135417982f721be0fca5e4c40d1792189c235493d89a61364258812312792f26206906108da023c13c4a5b84ba0ee422e84a10dd646cc73f8a5a84bb1174250825d0e0628945e48a04979f156c34586e6979315744cf84730ffa3f1c7578a0e977712745a8c7bb0e01296e5cd8bbb17922d445e78a5b079e15e432c842d0d66030438087bb093d3d363578fb29e6f19644da425d84ba3b3e1fd836b130d2e5e81086e696cb1c644074b2197ba19645b247938f26204a3a0c7411025097622e825d0e062c845cb85631cfe144c5d14b2184ba1c0c2b18e7f08ba09741dd87030ac612ec81985cf094219142d185ab0d760f44375861d16422d7c58d8bd917061964123857907620aec3578ece9643117412e83bb0e06158c25d90330b9e128432285a30b561aec1e886eb0c3a15d4359851316ea2c045a48b2107620aec1238ecf9af22de63c8870096432ef432c8b488dd7)) (q (ReplayFast.packedGroup 6 0x3132168c013071e0e8413d881d104220c43359273035e06ac0fa87610eee20dc16880e317d50b46009882101ea49cc0d781ab01c60e3c1d0827b01fa217200ad27d01f9004e1c783a104f62074410883124e614ec2a1854d0a921fa40128c2917ce16fc84f875d0e3a210c009922f1855004e30c866b185216fc012909f20be1f743b183430eba078c0098015071e0e748a18c390be608d461782d118620ffc32b87130ce616c42e48c4305f60b4c57146578bc630d49088c21032a03fa168cc2f1852078c0098015071e0e7402185cb18460be42d882d10ce620ec56786570e25450e2ee84550c11448602681772285210e1c783a104f606bc0d5928514d920de14480eb056920c69398cd3187e00940fa8763068620c40218c1118fa15342a1853b0a9206bc0d5883701fe20e60718c5e906f06146574831987e153429d848b106e34a2410c38f074209ec2a681ad0a7606bc834848b104234a441c8c3e904314ec2a681af035a41a4245881d00820e3c1d0827b0cd620c44218c3117ce308c2de8821185608ac2ed85f3229a30e2421c2650cd629ea418c66b008206bc0d690691062099441c8c0118de03d44218cdf0ecb0a1c2f2804f056a1d9410a4843835e06b48348231046633fc69081890bba11543fc91610f1920e6132883788d22652418c66b008206bc0d6906918622f9c61185bd104230ac1198c390bba4532410c2870bca013c10a8767103f40c48ff481d871e0e8413d81ad072e06bc890881f03ce07bc834883f004620744108265107230fc61582950cd60a1c4214821880e0e841cb8c3d1aca349469e8831052a33ac14388209063178c0198233181a354407a844700a201c433691612219207e890838f074209ec0d68397035e49e4418829503d2008c939881e906349cc0d681af106e4a1c4188d6519a20a1c67581e924ea008a418c837035e06ac07181ad035e4a0c0f48023080a20c2943c837035e06ac61f92858512038c6105273a50a49cc61e5279a2420e3c1d0827b0a9a06b41cb853b035e122c202802303d20a5493e9283106e4a1493c8c3ca50b09841328cd0a5074a0c144828519dd4a0e2a685430a7615246279281850e317a93ec1af0356038a93ccc2b184230a41428263106d20fe0d681af107d44868909279035a06bc40e826304ca30a40f3802304ca101c61a81af035a098c6149069186230ac93e927f80ba17ac5f3802d088e49ea93ec5ad0b4e0e841cb909aa4f706bc0d580e30cca0a040729202907f082c0f3859f004520761c783a104f6207241ec3c907d920c60d5883f107a20c40608c5108d2308240ec1ad035e207440f8022a24306b40d78c3d2242008c0f38cd104c20e3c1d0827b1039448693c8c3d19d6101c69e805d0bd610146928033035e06ac60680f5088e01c4391871d224608548908c5aa4f306b40d781e90bf2008c2d6865ca4eb101469285c50066101c69e8c0d088e49d293bd1d90f8549d602887289073167c20384051072099440f4839835a30c461a8c290b7a082c1188233185e2f9c61c802d08a6014433785df0c121f743ef90310686105c03984bd02e606240948c22906f06b40d78839106e008a939c263185149c60d781ad20d230c42ee81e9229a008c2038c35088a44943048c2117ce1f7c0168051068601c4937c0e50cc945360d781ad20d230c4012804117ce308c229914d0c1213143ef8c430686175c9378189185e08c4936526f835e06ac00080ff01ca036c61047c18ace0efc3e041d183b60742936c2f1041149ae10c8369048149a6091836f0339499e2e885cf09a5499636f86230a9d498e0f581e9052549860ec8844a4bf057c0b18022a4bb0bdc811525b84a20a6234ac6950d3616c292cc3e10b0605940e152578b4a1664353525587c2054c0df52538b0605540e052518b0605540e1416187c205840df524f8a8a14fc27e41d183a2257a923c61f08c948761eb921ca0df0e341c4821b20dd408e2eb820e8537086c11c429785360e5414b46eb8aee408a24ec6eb093a491a926c6511f65492e10c9195a32a0a52924c5cd041d491e4c989df055a27e291fc6ad095a11642ac87410df948a6346868f17811bae37589f8a44f158c91f42298bfa08a25eec557113d044625c811097770f6c80c425f87761c0c12f4b91877640ca5bcc3bb0e060fe25a8c57d07ae1acc91346eb96a2258424e86eb13252d2e03082268dd748a45a58df10dd60a8c5404b4ba4522f745bc8703101a1ffc5a5862d076a25ec1b883f307262eea5a5cb9105462d2a5c8d0c706e22aca5bccb7906ce15f44128e8117212de691490c716f23f6a914c38b07120ea41dd83b712f60dc44fd862d137a1a341eb857d0dca1ff47e386fd1d021aac35689cf13ea056c19f4fdb87ae3f6a5eed22917ba0eec922c70507f548a64c98bdd218e48a27eec3d31fb9490e2e9820aa4830f6c80b523f8e0640ca91ec55d0dd11e4617986a285b31abc15d87910df9096e12d82d8a46f0cac0329046a41319fc15b4b5193f2258424e920913262d444fd83bb0e061bac914c2a313512d469048b51076a18b4914880d0ffe1ba42ae8bd4a45b3f1c914c82513e1489e0a08701243b3f2c0dd52178182447243cc0b510f1482e2e98208a413232c0e689f696a32d4446552078abe39fa900c219052947e62fa865e88e7) (ReplayFast.packedGroup 6 0xd0c3ef916b0e461c7439290310b7231a40278c95a18a0852538c051086923ae2a18549035e40f45388cf709fa35ec62288eb22ea318a538c44120a230fc5388c9298f300b42dc840d0f36105c28084bd18f230bc3c68191193931e667d80f50f1a01c40b98c79009e33cc8a28c6a98f333ec07a807100a21e340c18173035a06bc0f48cd104623254639804718f132560d58c9499f7308c62182f3025605cc0cb8073009a3092668c1ab01ea1e340388173030601446688c95a46e04ac1798c9499a331cc8098c64998701040974c79880e008a634c02d2252105420b8467097a2c3658690511ae92c362e78aeb1af6458c6c24aeb8b9e19dc8958d7f19f62b8e30e90b695bf35246a6912b1a8929c60c1878c92030cb435d48438b46191241dc20304e920c62e884810849207602887ab832a01ca3bcc1ad035e4502397c5cb23e510c63af806e8027004c2188c0c8caf06ac234c49d195510c6009838f074209ec40e84311a4a30f401280f508d2334402086571aa2114c39787ab1a7a1de46b2916b06061f6c2ff871d245e33aa3bcd27d05221de467547ab88a606bc0d580510bbe01c41a180e324f61f7c675916b05223592397c013071e0e8413d881d086234940128c3d08d2334402086571aa2114c63c8c5b00961cba32bcd250cae111c82d8d3c8eeb08cc8f9465798f2349429d854909aa13044f9446981ea06f43b1834308d2354482d8d3d00a2111c0384469837a1d8c1a180f508a645d4038922b18b6013c6b2927d052233aa218cc3d004a0114021927319a2303463c843108d118ce026817700dd11a60c5878d01fe112c22a8c5b1a7a48446a84431987a1c94391905f2142427c91c81f10b22170c6a88d0b1ad210c48a98d3c88630144225818b218229c421a89011ade0da426f87aa85a316fc33785df08920b42217c07b01d6025a168d1d903e9004e168838f074209ec5f382650a9a14ec009840d08d2122c4ca4013871e0e8413d881d00260b445f382650cae2fcc07b885d231a301413281ab093a03f493e899705020a44218842f17f608543a881f485a3004c1688633231a30d2319c2d1002620740128633184203bc3f08c390bda1dd42238e9518611dd601280ef0fc230e402880710e4a1c8c818905f0e3a1dd44188233185617ac8914775985216fc3ba4831804a06b40d79069008230c461184e920e6310a3bad273213e30a2319d26f00a2009493e8281052230ac61385eb042a49fc3b68c310686010c037818518450b46009881d004a0e3c1d0827b01ea18cc3ba805105a21f8462b927d05020a4467385eb042a49ec3b3844720be34840fa804519991f86028866f0b6a11342ef921a85a303d4132802500f61f841688d21008a33348eb81f485a303d422382d08fc319bc2da844d0bbe1f848ba4775804a463407a82651a7219bc41887250ece1dd415a82811076010c639927d18aa44f407f8ce302ee06242fc904b19160cac681483b8a9a14ec2458d1d08d22c2a418c5b50a9a06b42a1853b0a9206bc818905f03ea457c8348d1d08d2114c20a4779809e178493d47658ec60d0c3c646338eca16fc8f587630686004c40e8025035e06ac82d87790e5245d4028804f18aa18cc67147798ef217b4225853b071e1bdc2df91eb0ec61e8c1328025074209ec6a2854d0a763a542458d1d08d210643458b0c8fcb17b474a4765802617b440e87650f431734305476584ca0e3c1d0827b0a761de437b8cd70eca17b42a6853b0f423a5424547a1961a3a54346868b008e2b7c0928b068ef3172484a47658bda11a474a8cc48ce706bc0d586338522038a168c4690f41004e1d0839700260a64140881d035e06ac1688673182218cc5f34727a0be1dd2319c66b04ca0ad43ba87e520be18cc0fa8657980201145fb42d187420e5c009829505320a0440e80250cae49cc16885bf213e1d843bb8727056a19bc3358d55187e17cc9088d4100a21ca42238e951a511c9e1d0839724de0a6232bc3a1072e004c14a8299103a0e3c13d854d035a14ec0d781ab20d2122c32b867381ca036a32bc041035e06b48348281004a06ac32b87650cd61c9c3398265056a1dd43bc87e5068618cc0378c6f02e605dc0c48c8719fe208619591008ce730c422386728e4f19ac0d781ad20d201c439287230e4e40c48508777056a09946188c230b7a13a46219271187208cc2f990728ecb30fc694826508d229cc0ff821904622b7c575834d1a19195e0d781ad20d20144339865707d63502339c3eb1869195e3358265056a1dd43f286331a3a0fae2ff830285a300942a685430a7615249398c2919a603d43358673056a1dd43bc87e5068618cc662804318d20ae4037805110750ae60d681ab02e606240bb8cc319060cac0b34013903a0e3c1d0827b104249cc418866b00260b445fb80f505721d9466042b990420b440098bf701ea0e3c1d0827b103a20c43359273004a195c339904b108608d46618ae30e4e1ddc15c83eb19312b8e07a80250a9a150c29d8549032a03fc0378c4d00a248448af4843804a19ac5fb80f50ce6090c666832b19060134421807100de114c0bb8cc5008631a2421c5dd0b6a19ac2a685430a76152439383430eee1f7c41b8609189a113441dc30322bd19ce2ed85ff0be6332466680510b6a113490d4657835e06ac536828901c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1845fd804900c630142f582150ed21ddc02f81ab05662fcc42e81f910b20d1c0e581d3108a21bc1b4886120ea218c15d911d10d935964b980d110b534d6132866f056931b600a8c6d00ca2fc405a8c15035603f48e78bf2993b33dc6044c6d816a0e841cb8bfb05260a1460a80fd10bd305660a80f901ee2f9a60acc2701ea2fca593cc15089e2c9a60acd1d08923482593c4431a712b9661c8261199907c60f88c30959f15342a1853b0a9230d4130915e950b326c1438cae915333041428c4c83e309846624093886207c2002c0050125225e1b78238907315341d08543072e14ec2a481af03560a5441c48898f3e104a41fc19518d91d9603890b3018d19ce027915b018d005641f8765002a302461c80f50ce635541d081ad071e0e5c0d78d110532315c144889720d209d4666826101fa222244bc765002a302441f86731a2230e462b8d551a42225c8278ce6912f012c2289204910303f4440483f8eca00546048d39089606ac6b2401580260e841c785c7002a09d4305877903f6184a262cc2b19de338c5758c4e85ab009c0168c30802b004c26282d5193a19cc00985c707420e5c00a91cb0529183e6508447194517061c7839707e500563398013098a0b542e3860f002a49f41c783970b82225c68c86898be2182a30bc2370c25183e93e80fd0b5b16b4307888d054622a2307c29f054e22422d6c8890b5a226a2e0d2830be608ac11a83f28b5f3eec7ec87ca8b5b0ab444a44c58b8e120432285a31d290b563398c1117ce0e841cb82d517f60a542f2927d17d601ec075805520ee125482d8c0485ab19cc00985c717ce131432386430c2e168c0d781ad0b5e16b401182d51802170430781af035a004c2e386430b5e16b401185ab0466011c60e8fe3024a1a8a2e0c467006608ac93e823317d62fdc03d80eb04c2171418ad1eb2126025a16acc0118220e841cb82d5062a2fac14c8289107d0c562339211180a178c18a82350c1d0c562e08233062917065ff8c150b8200cc1ff838f073a2fdc17d81e304c20b4c8f58ae50eba1d8c38987a30d12106241fcc15071e0e741158233046a2fdc5ff82fb04c20b4c56742d5980230542e08c1107420e3c1cb853b073a15245fd8295050e49f45f58055150a010441f8bef09b60bf416a8bfe950b2fec5fb91eb0ea2031a41fc2370c1d13166008c110b8e0e841cb853b0a9234d43ba8bfb052a0a1c41f823724da050c60a8bef09b61314542483f97fe30743768c15220617bc3648c1885ab131416a8b26862b0e3c1ce8315107e010417e4d359822440c5fb85db0be617c45fd8c05050e01740de8751042919ce69a86729a33112c2288d1c906f00ac0138c288ce7004c68c87910eca30e46048d21004e03d441b8ccd037a17143b183431ade1ca48ba804f18ae19cc6734d6f888e463469c48379812174c41b90510bb617dc2fc8f4319ce01c4391927b1a9935a6020925c9a9b1c743e88c569a33004c3b283a1071e09d468c8d35187218742e9883701ea009c4578d4c9acb12746534d4d8c3a35743d390bf1a711e9e02887a7218134d684680129a331d94009908d181120de0d781ad20d2463441b9095181120de41b8447212a34e241bd0951a411d9600983a1035a0e3c0d78765106e342c83482750f21342e8c68cf708a6113466d4cf7980a111460048378eca115441b4cd78512335c4b9483799ee1d945f38c1117ee19b413092390ec21ddc41b8beb1a2211246024cf78eca0e840d68397035e41a46858c11180219b42228c051a222fac14c8cf69a1706bc0d6906908a611346948d1d0cda342c688c3a1072e06bc0d580e320a60c0a685cd2907420e5c14c8c5119ef0a244da4cf3a2d644946284cdba31a347266cc7911861335e827823c99a3347463c8cc4993b03e407a8c2698f301449194c6983560e841cb81af20ae17fc14a80e3250626a2630c49d17e5311e02e87fa95d701ec075873d892a1cf256fc5f90cb923ae2fa90508f2318742e884810c891d9600983a1035a0e3c0d788eb0eca2f9c60085d120d209d45fb922b182218743688c15183a1bb4321476580260e840d6838f035e1b5c36886cb0f2241a413a8adf0eca310c6888cd7145a48ac027804b1aea33cc630832d23712b7e6228cd9145a48ac027804b1af633dc3398c628ecb06bc0d69069080a1d948958c4719b628b4915804f15d51d960d781ad20d2134456f8d19188e336c634876524712b7e3768ade98d306b40d581730306062c632832f02cd2b7e2e88405035a06bc32186470b5e3fba3c8c53b0a9233fc6968d350f2234c2475c013081a1b5c36886cb11d614ec2a48bff182a307460c87918b9e44ac33b86ed0f221352475c0130d961b4436b802d18d231e43ce90310e3a42843ee916b15be443466888eb193a0144538851700e5327664e8d4499f733ec2fc85f519ed33ee6bd85fd19dd23ae47585f70bf635ea668c04f042a0aa40384adf80261b5c6348c7920621f748b586cb0da2103429d85490bb6177c2f08adf09a623ac64ec5430a923524671867710152b7e00988eb15bd31a601686cb0da216e4392834320621f7c20b916b0a1232742ed85df0bc200b42dc8417097a2b7c2038c68993b0d0c3ef916b005a16e43929031082e12f46688723214229c464e8ade99a335ec6bf912b1ae932762fb861d080e) (ReplayFast.packedGroup 6 0x4c440800b0026187400a805f00c203140248c1508d6123c61a8ce31916009c03887230e3a445c882828123f23522247cc15002a0124062800b00c2017c009861d08d6003424788eb0279123e2ef80b5004e01c485387250e461c74850848f190a42c488b448f8bbe10d42b984010026187432681a30e56139c247911721ea0a0409f91f904de20c4698448f8c9a004c67d905088d734e461c8ce7191a009c2f587c900e23574391846b23f104f661c8c251856311422687c880170314005813d1a72315461a8013092645d4391871d227a338c00a800d18b630d462a80131a82123c249c45319563472247c01322ea0d0c3ef916b1062347209ec0130016031400a8049001a305409e844d0bbe20cc032848f004e01c485387250e460d0c81890a10fbe1a0c2498c5d106233ca249c065189619342494683802a019400984950926316c64944938bbe012421a84df0e56124c1088cfb001a004c41890511a51124e1088cfb0026174c006801d073a15242dc8415082e119c25e8837092608c410682f110fe1a0c5718d7a90ff436461e483799f6004c3698b0c89274144686448f8bbe113400981a3184230343928723206242842198435091e124c41882d5243e30c2419c015001a004c419883105a920ce1cb83a1052600542268049182a004c2a685430a76152403887230e3a20cc62780c718be1e9c8bb8c629067113400a8049182a01c4391871d072e0e84149844d227a198c262473b88ce11a62dc8414827b0054024800d182a004c61c8c57004e21fc03887230e3a04f4646806519ce07c62f587d0827b315c61c8015018a04cc0358013001a21fc5758d550bf2006e82880128017031400a8049182a004c1d08397035642e441b888100e21c94391905f214207c4200801b05020a4c111829900ca086c0058ccd1872315c64681e30e52098403d87150b22289c09e84348017100460a8015009220dc03887230e76428485c85df086a11a46268c29190601ec061813d028220cc0054469982a005402485bb0bbe004c0d18a2d184211a466c41f19a722b3c3e18cc8803700540f8823d0442305402488370026031444080710e46428400d88870fb231e4516866d187d221e87880128037005411e822100ca305402488370026031444080710e464284392905f0036333461c8c57191a06f43948aeb0e5634842e18d551aba1f3e3e78d5891030054006887f08aa34e243fc44d088e20c469047d9989a4494669428b892a429a0f8cc15110242e460a80fd10fe0a8c44340c5802a01a4062823d072e018c1d08293009200340098c91106207c46738cc118560a2c66f41f1802a01240f88d5519a630fc694828b88a628b20f8c837217200540248c15018e1db41a180711a4a0a2c53681f108a62b92062c397002a018c1d080690526019c0248c15002632446558d51018a317462b8c4f233e3142062cc0d0e460d0c38e87df1aca1f640628d549acb339c677916b19bd35460098cab08aa34f62288d209a4b315c2298c50981b00048ba8c0c99d73c543744cab89024182648c61d0cc317dc3304c5b8bf241423f1c03d0fc530f61d083972302442c8984c27839a2832606cc2702f630923f1c5d304e6082a32bc48521a1165686a884488d70a046a8446980a200b403890a70e4a1c8c249848f206242843b88a708027004c32b846918b6018c60644698cae004c2348c9100ce3032234c4691a4a30f40d58cab0b2a34f42348d250026003423585930fc6176411e4caba39e32aa61ec0e51b0a30f40748caa8b2b02d469e8ceb07420e5c0d58293050a16545144d3d8cae004c0348c0d9a7a112c6064d518e3a0852234c1ab08d211446064611846e1842185c28503020c2c07f90b30425004e0098d751aa20e840d6838f035e06ac6068cab093a114c6929069007e120c6b24f438ea2427a6c2c03f090643426bfc3a1071e06bc05580af007a09da6bacc0d20b634f40d580150b26349422384689adf06b40d781e900d2008a6b2c277016134d62e2803918db42bc84f4595836632aa09dc1e50e761c7410a82130186165409d800a97ff15f40dc4bf1801a038a5f3c5b50c112b9e03080e295a33f441f6488b80d247ea393cc1510b513ae2be91731f96422a1f4d239056b1c9c15a42b3802a31b45f5806117f6017c5f882b31aca0fa411b8bff06162f9c2758c0d04ca0e3c1d0827b073a0e5c19d8c15111603445688af1054e0fcc57343e9802a31b45f5806109d6012460a8c0d17ce099469a8063180a2fec2f58bf703ea0fa43ae4d658c260aca69acbfb18223066335877689d70acc00a8c6d17d6018c0308bfb00be0e841cb85c71832304414a8287115613aa60cd08d05651dde1439157018d0ace00a8c6d17d601845fd8c1517ce0acc1438c110502302402f8bf100c600341d0838f0eee09ec60682650cde267a3bbcc051ade18743e486610bea3062159cbeb00c22fec6048063180a17ac02f8049001a08543b4876d0e3a1ddc3d687db1a6a30346b28241056603442758d6f086a137c4188c0122d643646084d6f906233da275cbf117f630142a18397073a152460c83450a0613ac18b8b3285672fac6b2806117f601240318c050bd608543b487771a6a30343b3905f24722fdc2e9805f17e200341598259041e0dbc1778bef17e605d442242b397d6)) (q (ReplayFast.packedGroup 6 0xae42f5804f00e209bc6a68722827f02cc0768ce7009e002c06c8d21005a004c0d1813f00e2333439285d30fc609cc107903104820bbc1788c7509d2356209ec0b301da339c027800b01b234840168013035e04f40068063034604fc62b8071199a1c94391827320621c74058912308ce465a09ec4070166002c0d681af027a33340a4c1e7007a008a09ec0ed03de08f44bd40ed8166002c06c8d21035604f42038d6f00d200ec01e8c75199a171421980ed0292341c0268c8d104205cc000881f0e4910ce07280ef0cca315a0a4c0b300160364690813d080e35bc01e8ccd0b8a00ec63a8069005a004c0388d350e4a0964818841509d2119c6ac85cf00ea31a209ec013035e34e40a4813d1999052602880d91a4204fc01d8c7502920ae607c8ca682931714028802d00e21c9481891d2827f036469085c5005a004c0d781a300e234d43928259206240ec05840d9802606b40d78405007e122405890d104b209cc0728ccd0056036467381e91ade008c69c804900c201940388c57191a1c94391905f2142427c892872b0b8635546ae8cfb0f9d036601580e5009e01c4392872320be1c7484f85910fa203ec62b40b38016004c0598407027e0094016802b005235bc89d80d8827f02cc0058013027e052415c84910292101c2158d6f007e336a15cc00b016604fc0a48407057235bc01f803b007a34a4336843301ca03bc3328c508573002c059813f0292004c89d8cdf091e013c62880ef00e24a0c21f414980261214006804900d2018c86880e5106201c466f814918a104fe059800b00260e841cb81af081a04fc15c800d0092018c14984851922195c05880e504b209cc0388d35115210fa15cc13f0166002c00982b909230e841cb8c91091e0a4a15cc13f0b721034005848f25060ae4025843f091b03bc038443f8e460d0c38e87df222e359215ccc4f091a013c3fd413f8166101c00580691ade00ec09f80e501de0ae43328c48857310fc03480ef091a17743369224827f002c05984071ade00f401d85ff0b72004c15c813f22d6414463e413f8166002c2dc806909221c94818905f082e463403484071ade00f42dc813f07420e5c2478299111640e41218369119512460c58000891b15342a1853b0a92123c62f42b9801a06ac3ee87df2062417c1a1841700e200040268173027e3194410883e827f04fc15c44338356331463785bb1a52177430487dd0fbe417c1a1908f000218cc67f81731042321a09fc11503ed03666628c6f0ba61f8c139820f05de0902059c00b01660364012802d0056004c0d78485016209cc21940d98026036409f81a381ca195a09fc0d90026068c242805100e21c9482f90310026023c0d780b104b209cc3e1813f086720c466241a3802606bc242865701f602c462a825904e6012c66480710ebe1f0a06cc0130c3a036424281a281b300f401d803f001a023c2a685430a76152412c80a101b240c482f87c322be331409f80f91931036606c81ad03561c943d4807100e603bc07c81731946177c21a84df0cca05a46248177189503660d781ab00a2013c0258ce318aa0a4406c41a3807a00ec01f808f035602bc07281a30e4a01c40008051009e01340b98d1d18e633246718c8b0b7203b44108d028347004c82f81a318de33142dd81f70c8a0b5c2e78d2c834740c4009813f18e613a46a285cf0c8904fe0d180510bbe01c4853872321421cf421a40b3801602cc07280130a9a150c29d854901de04fc2198c5f0cae11ae00686648867177c009866d0866121486880af004a00fc01e8259198a16ec93b44338bbe014404781a3005a45ac3ee87db2062428421984350922123490f413f8026350424286571b0a02bc012803d1a3a0964664916b20c61f0a059c00b035a06ac09f81e90d06124c6a085dd0cda11ac8b585b90fba1f7c8188343082e01c400084bd009201340b98c8b02ce0cac6818189016631ca235c013035a06bc68e8405007e008c23580492461124e0478013034606bc02885df214e01c43928723068640c482f90a10fbe10d424987650e7a34a427384890f861dc612c80b08e7b15cc2dc873d08291d962b9808f034600fc01e8d2919a616e4909873d88b21dc2249c0130cda12548b58c79092600fc01e8cd0892712140d7849301f602aa341c1e9002606b40d78025000600b401584e70cda11ac39e849300c2008c2028cd1018b09cc062446b8a9a150c29d8549035e457c2358d1c89cf06bc694846b19a5124e0d78c5108d63132247c0fb0cc911ae2448273016109be027800d004a49ea09fc13f009e002c137846b001a00940388149107111ae137804f002606bc2428657016203ec1398c5d19a600ac0a4807084df013c00981af0cda031c3bb876d04b20d0c0388025018904fe0058013035e338c677866d18f2330409ec273007a031624280b08017004c00a8c15001a0124062800b00c211ac440813d1856009c03883430fbe20c46b2413d802a002c030846b00260314440848f00be012460a85e1027e0b540138029186a309409e8c3f1846311c85a85b7185e44cc621413f802a012460a80710e461c7488b8287002a01242f08c1500e21c8c38e821721421c9402f80b5001a004c0d18d411926100485384350ae6139c09f883104de34a2247c0150092305461c8ce71aaa009c3b2446b818a) (ReplayFast.packedGroup 6 0x12e42a74b6587ae2d92681c8131f9204da67fc05f02cd33ee4068cc899ef17cc8254cf38b06071a677c58302ca071a673c5fb0d75338e2fe86ba99bf0f7480b4cdb8a8e14e426a4cd98e1a1f0266bc70d206520062bc880099a7055c8fa42e587360b9413b4cd18db60ef457582770a760bc437b4cc9879a3f8232fcc3f0cbd31263558133189131a62f78c690d7533163578f6499831ab422e4c4587ae15f46228fda995f19447904c998d5a2e82631c3d718c5324e160833a991b05e46dd4c8b8386017c7ea4c878e0a0fe2642c6af08b9320e32c8f1e98fb17bc35d4c799f92204c3414c738aee0f5c2c88141188931be1ea901498d316743064c658cb22f6a5fdc3d317f5318e1258293206e02d43268c6317fd1246102849097f7194c5fd8c639f963f6a630c1350635317e0b181c098bb0ebc3734c5b8d561a0a62bc6530cc63c8262ac3bf1f6d04c67f881308ef715e43bd4c51807e1352627c05f03352b3e5678814989b444427f4c4b89ba13fa624c683188b3f2c0db4c438a6a15142454c3d879630f243ccfdb10f22ffa61fc6df049e0e9a5fdc57d17f530f63fe8807061f0c3c567427f82a209fa61cc1f9047530d63ff86e8984b06b41618fe881af035c6124c3186a22762617d25f03852e6e2308b9a985700ec09440c987360e341d080c898530e6c1c682fa984b03540114c2383863fcc0b64c218c5a2c22608c29518220a62064d00901920e9a608c0610459303616283a697f702dc0dc427d84fa0c025fbc3a72012093c2d84aeb877a2baa5f3cad121152e6e0e18fd500be03725b2c0b90af606e2586c20304f12bae13b82df85be0e9a572c4b309a52b3e3cc83ec944f15dc0dc48eb828215dc0db48a98c5648f2445c25108f909f61cd827c910f092c13b40958a8a0252440c3d116c90c7e222831e8617013c185487f8bc22f9a3d5c04f0f552076225881c8f4f112c3d3483f876247da41cc3d5237d0b560e482d484df170c137483783b64982319c0290c650ace1598cf688bb15f422e4833877a3eba410c455237500de01b91d2903f042c8d347d98a42452a0d3c0552245040e0d381028d0715f4341459187a216423e7c03924251d6602e87588f6b114489444e9806e13a2395c05b0e551dde1ee90aa8cb7125433585e30512186432d47758d963d8a23dc1ab0f690b9e2e9847a820f0b9c083443f8baa10fa3b8c04523851d961dd92268ec30114844475187ae3f3c7e387508ebf0f7492847518afa1a0c0db86ab026613f239ec5550b111cc62c0858e8d13418489d82748d070f5c37e42fd877e048c34e82fc8caf086472545918aea3b02187c57d1f9e3f1c0db830f0df914c61ca838904ed04de2bb8137036d11f61ef847c89cf11642ac8530898b3f5424e4493852a0a640408b9a89230ef439882fa890f0ebc5e743fd8c7e0ff223dc03d04e6083a1c1c47b090e153a198c5cf15c50c7e01685b90bbe0c7c03987250e4640c485084170a1229c218fc5df005a16e428f8517231e105a18ec31f07060c72117c22f03850a3601d8330820f041c146448f809e445a21fc043236910ce01c85c5082d05260d681af02910b5e2e7911285ab073443742b3889a114c68e426f85ae07da0dec00d20ad068e85482148037017c071400b8016004c00d81a3016630220d1c1a300160acc009913b1802006c20381af090a03ec5f581bd1ade02c45fd825904e644f45fb87670072417c3e141bd8016068c15980fb17d6180c00d83a1072e003401e918d18220a6466b41a380160acc009801b016630242428657015e2fcc0068025007a09648c68d1117ee1f0c6088beb0ec219b414480f12469006e00580130356006c159913b19ee318200dc01b0016302209fc05d0345006e00985c72396004c2e3909500360034024800b002606bc1598c1117f644ec0638c010ece121482f80b104b209cc5fb80c58072171484f401b802604fc00985c70ef2182a005c01304de002c21988311a31002e009800b0b8e1a24009800b04de0314418801b1a3a0b5400a8c15009201c4391871d037a018467180c7211a35020dec543003614ec2a685490026002c13788311a3a0b5461a80c5182a005402480710e4a417c0de915f0e461c742e384911a82031c3ba8ce285ab004c0d784850cae03ec05880e518aa09cc0258cc9005601c43929031035e34d421f92128037004c137801b018b00ac01681af10620b540628cc4803701441378013035e123c00d8831090a195c07d80b101ca096413980710e4642843ec8d3518a24494694401b801617b400d401d803a430a248c5ed0c3a0e841cb909b235217b430e90990029123e009800b211a06ac24e8051182a01c4391871d0b8e123c8e5842b098a4a0c3ac448f80a2305403887230e3a00540308caf018e326a21fc4670ee110ce00580b300250a2e2f1828a8573074c45e428b81de0a2a137c013027e002a0d1c5eb205504fe00680150b8e121488185a30c8a028424284a4827b003482d40ed8b8a47a206cc7a50e5a0002059c5f12205002e00983a1072e002c059913b01b2113422984851a3a03b4006803d1a1634a4688829919ae3142076c407002606bc6b786570162337c07d825904e617846288cc50fa200ac3a887c281b302cc0058013227634f2059c00b01660364690802d01da339c09e8d39027e))) (q (q (ReplayFast.packedGroup 6 0x70c24e4d8586a236127f4c58107ba070a6acc02d0b7a105a3b4c2f11ab1197e1de8fe90cbd1cde933926d1c3113d627a8380885f069c21787370ed149b62288f6ea4cf110c2258e0ca2d3009c8b45261805601c292ec04f00e142f62f590bca47b19444a3507f9bf2110c6fd4bcd8ae2162483f8682962b2c543188bcca46f15fc7c452358326376a919c56509a5352600c8d48a463029413c4a7d8c5e29f2617c3dd185d489e38184ba9fa7157c7e95165a4ce190436f9164a0cf0aec833522586da49125cfc2c106c62e7a90fc3b90eb5486e2c284a8a427161438652058be210ea31cc6390d321bda7f7c3ab1fdd47fe2c291fb8e1a0ff27f1c3d703750c7e028831e9a231bbc688481d8056207209bc1cb026d1dee1b48fe289270f543bd426f806a09ba0f5c3a10016189c1c7827a80ff017403f413b83d6124a029c053027529661e88a5885b30f4416c4ceb8aae33aa8fbc10d09f112462e48490a3eb25540e688bea3d70bec8e682f8a3d30ed43734c35875e30d28efc017001a02c28c7c119231d47662aa897c826f0f2409b504d87ca0e9a71ac017001a02a26cdc5ff0b6136366c68d9b01ea38d2312d04d09f1095612a862484fb09f421145378a8a14dc26b51d7877e1bda8e9c56f2365473e1c9838905f547261e5908085ab161416a5195896a46528e1c4b502e144362e986488e4344343908468a31f12e48c751bfa37e2644152898aa37f0aac15089a6a37714844f751b98a4226a28dac52112f5324e0ad8c92a34f17242e682faa347172c213519f87b20f6c81c427d808a09f216ad08705aa1614843885885ab0b5442251978d5e275a172c3bd05c906d62b8871f036907fe0ff80468147028c01151958586468a8c7c2c323bd462628789e6a2ef155c2aa8a0697ef0ef45fb517592f2074c4aa516393c2074c4b1493d877a24f215cc2b922c6257c15cc1d90571458e0e688c8a2c317442104d8d81de03ac6c6515f875a0ebc4d042e98a46143c28c894885bf0ba416f515b83360bbc0cf48378a46148447946f58b0a20dc37a886484fb0ef401f804304f9455e1cd838d0601454e2d2840aa29b017c0308c9283a3074443281d310b130e61b78c38a2970a241428edc9ff716942cc86a0912f07e444b4487890e0ebc7fd51458ae20f243a5c5890e9606e28a1c02701ea1f8243ccfc71f9e092c1ef8878a2670064006812e97bf20e481088a88fef0c6c3fb8cc8970b40843744821891e42cc4104b7d8bae1a8a5b6cb6d17be2e125b6c68d16f924c61b2836b03d90cd619a9132923b24c448e8b6c9a1b003c68640db801e003406d5133821644ca8a0c36f03fe08e2899c67f03d91d361e7874c9a0715e405d8d02a26306944b54fe3829a3f8a255c5790ca212aa7dbc2471f6d44ae1b383faa25305047b24c2f8b0630ba380c3d10e011d3e3a78bc6a24b160c8874b7d8d162df2885c62d221524761f3891ca247010413a511d875e1ba2851c5fb21452e6e29f8b9aa2271e148895117848e0ec438851138d5e3182885c68d0dc9318615d834b18c1340e32c8bc698930f5c68190149843198c3004bd38ffe22a25e8c3df04320f5c2be865718920cf258ecb1d17a62c7c3178be4963b2c743158c20963b2f4458e43fd87820ff248ec93106b6247285cc1fb217143c632690a8a1a30f041d350c584ea1874861c5d30c813d7620e80468a4f149c7ae50c186960c6a5efc68f17bd19ee33d86a2a173029c13a50b58d0212e40f650af878218fc6ae8ffea15b08641ef8c62a15308641ef9036a00b0f2c802509987a21c04359813921b9424e07284a8a11f3f3c7e38878a11b1c147c5508b8756413a844c3d923111c062ba8700a0ef0ecc4544f618cc63d8283ac1fb014e09e2632cc6516c241a63288b5698cb194c632501987ba4062833c1391ec9418e2f08216a0a70f741dc83f8a09f0f2c7f7503b8f2a3f1c80a502b8d5e40aa498c35706b224c2815c3d1069a0aec0d2857d0d06117416c880f016a09143c291510525404e35e8600a01317c42d841ef8d0a07ba677c3e119dd3fce1ef821906ca3fcc7e488130d063f6c355864d23293fce1b283d70afa2ffc0db80b502663fc623e839b0cad3fbe1ab83ec9fc70b1c32b4fe1896a12cc0f64fd986ca0fea7dbc3cd0ca615d452c4faf807643ba7b2c3d10d6643742c84f6384460a4a78ac2c7074d3b06125900704ee00f416dc5cd041907be0f782da9b77173413c4d85878a0fb243cc3d710f10b7615d880d101e1dfc3c282dd02f20c6a475c3cf11d535d62cc86a29adf042c0f64d65808a47223a6c1410aee0c6c3a681b69abb09ec13b8d59807a479a6a8c03d00760be264cc6af193135361e590269a9300340944d4585320a5403090ce9a8315f41eb81b69a7b0efc34e85670ded2ffe1eb8bfe9a731074092903e927724ec4a5c5250a3e2efa49dc94b0a3624ea306c5c90d4216943064d35876e431a5e8c63117a134c632680b5052d1afe2fe86be83d707ac0f48294870f3f6c1eb857d070d1c0635987009a5b1b7c856478b8b46190a189cfc7062619347ed4313879e06947e78fc717fe0c4c05a878b048a0a62694cce3052d3496116806505250c4e1e8857d0d060c4c0db4d1d896205b2606c6dd181908b614c82930bf208b268cc56520cd343600680dc9a1719dc81686a09a0f) (ReplayFast.packedGroup 6 0x341420982e71a8600048b546c181b20804360841281b3104c03b82310466079c34385d701b2442407c8cb50da6327a06cc077046608c420981e70d0e175c33386c3005a34246ad819501b21402361c6d70da2344a333c6c3040201dc118823303ce347c6808d230d0e175c33346c3840201dc118823303ce17646b586870bfa341493f8d3a8d8303e465240018fbe0d0c000818f19491a1e36f86dd080e366a333c6d31a5d0806100841380ee08c49488c1e8403112c10042e78dbe2b7a100c077046608c41008d0905ce175c36a8d5a85cf01dc119823104023424028842b0dba15042a382e71a46104c6ad86c91016357a209c02d00ee08cc1188d090dbe1b7436d8b7d0d4207e417b84bd18ee06240398725206235642098d5308ce1922173c077046608c46848d6b0bfa1b3c6af42018dae01dc1008d6b0bfa08c43658d16840301dc118929f063e06541008d2f089a177c02882e70cce29c2173c7af0f5a1cb43ef80730f1a1fe40148c331a4e31c417b82e68ccf137c03b844d0cce322493c86dd0bfa0ce4361466789be1b7439591671a65080603b8231040116de36e916684031b4c94f40778cce08045fe807719c216dc18f8ce48b6f101c36f854b074a150429c81e70d9633e485185d70d0d01de10080770cce16dc6728541080a079c2ec85390dbe152c1d290a319f221fc3628cf48d0f1b4467a45b78402199c5fe85d9235a32ac616914319d90a0e36e8ce68403080433382830da2305a141c87f00ed0806100876d06861d9c818866700ee0a0c43f85b7009e19840168453082e147c7d446618da234ba2cbc5b908a644ba141c6dd0db61f4465585d907460e4429c8547243246b426b827b254d0806027866700ee0a0c229844d10fe165c10086871a3e031c3304687880a17840278217060a1b740f380c70d0e4a748128d470d8a352a343c6df0a960e942a085391aee350c85186c51af9165e06385971a3e198694e8d2a8b2f1d8422dc04507460e4494a428380ee1b7436d87d10cce1b0414187df0686165c016845b24ba03e465a4597809e01dc33386c10fbe0d0c8b487db2142031c89e85e1042e0c1424782811a56314c61980810b2e4414644805f0cc2347c85e913f09be03948368071005231c2330c6df0cc1165e69586df23f234ca22dc6d10ccd0a0e2db804f018e178410b8305091e0a043e486090b2e1b14343802d07fe123c1548283009e031c2f0821703ca49743928343206211a422d912e8d0f1b7469990251a55165e3318d7688b71a1c2cb845b0c3633ea43fc6dd0db61f461788b7c8d83199c02780c70d821f7c1a191690fa242c424747d18bb246b462046c1809e031c6b580450cce01dc11b87c90d8217d44188d668d831f2402780c71ad61f442fb86c08fa332ac6b347c98cde21fa360cd6b091e0a04610466780ee08dc0f38c0b19d24a5c9559285080a01146b585db0bee17d469d8d5f0f92323c947876d0fa231643608666a51f013c954528580ee08dc6058d23005a4aac94b8ce90cce1db41a1928e8ccf013c36f92ad1abe17a410a82170502199c2fb8d3b250a1ebc396928ea55b1b7c36e85f5204a199c182828104254aae94b8077046e302c674804f1aae031c3b683432556348c016928ea55733a40278d57018e1db4954c34322d2483c61d52a785de1d82360c05f004e00a461d86c118ed4a5e03b823718164a5c2288d22a53b1b7c1d183990bee426e377909aa52f01dc11b8c0b252e4a662258d3aa52f35ac03b823719d2302c42085f70ec2355c177910918ee00a4339818519514a56907883104f54a3e92e910981f232a2420c5d9108246b461d484187460e440478cab04f501de1208077253e15041cc839f0a8e079c2e690090f4217bc2f6833d108213e49489109172648763568d86a2131abc6c34841873e0e6419e81e70b9a40242a085470896352c27c9296886f15f490e430da21242f203bd29d253e079c60585cd2012301c03b8d6b108101de5fe85eb00ba0e8c1cc839f0bde17b419e8c1b052a304c03b830d050e1db459b92950f5a137c3288436908340246038bfd0dbe1b742d8884118364a3c184c5eb00ba1b7435c83090d7521065fe86df07320e7c355833d10824a62804c6df0dba101c80452a58dbe152c1d285410a7234cc68f840721454a8e2fa8c12a54317c4120529fa522346a09fc287027e2d263288b4890830e8c1cc864d050e0a543578840a53b180c120529b8dbe42fa94cc65d18253ea62298fa8a52f0e8c1cc829519ca350c1868287252b1ab459952939a6e111c60f529187220e6436d83f30e0d4a3e9478c030896347a947c44308a2301a63ec6dd18f94a3627d86bca5170ae446a896b039627a2944cd1b0d9a361a943c5fb06054a1635990bca4ff1b346a5527d8d0a189c371527b8dde0a5293ac5990d7135ae36f86dd03ce10142ec85b09a1f1b7c6b58d0122d642fc6874d6b880e1b7c2a586dd074a150429c81e71ad6428c2d885f724ea49e63668d32a4eb45ac3668d7ca4e7359c8b58d269ad7174c2eb8d6b0bc21b4c67a4d6b8ff21b4c6b5413f850e04fa2dbc5b90b6e34ba913c3bb244d49c6131909e917717547e9422f865608ba459c62b19d522c645988bb0c6222c2459c62f0c5a22ca937c5ed0bf208f20d1c5e1034549b632990808e9715c42ab874aa4cf)) (q (ReplayFast.packedGroup 6 0x36042f1805b0f5e1dbc3d491d519f920d632c8aa88f5315042a38ae880b742f421a8cfd00b641e464b4691880a202c3c68d63003a353c0d1800119ba1b7c36e85410db6151c2f68add106a2acc83985b11b0616cc2e58d370d221ea485e8cfd15d341e439585028d2300e4818905f04021a440fb4add8bda1b7c11a8cfd0bd6017485e87af0ede3252405c78d1ac600746a781a300023374556823519fa307c2f5805d217a00ac3d7876f0e5a085492e82a917891e363c681a30e5633f400e8d4f10163604224800119ba16ec623480b803a353c36e85410a8e2b7467e880b0f192b763c6844919691a1e3578ae887d311341cfc6af152d013607583e8803b01346c3854107320e7c2a3801d1a6e1a1c64b84fd09ca45ec67e8345062e2e4c2288c1e8d0f01346c386cb242a358a00ec04d003a17c4343478d8d96361a343c6871b0d00760268d87003a1a1e3658d62803b1b7c36e85cb003a415a026c541073211043c6804d1ac617ec8c886df0dba007460f85cb08a234da026cc1f0882325c0d1800119ba00ac026818308aa01cc391871d0e560a0c67e830520c5068e3438d1b034631f43678d868d0f068c6a881e915ba353c3438d1b0002337460f802b0b92172c6c18d3700fa1d8c3d187b495bb10146a881e91a36000466e86df07461b741c8839f1ab6358c2f985b10b92172c2e391a71b064a4c6b9827705a6098c56e4d5b8856354436e854107320e7c2a38d5b10160cfa6adcd5106724a226a8c3051a36000466e8c1f07320e7c67e833d067611046a790f50eda0d0c40e4cb58bea0c225bbc6db0c9632d45b8d22916e22dda6a3c4b109a51d4e202827b04ee02043a94d23880a0f7c12582c11fda30940d781eb1aa2008c8a68f6285f30e6c1c682f887d309841f44a8d9a462672051c405013e028a476ca8d11e20d5c4764a8d86b20d6c54640e781ce25d2699c4050ba62b8a0a4c40502920052444c02d111201c25e1c01121fd2efe5e18509177d0c8e0d08323033534be8b18a029a47255c0e989909a3f255c0e688c09a2f0dfc1f64d1389263f2c83e4d0f81a64952684c0d307c64102682c3ab06aa0fb2680c3e31b8533ee2c188da907315bc41c4cf998ee0e9a67ac3d524d933b61ed903699cf0ee45dd4c71874631c266dc0b9198132fe810847287eb0edc1fa4c9f841e090a63fce0d18fe3862649c3b92031323e2dc803923dd236e06988da9913034c7ea4b85970a3f6a63fc4451c4531de005866f194d31c6000827698db00041d1839104ed31661d788a898a704dc7e8883c987710b424b44db8aca136a61bc3dd190d30ce7f3883c985b0dac1fd4bbd87962ef21fac35f07e930862238dd8977b0eac81d904e973f1ae490e4b7d8e62127256fc57f09f12ac622c865107ae02e44004a8f857644a2414c57f09f5101620288288fe30f743f84a7187b6429243fc26301891fae14880dc8b3f0f8c92844078bc61faa202c405080e167c43f8901889611542288f668b4f110c2248e028b3f167c2d3840714e2110c4804a718b3e169c20284071c0211243058e029303113c7074901889e182c70748db87c63f523f5c05d050e1fac063487f8b4e167c305484385820ef48e8484186c6324a3fcc3e303851f8e1db83f88fa3073446b479f8c3a188414c479b8b32210a073c115130101be073806e830301340c0473b8e3a42848d082168d9301440158c6c8d8716ec30441818056060403946c18d3a2e7a261c3b50c5a155c37444c189823a5c25f8e9e8983130c2608efa8ccf135488c84d68cc316fc93845dba2ea261222dc3fb07e60eec38244179596181c55742018072105a002c563244d0006000820100090e9631e858e8347346c36b8d6281b3350c2708d7c80ef013c60c40058fa2001406c80011561001633780048067013c0d1400588b601dc68f8d3f180e00043f18c370066199c69d80d90dbe03d4002916b1a86198456f846719ca11a43cf925c800b00043f18c37006603643ee87df20621cd41a186c100e20964002407781b2000436f86dd03ce101c03b83a51a46354c3f185d318761a1c2d8803319d2176c2fb8d57050e302c280c0f5009e480a1d2c6df217e0e9428046c181b2000492187f9004a1cea280c45b03ce349c2e986c325490e9620380d90dbe152c1d285410a72079c280927322d6174c34390a31a1e35f443f86c08a031f7481880d9000221046b387e3188200cc3cd85010d91210606c80010cda2ac23fcc6df0db64432330c6df0db6430a22dc45b0fa219842a3853909a61f4406c8001063e2aac25f8c168fa3199c06c80010a72151c691845b09a6356c25f8aaa8f93138467c47ad80a200a40c480728f1b499c65f472b8dba17f448046d395662aac3488a8e8d9b0044006832b02d9116e2eb845a84d30104134445b80021b7436d88db08b51b266bb88db18fd1b1632c86531779116e66d86a081b3199c06c44138db61c1206cc41301b24a6460542d5a10e0b54437441388261134222845a8827036460384530826347a333c0010c25036633380d900ee11546918077000221043b846c38d9a1b14680887f1a5d1b063628d768ccf036422dcc0308270004100c45b0ee10366227807708a2302a03bc1e70b9a4022000c0772222000410080770466301c22a8d3a80031b0433380770466080406c8d3b0462) (q (ReplayFast.packedGroup 6 0x6b428181ea844703f41ef90410496498c149822305920b9c28181ad074e0ee405283310c9a325423e898912f225f44ba897f079615742bc8f790dfd221645f8955039625e2173c3df04960a4c173904085930f7c1c582c70592140c4424c9587be092c14982230db60f0464a8503035a3c5264ac3c10db60f7c12581eb20e22212198c3bd06610ff68ec83e707f909c600082708b4f112c2d34c8f809e45a2644c34b20cd025629e8094859f00041674c7d8abe351a360c3bf0d8118e62b4863898e315f47f140c9872a0322324c0631a2111fe23f864885bb0d3416e4c239916308a098c6db026131861d88fb694b315d452c427da2c209f262ec1d322891ca61d8910a806300c439440958a920252248c5c709210b7e00082de98a70f3c63040c9874603221fed213188e0ff44b88987055a25e2623c55713111ea63d487ca96f70f0431f8b7a98830d3440d4bd997b23a1c1428f5098671b6c8684c13982620f240dc2bb1ec916a632c8f20862b00c418a45a1903616a42d081e903ce30ca617d14b185d30ce305823c985f39541438e58983f102c4234c1ba13a1e5260bc5810385304e3ca8fcf1f8e2fda601c55703a60ebc1ab8c33113d2d265a48e3917fb09941318e3697f3155c62e4bf797fe34c47ed4bf58ffe2f725a8c65901822d425ecc289050e39925cfc3b105b1064e0c38191032636ba5c9c187032205fc6d54b778322064c83f4b4984ca0984769433b87120cea5a1c2bb218122c60fd823891271a748f048918d9e1b1c7ad488f9162223c448862b11252c9614c85df05252bfe2d38e0086630b0469186dd000231c419882fa8157005c00680aa95d30f745bc4ad195a206da0e0c017001a0702571ceef0d963b9a56ec3e321552ace2b9842d093d2a061f180d3037d22b63a887948383160413f80cf038120d61258834910b092c82088358526401c6998274901719642a847eb8b0242ac20281c28f93072c62947a99f9e41f210bc02b009e3d0c10b427184d609c41d3478d80c21faa395c265012d1be6040803b08091236025848c8dbf018c21e46c5a27a42cc07f406f8096009c03746c38afe43e234ac14d02ae028a056c0fb01591a1e2ea86f68c93187c0428464880b101478c4643880a30ba2fac40517ed09fe202827e81af101406b40c9880a032209dc4050275177e2028ae28663101419845dd880a497a2d8c405208514e620286948a0710147fa44c5880a43321fbc405216d0fa620286f8873f10142d84023880a008a186d0570b461192141c2690c29068e0d18dd7088637520d1c45108963bca06cc5410a8e0a0c946405b8dba14e436d85470d46192c2ea84d4803b007494880d900b6302c0d1872b1abe444469d8001199e00ac88487a6834733a4000823d199e00ac1d18399195203e40d182951aae0a1c33985251501068e07c8001047a15041cc929b1a76112c18640d980b6007400086db01b2068c11e8455073e1c1431e84a50dbe15041cc865d0cc617d4644849d0bb90e7e1d18399052a2a041cf883519e10e7e000804f07ee0a1c66a8cb1145a03e462080fb11090c36262849d110a034c3314309809e49820d1c1a300b6036494d83a307320a540008bfd047a304c336828715150a3e68f899c8347177c06c81a317fa301c35686af0619068e0008bfd17f2306c60385bb0612311c95140d9a22203642ef872b183600045fc854107322fd493384c506560bd4609866d24562fa414781a32276300a147c00107460e4413b828f0d0d03668888455073e00741c886db07d21274281872b07d203642a0854709f2064449c40d987d20e642a092670656131417a80f9003a1cac36d87050db60364336870704ba22b2281d0190e0d0fa639585dc873f1cac2a0854722220e7c5fa845519760fa419586ad0a062ab21cfd1110a820e641cf832b24ce11542efc449180d0e7e2a08399073e03e422a84c5093a22140698b4a873f13743958c1b180e11241cf43e999762fd41f48ca48bbb1b2c65d43f78a96150429c8547050a4a0214ec5df0d850a3e0008bf904c6303a100c00107460e4413a913b18e1068e609800117f200e42dc86df0db617748b58c8f0fba119c818905f040203140fb82590c92173c3478c16827f19bc2de803904c649da02dc28f003a000436f83a307220e6429c86db0a8e016c2f8813f24223a5438386130c162144269829d06d6171c13b83f70c8611440008ce1198e34ac0d18d268c870e642a084c516ed0fde0008bfd17f2304c60781a3850e19ac1318ada827f17c484d405b8dbe432c00e805b0346184c36d854107220e8c36f8001027e190c1cc82950a8e13e41a387070d221dbc1fb836b06e21b12321c00107460e4413b85470a8213e460980d90c86112c57f476f8ede19643288b5e8edf2d543298bd88d8b10b436282870f911b164888b2f20ce2c92348c6c516922d0a321c00119aa098c6b341a380b633946a585e90002332c36f83a307221b6c603802b009e04fc69f85bf04c6427c3ae871d042a031c140912d1a8504fe2e386430c82121413a405b8a82151c63e90d7027d007602d801d1a9e112c60f413f8dba17bc35c405b80b6137c09f8cfd0b6e487209fc78d1ac6016c09f8d810bda137c36e8b9e827f1934108801d1a9e0e8c1cc8295027d016e3c68d63003a353c0d1880b0d22) (ReplayFast.packedGroup 6 0x11a42338597097a012479340739bc200bc77e803720621ed2038c303091a397201ac0311e22178401a40519bc200dc0188f11005e3bf4016903108d2119c7938597097a1b4479180490cde0022026c0311e2200bc77e831f1bc1012637682d6806f1f74392802f1dfa378401680311e2245ac2468f1f1cba1bbc18f8f06806337840188ee1005e3bf401b8eef0092111c78380711dae17343084049806e3bbc0188ee1009a012476b85cd046e48bc3fa8f1e809b00c477080930eda0d0c3b3903100623b8401b8eef005e3bf40a182371d4213a47918769191e38f201bc0311dc200bc77e802d009a00dc3b683430f55013601784511df900de0188ee1005e3bf40168037009a1e9201bc0371e0e014490a8eba80a300dc78380311dc200bc77e802d24220c2c72e403780623b840178efd005a00dc3d7804d8e5a1eaa01bc0311dc243d4183875905021f1c0248ed7217a421401b80092362320a01bc04f005e3bf401681e50b7a356420a80370e4a1eaa01bc5731d76079c0178efd07fe32dc20880371d420134020871500f202f42028e5c809b12bc08184e680930124018c02f1dfa378422880731d4200bc77e861304663b5c2e28de1046a3bbc0f4804d1e0e01440188e3d00fe1c9482f807c80ff00bc77e802d091a060403f407d805e3bf430982331dae17146f0804d1e0e01440188e3d005a1984062800904b212148a78c971e3e0a2c72e404d805e3bf43098de1005a08d477782331dae02b4392903120be10cc33080c500fa12f40048259009a3c8a056c02f1dfa3784016848d091d01ce0178efd0c26378401682351dde08cc76b818901da1d8c1a180ff1cba1cec22387ac809b4454793402f9bc200bc0268f1100e63b5c0a18eef239a1b547914073809a3c440398f0723fa0122039c04d1e22112c0288101005601c477080ad1d76060c03987250e46417c85091710bc63c7c08b80b31cb9045e14891b10cc20022056c0711dc200bc0268f1120f23bbc05691cd1e450406017804d1e2203ae021919a815b170c015881d05a61fca049c0711dad01fe75d86f91cb9013601791cd0da23c8a024c0711dc100d68888ee0805f00d476b802f1cba01247888ea11bc200a402680931e0e11547708de11e220c0c03f85f71e3d024e6f080491e223a8401480351dae32ac049800880ff17840278045050e1fec28085b51c7a00242448273015901360248f111d4200a401a8ed7009a002403f8f0701271f8407a920f1c7901fe01783eb1cb9013601a8cab1dad00d60178e5d00923c44750803500fe002402687dd20be48e43e18e3d04b200fc24480ac809b37840388ee11e22024c783844d00a20134516866d1c7a3c7c04080fb0f19024e03883eb1dc101fe6f080711dc23c4401a866f0cc2417c3ee804d07d63c1a026c44d053900be02680091bc20124788802f1dae3a8401a86610ec60d0c22a848c809b00bc76b80711dc201247888ea1006a01341448f1f0bf20a042dd85d1227638f4075807b2472098418a876308ce0d0c212800d0456412c6f082430c660cac75d404d9bc2012c0778093001244ec71e804d145a01fc336844d001a3c7c8c68f06812719bc3308263056901fe2dd80eb00f6013413083150cde119c87e8008805f3a842ec807f005e46b471e407f9bc201247888ea103161b1477080ef20c2444478387e109020022024cea10092397403f8f071bc200a407791fd1dc201c476b804520b6486403384bd1d7605dc080830b0c663bbc39282370e8645fc16d407f8092397475085931c7a00bc0498ee10166418403f8ed68167024c77085931c7a01ec07585cb08ce1204004872b0e661ce43f387630cb63c7c3fa823303ea3b5a049c5931c7a17ac0388ed719564184004846704ca10ba024cea10126017c0308ebb1bc23b840388ed7005204040bb8049001a486425e81f11dde08dc89a82db0bda0b3478f81170e8a031a049cea11972024c76b82cf1dc202cc11b8de11dde07c601481950b2638f407a8673042902ce0498ed7008a32e41678ee120b63c1c02e91dd04b202cc78f8593106238f40048de101ea3062059c5ed2269024e75080711dc2164c9088e3d1e0e01fe13080351bc203d4028872f046a3bbc0ca809280e337840388f1103e23bf4015807f1e0e02cc247407183e23bf42e2804f00fe3c1c2f08453027e01c43fd80090502324478f41f1809e01fc78381f11e221f3c063913d1e3e1bbc72e47cf80561d9c82f92390cc238f489d80088e774844783448fa4223972059c2850e761984004807101663c42038c04f0bc2114c247871d00e102ce03f80b31e0d1cee3b1834308a212320f8c07f1e0e484472e85931bc238f407e802b04c207c410ac7e51e3d07c62f291c1085d01fe03f844b1bc101fe6f0807f0bd6017401581f11c7a00c407a85010b7e3294140800923623c7a0f8c02b00fe164c77e85c503e21c8c3ae879d091a427c3e78e5d04b2119c64b41f18bd6017438e80c7042a42c478f407f80ba3c442dd81f11bc200c403f41f19e2211346f0407f9c7a16ec2f5805d196e378401580710e3a07c42478e5d050203ec04080dd00be3aec39d807f00e501c601585bb0e461d743ed8071213e0abc3044ca5861242cc9174c9781f602ba3bec3670d791bfe17891e6866300b4228877c85cf0044006816c8593)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x316e1ee875f24b20ddc1f94c538b3a40b261ac5fb20b9308687e91cd0ded140e2ab85028f43444495082410f4208e23b9c2410ee608e2077c0ef1cad304e1dc85830fe2322c0e1815f1a1a13140f24bf99cb603bc6ef4037975200dc13b418d83f641920b7c16f1b5a06346e942578b32095a5b3c54916cd2f9e0d6905897a735b413c4bd1a072439427f4b99816e02ec472474387b60ee48708a710e8640a45818d2d07ed1d0e1ed824b045a438400c8742972f09ec2e9827496cf151c85a83a696b330fc0594b4b8a3227923d4c7a91f75224e2b3889284fb10842ea827c8fb702242a7469f8d3e1f6a590c4b109f2019c8874ac78be213fa54cc6af13490a9615289b494ef14645044a558a4214644f945038a4227ea08bc503022d292e7e88fee945b148452a49418aae27b248dd21904f110460aa8583082243da038c24b00e124661ef884786ea0c1c778482f8202135a416c82d105e1114610482f9e02114c6eb482d9de63bd42268dd4905706b468348278086066a411c3c91fdd20762eb823c9033188c3f9c08908c90c1e3f983068fd730fc2324307860e1faa3fdc2b1054a29123f9c30706b60d5c48c47eb923e0d645b347e7985209d23f0c651178d0c3e1e587cb061e1f4a3efc53523c9071e1f181c68fbb13c4186854e86170c2c63f47db883648ca3ebd1110dde40da3e7c01f0972211a14dc36f03f20a6a3e3c7d30f323fba362c1590d891f0e291851912811ee61638c328f6b11942d585a30d751ebe1ca8c8b09891eb62c183e31faa070c0af80d68f5705647cc47a58c0e1272362c14f00451afe0318022894f1abc86e880885ff0eec3ad41d790da1afc39681d50e06286c362824b0e5a075438183bb03ae49045dd82fe83af075c39681d50e061b14596824b20f60d9417fd0af094d075e43686bd11a6465c0eb802c85f30be47d682fe8f1b07e47fb82790dda30a23b6c5ed052d1d4e4a78651128519f633e810d08151d3e31d863701651d2e32a8bc683ab21b40ea86be8e8b1abc5c441d583aa1cb41dc86c51776260a3a1d02903d91b1643686c514391cee3578ba28df329dc1578ac68d7f1be450e467f8d5e2a62199c3330cfe1afa396c86d0e5a279a397c5610b1610ca395c7891ab911b6207846c8c870b2459946338d5e2e620eaca1f11a60754319864310d90756319872b10da075439747399f8e353450546dd8dba41c2397c3af1416260c2bc835b0b42401487889d68e5b0ac450e472b8c6626c4152886c87ff0ffc3eb471387fe1c4a38ac6af173918ce469863313cd1be6157899a8c672874436863312d207240708a0a8c6718cc50e886d03560f743bb8fe900be0abc4cd83b90df2092c83d881f003a0e9a37cc86d0d8b0aa44d846958ca215e422c8bc7080a1ee41be8bd28cb7060c75e46438556266a319c633143513a62748d028c67148c469434f869e2f9a312c3db190d18465a5822700ca4662304cfc718b5179e1f18add0386052c06b45e38af61954060874f20f917862b7845920fa030432c8b208bbb19648e445d98cd647222e2c651239116f67e785b48b770f4c060874a8b6b1e543fe83ed0daa2fe22d8c2c106c22f422d0c3af1d023ef46c245978e063e2a29cc5d508410d7e1af8d348a07187c81945018d8e1b9a274c71b1022124a257cc530f0a12ba273c0cf0196008a0b0c0cf02c10ffe1ff88270a2620b2257c80f0d05051e18b81468803158c381858e87ff20bc20083ff1055100640c9259104620ac1e88400874b15841d2448f8afe443a246c1010046107426a44898d3a3ffa234cc35101910ce00e854e885f10ec21e8599001a109220ac42518f9104694384fa80ff0c1435e807e8803409c3dd840088070f5440044018af210042018651092d1016328880087ff15f42008403104a194452543eb839203821f4c35b073f0ebc41e43438b063e2219bc337017602dc530433796b202e45224217862e085a0e3c0d7038d0c7e01e8022862b0f7c10c829518260e6c1a38bd086170c2c7ba84471f090c2e229844d1edd0c1e1a88353069a246a16dcee31dce111477242d78ac61bda169c05d0886179c88f8432859f12048b042c98aae3de440442b587be0d94925429d87960ebc2ab83ed0d9e1b545cb91d28517054c92a81990196033c08042878cb2420213fc1911bfd09c61c9900c84671384782422b9a9a19448ae4215937a232c08a89f284270a1402a82128417168464a41fd8b420b220fac5a10df107062d081c083e3168434a41e98b421faa0f3c5a11a4507962d087528147168405141898b4210120c0c5a10c8504fe2d090088263168413f40d78b42035a08bc5a10261040e2d085dc820316842d840ff8b4214e2076c5a10a0502f62d083e8816716841cf40238b42008a056c2710415016602c912681270cdc25d4045808a1bfa03fc6b1005901f6357802c80f31ab40164073972e1baa038c3e3186501460fe8886809b010426c403189ba1892017c5690ded00b60188f11005e3bf401684531bc100de01e90d2806b4444120402d80623c4401686d71ddd00b60268f07006a00bc77e80311e2201e4004802d027e3b5a016c04d1e0e00d40178efd00623c442dc80511bc201cc7918037206218243ef83430b2e12f401682f124ae01c203cc0731e4600c4788802f1dfa378401680372062) (ReplayFast.packedGroup 6 0x24c46b446d8ab2116423640938092024c47f862f125a194446f83d7204e1e9640887ef0f4a19c2489c913197624ca489c2a7054623fa485c65311df116447748f183f20dac7e1853124fa473a2b9c57308b230ea16cc2d90576096a477c0c11001079608581e49097231c35988d28f731af43dc802c905b1ab448147c58d5a244a3dcc6ad11a51e062af84d68d2b03b413c43318aa2233a180c57d07921abc1a8845d236602d44078815052e1e143cc82111a2e0c62172c7c5087503fe56791b280fb23ac3298d3a8093235403e804911ae0b6c38180fe85b71c0c3c04049809234ac46b4283855a0ac44254093855a2302024c8d700fa01240494249805a1b1c3658f0e846713ec27f84b7204a34a2112c3c10dee34f46ae422385ca3572048c3c10c76172437b40498092088c2c583c10ac61b6c3318249044a17c42f7802d03461ad483085d31f720e6c1d08cc70d86133418080910ca608cc153892e8493181c78686530cd624341158910844b0f0430588510c760b5a024c4a509320f0412586b50ac61b6c14185a30092184c2f985ed0be242a414b829501a20e5c124816b02ce15fc3e74049850608941e0824b0d6a0124465882d0bee1ee2024cc770782092c35a86db200e09d4024869506623fdc0fd85f7025623bc183837509820b6c49b48ef84161a2468d4283844a0f0412586b50db60a0c313863b0c6e0124005860b0cba1a54198827511961ee607d8297222220b234ac61506f30dec6918378866307e485483750c290a0e11283c10496158c36d86f7200e09dc428809d18ee0a0c6ae87691a46417447888ef06a22b8a141c5d703f21a9c0a284650b164242112c3c104961ad424c87b90b32089430985f30bda22ac2f890a9052e1b0c0b5824981f6092c1e0900704ea3fdc3768237060e09247768ee30662374a112c7b90b32126412583c10ac61a543768c7d09b2134c25a87c512160a0c13a80ed01f60894035820b02d5242e125821d1216243e139823c921709d47fb8a468f8b1b7c05747b98782158c3dc86f710a2158c3dc86958ac61a523dcc6ed15ca1d3a34ac24b078234f437b90071aba03ec23e8375060e3ba43378ee68d13092c1ef87b88127024c07fc6630c0a3c82049c07d094a158c12583c120661a2424c85630126092c65e83c109761b6c2c7853d0afe03fc92b8d2302d61af475e802d09ca252428d893881ff092c65e83c109761f0426a884707be082c61980fb22461f12049c24b197a0f04819863709761b6c3a780ff1232024a2d0c90115fd0c4e2288f72844724a4153890e815f17dc8888296812324344858bbd122501f646a88cd0446235c46c807d0c8e02bc3158090815f23041da84730ffa3f1c05788c30926233a057c3db093222f41898c4a812302bc71c88450122230203ec8cd11ae168403e88c305522112302c65316b101f646c807d117a1ddc05a8695119d01f603e88d88b43233446b88d90b42181446188bd07aa194c3bb8923919e02d42a8492191ca250c7f481651992248a403c8dd0eee244405a85790fc1181646c85a11186178c46745a1893222f403ec24b07b618ac00583b918c6423c3fe9077118a0d7c60688c719c601f2201c459080510d65e9839b19290fb630286070869088e2d088d711b2248446488cd075e0f2c45482ad0ffa201c1538fc70f3235341f68347044622f469588c3215a22fa111c9110932034c11189048b43168446b892191920ac442245a191ae168446a88c909320a9c46145a18b4222f446388d911ae23242ae83af187a3352471d23d12a5168649f892b1242238c2be85a09a773f2440987008b5b46fc2d64d37854e267a0f7c27703de1bda08ac9c5022a284a3cbc2311f81177e06983dd0772092c83d90e114e21e5c8148b030bbe08c4443479781a6349454045018d7a01e214ec3af07960a742da87971f8e1ffc28091d29a6719446224c1b98363612698d04101da0f048148834977311641e88404972f18bc5dc461da0f60ee41258c83172e2ea45e983770c8208c430e8cec9a57230415688c89897231c7f988be97ef3f1c7e78d4117ee04cc6254d2387be42ea68dc0cd01a2008a688c2ad131d341e3b0823c91db0dec4768ef094c719545314d03816a31c267ec62f1b8133d633187051e4133c629188ce91c3148429188e099d3477c07e49098c5618bc4844a3d8c5618bc51e4af38c5618bc5794ce58b0a128a2b6c56d0e7929063288a409843148c87545d380863082253c3d51015064e1e884a6815b174c056416f832605ba670c3bd21f501fe26f807e8a8f092c23e40958a8e0252641d07b04960f6c0f583b919052b461e48ad095d731b457541e7877a079a66ec3bf01fe12ea66ac62b2239333e1d59004999715544b14cc7849a093c232404d814209e4830804c99770a7c4834cb99a9a26d22eec5550bb932de3138670996b03b47fb48b781da09ea44cc8b70ca62262231c65317610956231825498b742e462d4c8b8016322c0f54cb18be213e2655c12b1d4532a62aa8cf498270f7460946b5a0c21a2413b42178bd2085a192c6b50d6e0c92652c56d178d325e2628274992b173c18046dd87b21b72648c371048100de12583b9006d323e02f90489917189c6bf40bb817628ba643c1010341320e16f827496b319444884325864a2d6263fc5c71b75)) (q (ReplayFast.packedGroup 6 0x426458c8583038604cc35787f6900723541518525168d1f161a587c48fdb1edc3f647bb8f761fb64b583d71fb62764889880e8f7719446138a5e8c6b0b7437e446f8776422453c43bf878a11bc1df83dd1f862612237c3bf0c6a11bc3af83bb0eb6200a237c3bf0c6a05cc0e2846f0f27034c540815102961db605180fc8c6b0efc1e283bb0c6a33ec40186fba112261231ac8d5077e0f141ee863513b2200c3db86af07a2160c37d81c3101e04cc3c28b43138d18d646a83c5138e198c1ac87b71dd60d944c2446f88de2cfc3868c56877f26741df87ed0f7611bc52892410546290a1dfc7ed0f7611bc3a9924115460dbc0b99241038a15a4237870d0f2616c431a8b8b19ba1abc10e845d048202d43b642fb877e0bec12182390d36472a401c6bd193200b23f6c7bb08de1fb452883bb0546290c5dd8a308fdb1eec3a983c507760f6c5dd875b138e0ec48158a9a8f7726744b587bb11aa1f8627589d88f8b0d645b447bb878a1eec7f989848f770f141dd90890e011ede3299068878b11bc4f4434f878a072c1a747a584a622ba3c9c3bf19ad1d563b0920b09151d4e15189b28e030a8c54445738e021eec2b9474d8822494a0f7c77f0e2209140f7474b972a144c5d047418cb2296230dc0cb08d30cc40cc430186d20a2a0e2ca0313d20714024861b0e820c045f28a670aba167c68783ff17c62e9458e84690b210c063a583ff14d2157466a83010ff91d2e3a5855d19aa1ff47e38d4d055a2c3a3a5c2ad163d1d0651081c50e82157466a87fd1f8e35341538b568e830a9c5b1461b838a186c510429b86de0a6a30dca230aba18ac1d78b850ca2283214dc29b02323382304c09d0d8a067a0e2c9e9038a2612256c4ad0e821c021f6c20b016a12ac50641c58092071423783ed1441154615d834922510fb630483ed12d60e141e58c3113b21abc341880f0f0a2834328855103660c743df8211112e271a304ca210c12186a30ec0b50955186e1e5870d054e290c3318b570ca2154405a925524a62cd435e8f4c8c130f2c4d9890b14190716024860908de07141f6896a86033f1c6a68a5e838b15f40d88385038a27641a883010a52193466789c688df11bc51046098e1a18245b086630b522f6a304c2a70cc632bc5ab45cf8c122fda294d18f053511be156899c87ff2a04069814b02a203b407e438584321dec2a3836907090fb654083e301a6052c0a88d30870b034406688b1004507be1e081ee8537092c14d437d81821d2a198c119023e008a14dc29b19690c861b48ff0857b0a9c54441c592d6286c4ec857706a20504358874d06fe2b42024c0490949024e5cc891101722372039c68d076601ca024c8d7038a024c46a8049119a12643028777016a2ba40d884df07fe0e141988579115224443fe8fc71241012646688d5038a024c024835f057a0ee423783db1f1641ec125858d003a1ad419084b109a613541798be70f12049c01d90068643127423783b907da0074237824b07b60ee400583a7064219341be88bc864341ec67690e1064203ec30e43ed8c4e18ac803894711d2253404788250f2611b21bec7a51fb50d7e2bf8400857b0df4484849d07da0d7c45488030fde233c32882bc87db238c4a388e9104a0ed63f682bc86fb0b6c3b287030c0a198c3cd9103093a181c7cf435f876a23020e2c09311aa07141af81b10eee126457480b511ae0df446683858c0a0ffc198838486fb15d42bc894286630df4198438591522f7c3fe87b7100d0d7e46b83850a5241ec1a388cd117a234c46c83ed06fe0784894835f118d0fb6315855d11522e143fe86511f8e0fb2294c8cd08df22f430283d711de230a1c2c2db0e062de433183d9070a253c4738945122a2d4449343858d7a18144258fb283c30ecc46241c581ca024c1f388d500920e140d887771fd2126457481e1016a191c3aa90a1119a198c237894f120e254c48a83d5038911be48488d30c0a15d435685290012204487184410e361fbc7a58f870fc20af484243ff8c0a251c2018916870b024c46a88cd07fe11bc4a788e7070a254a237c8bd121211bc48189510ea60ed42dcc55d170911be1c288d887ff0b6c3b280050e061e6c2e786450b561ae433188d70c0a3ecc41682a30f890fb647286eb12850e161eb88c1038b32fc80a41a7861612720b1c6af124902fe0d2923e8127233446a804901260e1405f884f1266069c49684e90ca215e44868add016a15445e383d10e36247c40892590a521cb205fc38511aa012404981a7036203940f087552142126448689330ca60f544968459092615442bc8811016a02fc38d87ef092e071426f816307da32da0e2c92f0ae624a20b1d0ab038a460c1ca816302be22da1c2c04911aa024c46b81a7054e0e141f188c2870b0f2c1c283c78ca2233a1c2c9232155069e2ca88d71192069c46683af11521ff47e38d4d119d069e0d388c8857b181c33841a791b223341e381a7118508ae3428880834f092c45e8817119e0f242bd84591a9a1944400880d101e204405a81b30f1e1e1438d820b092e231c1a886af06360c743df8385057a08442f588c50526069c45f876703f23fdc298808f0c4e11bc115861b0b720ffa1e3c3c70ca622f4477c8ef119d024e46a809311ae23f447fc283119123f647e84991226243247ec499055a244c47e4093919a) (ReplayFast.packedGroup 6 0x46e422d87ed0922074c4b682a70923161415c87e10bb60dbc8be81f9048612448e547ed8fda28748dc87ed054e279a3f6d1b910061fb440b82a70bf317e45124817a37227b42dd89e28fdb1fb440388158a46146446b8893142d201e15391b88fdb148c28c87ed1191200e22d91b91006257a2b7c56f1165200e153896c861f0c3c2c448018b0a48923a0c98b055a26d222dc45b0e82268c4d383dd1f8625ca3fbd21918511a062d28d7488b7116c34088010ebe1fda400cce507aa1a0422d921b1006414c0d58585014a270432c87050db603f405a88010fb2308422b85831a31200e4c682a313911fde28789c48d03116c3a089ba83db1a040f6445b8e82116c90d8cdf0b0a1c3430d8663077e1af43f8c7451f66118e32c84628e8b1ab43a247bb89261eea3f6c89313c9116e3a0921b19ca1fb41ee85850fe2116c1ee8fc312e20a8c4c347f1876e161461b47ed8a4623223f0c9eb054626423e2ce8113a51eee41c8a0e88b73ffc31f845b24611d063a089a30e820a9c4e44741a3721d0490d4787854e261a3a0c3e70b0a1c343a0861b077e1d5635e86630eaa1dfe33186bd232e1dbc7d947558d5a3ecc32c8653141d1d4e28785191425186e92a836302a6058430d474b8d5a1cea3a0c5230e030a9c46b46fb854e0a7c4cf43bf877e047c354c15503351846287872c8bf3155c14e4591807603f2285c2bb079a445c8de43d387a63f5a246c565091907c60f8825b014512be354875486970e2c8ce426d802200340b842219bb6062c74d41c59d16060c6d64199808610920c6c00f17e105760ae83c1031a18fc7ff819924622dec1ca81c505e20fca0e2c15d031a06645bd824d049e0e541e080a50c7e401c2b4866324623ffc0e281730442471c07e80cf04da252c05e834b1aca310c26a434b86ca41d411b8231030210f4809426d8256010426881891e1614fc0e1422182ba06345bd824d0c7e0f04052900718ca198c0e2817301fa038c00d8019001a049c5c98e9d02f23ae20e3cb7b072a0f041f9419982ba47ec0c6c15d07821b6c0c68199035608841258d0101a60f8c0388c0d106a0a4c61280a101da17e410d80650e9e071c111853323ad08860cc818d038a05cc0ae859120a60884596826d0c22319433184af1d4e061c76e426d82ba0f042c8819907ba0fcc0c681c502e6414c11081ab0db60b841a58d3d023a049413683ed89ce03f21a5cac11596142c1f6834a895f2a24142834b15950fb605a87f115890be60c58dd0858702845864199831a06641618c2d13090b0e0cc818d02ba07140b9898504430f040fc836b0f1a0be405082c505860882162c36b18aa0e547e14221844204a20ccc96b038a06640b9928b0fc1088669e869d0f1a20cc07682c50e9e08848be4199831a05741d88b2d03310ec636d820b1fda03440fe42bd95460af45654199838a05cc94583b112d506360ae86fb031a092c0d58d0101a601c45409029041635ba0c6c9c707da063437d815d038a1f144ec8a0305760f443578199095e297c81384ab101e02d43c2915114e10fb637d8a0302ba28844b583d707d91bee4e386fb031a07143a087010fe202d44ec8a03144226cc50683cd09551d060e286fb13b2322450d471185ce1a92380c7ed14411bee0ae818d07821bea344c00d024d06362c881c502e624740c683750e1a2764344928b108d1a260ae824b1a0240a48128cc4831b05740e281730782082c06980cd01a21c3494581fd11da1a24076818d00451bfe0c88db88b2316444f44623998e153a2c8ca21054e26ca237c19f05e6066a0a6c157029a03b20e2c1c5094611bc46a445b85e2116a237c15d16f609341ca863f014a09e47ff85d70782401c3ad91c720361bfc022826901fa0034621861301c6105c3af8c990d7a1b7c81f8e2112022efa201c599160630421fbc3d712150f1611c91cb048508962b38224838b05748fd81c4877f494c8c784e6876326cc6898a0c867719642b942fb8c460fda123c3b1048e1d02163d1df058d0b660579056858f02c40808c50851f0e2c19d425b858e046c86f424587621dfc12d871082bb0574510419999122f8c67d84af14cd05764ce83c503320eec863834702ba1d6c5dd83db24822a4c54d828f07621abc1e883bf101a203c3bf8785063604cc5408a3105f606942be9129048a20fc16c8ac516ce1a1434781131582159c26b43bf8b221a0c562875f146106660cc840285f728c45498a9b034a15f45cf428f95260aec54d419982ba0f141dd83bf06e240641f9839307860a3c3a98ad91472194c2be8fdd1022204c3f78fc905f62c3c060890b03762c24099819905ee12740178607196d0a3e1e283bb02ba0dc480c90890f6e44c44ce82a31656290c59a828f076215f47ed880d0efe068408982d8851f2cac1a68b3482bb0f140ae828f07ba3f0c2378cfb11f2145c562446f878a057414783dd1f86100e3808a7886971edc5448ab708062aea147c15d078a0a3c8ed8984851f0efc3a9828e82fb0d2c0c7817d1b910d2e6ff817b1d85057623783c506960eec863834711b633ec540856b0266057464c874b07a21bf440a878706360aec5c0851316e505761a58a8101a6128c0b0815d0ed911be1df83c50776271c4c290890f7623521a5c3c5077e200c4828ae115b20a3c1ee87b707aa11bc57782bb0696))) (q (q (ReplayFast.packedGroup 6 0x2e720b0c1d900fa054c08b879308b605842808c6e82c314344d441538aca28fc92a816102a60c0429f80cb03e2096c257802302023d7208bc1d9022e091c2de8a1e848f1e4c08b89b708b6137c35e861113da28444d089dd0d5a0d34123898906e2345208bc65903b21e4c2c286630d821bd408b875f077640644c141178e1a045c37846f58d821e4c331845b0b0a137c35e86f1077640644bb89870d66194c6bc8c6112e11bc635e870d0fe11b060ec87930b0a0f9c38686c10efe045e36d85650356045a360c58507ce1c3426f87548cb307643c985850e821964360875f0776406454346c18db615940d58b3d0e1a045a32cc7930e82161432c83bb203225ca32cc4df0d7a198c3868b3b16821ab492641178b0649440aa84b109f643dc68c83890bf6045a308c29f134116f6258874c8927124c280cbf51019129e44c86590ca2226a1e1c50110d9076628c81d9133221ac3a9875f055627920ecc51903b226bc4cc829f078627920ecc51903b2167c68789d500fe284a0ecc51903b227fc2de92530b3e02d44d784a714110bb692a9259016a2eac59e84a7175d076e253829f13c1076617681d910d6076c3af85bd8a1e284a0ecc3c305da1414396859f03b10bb617683c38ebe1d4a176c79303b307444c889eb0546269a0e8c6fb0e8107363dd8cb9135904b63c3874080fb073409681d10dea01f2096c2cd03a204b403e8585039a4a2c67d81d90a46143c49741d983b2230415688d683a30f0c0e882cd08b62a040a5815101a61db40e882cd0786116c46d85410a6614f406983e324a206ac3a98123149a135c17182ed074e094416380fc88d309b48ef90450161076e0ed89e483a3073403e82cd03a2116c1f192510c21073623487d9059a11a409685bd0f5a073467245bd859a11a4096807d23b647d22dac7051be111a666f807d059a49040e3850d09390f0e1e1807d859a01f41a9c50f038d067626f8752813f0504431407d833a11a404f835312ae0eb403e87ed053a25ba03ec07d0d82306c4ae4353833a01f404f924112bd06761a9819d0a050d4e1a9807d248246221a9c19d06a6140e4b882ad130d130e29089f886a701f42349241112625042588123132227b41a988050f6601f4920870086a747a423984c30d0a45645d6419d80fa11a490d9241024616141b783530b6a1c2428183c922be1dec3e8819d026616f437847d1855a28923bdc3c90fa21bc4099819c8e130dbc16082190ef6334c8a08023019a222a281c9410ae21c242c487cb0f9a140c7e787ff0fc2130c5c688eb17651f865da8141171d1c262878af88b6b490466c435380fa0dbc234812311260d4c0ce81330e120f248af86f11f9e1f4415685b514491f467e7915f0b6a2682384c07d248211a444985030e0315c44a085888a0715c43e58fcf0de206dc1e789cc88d320542348519055a285a248c5af13c511a603e924116950d4e1ef8352882716bc50843538432210204fc07d013e2a040a8814b0b0a0ae606980fd0146128a04fc07d013e0b040a9836319a6495406a8468813f027c1f1807d24a207fe280872c836b0ab4441409f87c6405c03ecce524360d4c61087c10a060ae447082cd00fa20dc25e809f082602d406881b503fe04cc8ca44139bc603942338e5f01fa012c2418eff08a222221a9c5850e123084166807d0b0a0d4c209409f84a20334230809f0119104e380849086a70b3403e85850826308490d82b909221c141ed8d351a7a189c00587e1232a1f4409282e104a20d4c01147e19a7a1f44823835381a20d4a3e8c69d096245620ffc0a30046107409281fe8e132cb438647018d7a476c288c02d0a2219fa2d3c51103a911c631584708437086c03545a18b4224042d389808b7741548b64553855629ea288c4df0a01124666c8708819345ec064829686a7121407e42e98cfe00b215cd21b05721f62064c29320522c0c2fb80c885730b3467d807c850f092c1de883a839b308409cc4b11a7104b60e391b908b601f409682b902722cb44638b51119d04e645e812d85722cb415c81cd09be05ac35e895d0d5a04e41a98ec506d647d203ec287165a01f2049c093025901f617481c72372116c03e88bc85d314440e34287838e46e422d82870a221c0446f89350b7624b203ec8d700fa231a143c1c709be16143868286838f071c24891b908b625a42a981cd05d2234c50e8839101a1ffc3e887e1143e23c44c147d1a02e0e4c1b683fb058a260a3d4c2a31439154e8dc845b0922071c2c287d10aa60db41fd87052436405c1ca83b70eb62dec35e802d0e7632a431945538aa625a43f087a88aa725a42a98ce48fa346e40e382e9943a0a8c4cd42878f820ba20e3c1c708ce33920e3c49123720a1c1b68585038e49143e1c8930f85071e400921b06da224c3e881c7102b14644cc47d1854620523e1c51913fd161e6898a0e850f0a1c24891b908b61f0c67281cd0a3223443e88fdd101a1ffc1518d1f0b0e122446c88f123e91f0e14391b91a2633c22a9c4891a261f0a143c4912372116c41682870787148424e42878b0a0a1c370881719e90a1e2c2828714d6298c67a42879126154c1b683b707e60f0c1438a2c83eb07d40cf482d88b6238240bc6590ca629823d4c7a91415200e29089de8fdb155c4b745538aa6259a3f0c557143d176e68989e28923) (ReplayFast.packedGroup 6 0x19346528a0e82270a7403e8003050e045c90f804502260fdc4e9897f02a60dc47d3411387ae269408981d2808b01f4001804523750a7614391b900fa000c0228117243e0a741fb835313810a768dc89bf13fa27445a881c6808b02947ff863f2462011417891c6850f000c08b81d900fa092c5bd83b91776487c14e828712f90a7612583db07722eec7c59241243e159c11286270dda002c6198743021e0a2e06680d1105d0a1e143851913a90a1e1eb8153036612ac53b41d9a482124a08bc07d0006045c0ce807d00060b3467280458db602947ff85690c7e48c45bd81eb238e09341b891e7008a03f4008800d1886122c071853f0ebe02f43a9419da43e0ee42ef829e822f045c4ad901707260a1c4aa4003833a07644af89eb00060a2c261807d04962dec20889e08517250424841d9833a01f41ff89a713d6000c654883913c2204c0ec87b313c625047dd419d833a0a7415c896d06020a7415c896d033a000c03e83c10516155450280a50c7e401c4da83c9141e292c83e42b985720a7403e83ff136a000c2c2870b141e198c2d442b9853a000c0ec8a0500fa0ffc4da85dd141d0a760ce8003053a0a2c2ab830f05720a9c4db42b980fa000c0ce829d05160c3c15c85570ae20eac328900507fa0d2485689dc861f000c0ce829d051601f418785550b0a47ec22d430f80fa092c5bd85550ae227f41258b7b07563f3432880b5200a082c1a489d085730c3c508429d80060a74190855705720c842aa81d90aca258a190c003053a171415389ac853b01f412583ff053a332c5bd87ec853b01f41ff8324833b067400183330bf206e64e4807d0372281414e91b90bc2283a14ec07d0762276c6398a1d0a52276c6398a1d0b9e1f2c19041b9877a029431f90070a1e071a0cec003066606740dc85710e7a1f343ff8c590aaa104a0dcc19d00060ccc03e829d1396201c2b883c90aae1c7c0dc80b5049627047dd87d30f3225d41cf847d06a226e2187c3af0aae15c42ec8cea853b06740018333100e000c03e824b077a0a740528ff703d609d40008d23188e15c42e28a1113a60ebc187419d80060ccc1ae819d195246e20cec003066615c41ae873d0f963f1c2aa8c5d016a01f4105819d101226e20cec0030b0a1c343e0819d0ae21cf43e58fc70aaa01f417685290b5e25fa1aec07d06ba26fc403807d0762274463987c314010d761e080a50c7e401c403433380fa045c4b6895b100e01f4199896f075e0d742b7896286bb092c0528ff712a90cce03e824b16f6332c192c5c512c9000e0018ce4858b027412581dd0d8a456c7df41d3895626b20a0c3830919000e401846706ba000c0e9896d12ca0f2c813880d0ffe0504153895882830ebc2ab86e90c4e01f405291e3113e0502001c467000507165c981c4850f0b1461642238736088a04dc5b70135086e068821a83db308449d41dd81420a1a038c1ab00e1071e16681c6821f043c0f641cd86520c9204dc39b066502660d687ce800701f41ff81b1014a0d7437080e504b205cc2c2870b0cc607344f581dd13c6269c3ab86550e6a394404d8003013107361ae807d022e0ffc1d985570d1a1b9c3fe8fc703990d762c2835d1a5e2784502856580fa0ffc22dc2a713550d7603e81d913da074c4b783ff057326dc51282a713d907668ff807c8283076408bc3ff08b5044e0d9815280fb01f4290899280fb486c0898585236a16d48da811306e2045c52a807d0776159c84490c705721d842b2835d1392276c50e81411369159625881a11ad2134a1aec2a32371045e08b852112c10c5644880088573090c11c85f32096018407e860b0c72477a14fcbbb12a9096e8108838848f205c52041f583ea0682122cfcf18e107c64bb8bbb134906ee3188b968327056c5d3414b86ba067a089c24703e2045c4af811313d602d47e689e2828306940a0814a8227091c08b8113101a064a089c247022e257c1eb8247132207c403e89bb016a045c8ba895f0ae206940c988131f9206ec0998ba7033e066c4e6834702260aec122424783e20ae4123825b053e262c6898996853f0a7c8dc425b8ae202d41e481b91f9e1e5403e825b1fde263212dc571079206e47e7879500fa3fbc2b883c903723f3c3ca83ad1f92204c4ba825b1fb6193418a450d81c2278a280c0e1132d130e2ed89a6895f344c4f8429da2ee0a74503428b8ae20a2c2c444938a4226f20f8c1f1100510462aa8490870706bc05e43218ada283a180cc03144907c6261824705720ab403e898d0ae2265c1d58651188a07c480242ed904a282a123c117048e25b215cc1d3022e25b42c282ad15190a2e1e487c684b736144dc4247822e0ab44ab41f182660d240e88503064234444ed41d983b226ea0edc12f035a43ca0ecc1d312b5064e4f189eb104a257a0b0c481008d02f62b2854f08c21232017c4b10b06055427d910f0bf606ac36d8d1908be02f49198411070633cc1c4802e822f045c90d414b869a1ac42854117822e07642de858502c2143c0ed814b03e2064c17641f195da2ccc1518ba283b7045c0ec85bd0a1e05841f389d724aa343c05a899b1416076c4d8419386ce0a2a0b0c1d90b7a143c03e816113361ea44d8416199f62a044e2813302a70d3415d819282972a040a581510571045e0ec807d0f26116c0a981170b7a058432182c90926)) (q (ReplayFast.packedGroup 6 0x8c01f80148b6b16bc1b8861306ce06b40d7806109ba008c00a803f164d16be1ed838f07e516a606880fb002913ee0d685430a9206bc01186c500c613ea285c0ed004609e41678046861310ec8bd92a083ef112c01583090b861e9c36487250e46417c38e81f70eb2142c87a400380061eda15ec00305790576001815c8093000c02444178006105a2c4c00316d9161600188b88ae3000c453456f8006286a0efc00303bd15b6001896a8ad3000c43e456780062eda2b2c00311a9155e0018a888aab000c53c453f80062672297c00313ed14a60018a028a47000c50a4521800621ba28cc0031309143e0018aae8a0f000c5064505800622d21f5c00314d10ed662988aa80fb3fec4284037800627642bf8505139a00dc20089dc806f274c0018505139a276403e895d240e1ddc05a83dd035612c41da8863055e263c01b872f08ee11e45d48b9a806f000c28289cd13b201f44ae8777016a0ed443182af131e06ac37084b10afe157c8b282a9006e26921dac00313b2126425089a513a20f54255407d8006276403e84a113a6274431589cf104a19441da407d93a6218c28289cd07d6231c15482af00fa263a1f5c3eb10c5141628789dd0a0a231c25885190a0e257228cc003079627642bf81cb0ea20a9c3ca87fd134a0ab46828c5912ee0ac44c789b913a207e443183bd014a4192287c0030a0a231c25889d90afe0f2c1ad850712ba072c3a88795107a0ab468283a9131e26e434e848900fd141e00189d90562218c24c82a71349141600189d90562218c4e9857f0942274422c85bd12ba15ec1e482ad1a9a1944255898f102202d407e871b013a028424b86c508563e22261c8ad1045124e4f581cb12d9124632d8de2891b00b40d182151d223a5c74c84c105a63a4a243c9ed039625ba231c24b218a401a22dc3892389104e00189d88823000c51143ff800626ca1fec2ed079f000c4f44383857e10f41bed13303350d4e1fb899685db0bb405f82ad14390bb617680030a2627da176c2ed09320e0a176c0bf055a02fc4e4835704b225b45478509142e07444ed898706d2086493581a104720484924411793e6127424340bf817e045c1768353143e0d4c1be87390ff90df60018a1b20ee1284500435386ae0eac1e586ad202a203440787ff0e32144c4fd833b8d1a1b9433786d885db000c4e380bf022e27141e59015101a1ffc4e583af11520f3a08bc11703df000c510419d8006271a08bc9c9017e28743838bbd0a12285c2af851316f902fe19d81ef139206744e280031392057405f84a105da045c4e089bf137219442b989bc85db0f2c80a88110e3615d44d189c112b60df44df419d87fe0d4c28989bc817f2714001815d05da27242ba83cb07fa06744e089c312b602fc4df43fd80060f2c80a88110e3615d40ae89a31382256c1be83cf894226fa176c1c114b60ffc21e86bd05da2e0c1a9c2a716510bb633186ad05da0d4c3288f91085a0a9c59143538a262dba176cb7f0a0e2dd20f7c1ef0006057425083cb07560d5c1a98a1d12d215f41e782ed14162804407865109561e14802898303660e144eb91970f7d082e43c8794822f082c06881fd022d0f3e3b78fdb10221c6c50589b106fa28020f7c00307fe05742b18663038210f452d86bd07061dbc1e783fd082207bc8cb8d7888230a9c5aa41ef8c0e0d5c1e583ab204e203440887ef054e19c45998627057607ba1fec2a716890f3e35e873b178a0ec67c8844b1c590e0e1ae82a70a2626a21aec51313f10cee4c6833b000612840ae433b800605741ae849914b60e0c19d82a70a262b4a19dcb1116162c04578833b15b50e0e58d82a715ad0d764cd8353977a144c24e43499bbe3c3c4108ede86670ccc3ba8f570d9e3e82199c6850d8e1dd436a8f58864b120c91d432386462b0c3468a9086471a2c3478a9486433b2c73b81b31e190c3e2c085e686032c54316862b160d0bf60018c98859318b43158af4856f0adc82642b985760d3490b429f80c6019c8cc429d88c60a72001c0030a461484465429d9682194459d40038006486a143c2ab056228ea141c28310ae0aac48340c1818202dc434427186ee0fea12dc8690182217a04dc09b04e1091e2f9834083e31ab48cb41e785520abc53641bf887a0afc03181be83b310f40e3c06301f906e62978496833b029431f83c1200d054e40b82471489045e12583df041630cc06680d102020c8a089c61d24a501fe2b384d70ba6134a03ec3b903e101161b181e6800701f4001921f00fe276c0228a250b0a1c141fd82c906da272203fc07f008a01f4001921f0226045c4d289dd04b62f7208bc1130592011400185850e0a37c44c44113808a000c2c287051be20fec1b6897480ff161403e800307721894022c07d0006487c089804513b61abc03f83d1101200b450e880f10261d7c3c28fc912da2ffc0dc80b505760d3418c821114e226d488d8c2e808b044c03e8003243e054c08b80450aaa32a454c8bcc82a7044c03e8003243e092c83d83db033a07645bd83470ae20f5c8478c630f96084439e89d10d5e202415d8ece822701f4001921f022e044c4ed8287038e27240a981331f32261a0e3d01706da071c1c9850505fa285a143d21f13b62024408871b101e1e1435783cf049641ec9208b7b068e272450282bb02a60c640d9821119da) (q (ReplayFast.packedGroup 6 0x1c440b1864b0cc61a445b8815e82c73fa43bb80cf031e044c0b6810b07ba032c05f85810356157c00e81df18460ee425087ea8227126433181150c0e0f740128fc315d202fc0898b710c9604ac329815f842a3ac208ac3dd004a3f0c3bb80cb019e3fa408a875f02be0604089812b02c607ec285416383be02fa089c01d0225045605f8653031e00940ef83dd1f861ddc06580cf15d23fa40d583b919260fcc40f8c3f0e220b9c00e81bf0d7a1264331858102c640bc11b90790942012423285171846157c21181150dfe12320b1c6bd1e1a38747568f9d044e06140b1418f817e009484483b903bd009605f818f0ca600920c7c60712f5009624c8fe905aa00942c08a3f1306198c3098f0d1c3a030c0c78f55065e089a012c2d50932198c309877701963fa41ee80bf0d7a009417381e90ca60b741a68f0d1d5a38740c288f6869b181c55642dd8c261ab4113802d1c5a3acc303818511e5089e3568f9c804b0b543bb80cf0932089c1ee81bf0cc6032c05a8fe9017e0394098802509421af4309865307aa0b742558ab50a260b3216ec2dd1e9e3e447ce8e2d0bd6181c85342dd8d5a1c52138c7e304e10b5692c87770ebe128402480b50a4a0b365538a9717722aa2119c4f30f6a153a0efc2a3017906a68b0891a8227157c3bb80cb019e16040d59259096212842a78465061a16ac2d186bb0d8502fe05f80c3093214944d440c38942012205fc4a1017e12644d540bf94b612644d284990cc626b41e880bf022618743bb40bf88b215e432883d1017e15640b981b101ca35342558811016a1c6c929849700ae08cc25681a9195a077c39f80c2846712644d841138ca20f4424c823302262cf2119c573167102fe24c80bf04662d4c24c80bf0466296c59883d10a262d6c92984a1016a12ac5a742338382296c24c85bd087a1af41198513166508ce33181a50a262d520d2c6af0ca20ec205fc499135102f605f853f00e6255c2c081a5132210044d083b31fd204cc05e88c10d1a145c4cd9259131e0f443578b4305ba1bf42938782834b01cc4ab853f034a12640e841a5834a267a05ec07312ae02f43af89910b3e34dc4c540bd933602fc03989570a7e296c4c782bb059a160405e8f6502663fa40e1899107c60bb48df885c834b0ac442e40bf80e6255c29f81a510ba126405f81d11321069605f89910562267a05fc07312ae263405f899b07ba145c80b88c0817f01cc4ab853f0eee02d42c081ab24b2263c1e880bf1332157c258801d133e153c22b8405132d02fe03989570ebe147c46040bd80e6255c29f8359069a230452d898e80e702fc29f80bd1332267c0d289910e062684345855b00e6263c8b9880d0ffe1b8c28482d5133615fc28d83a480e702f44cc80bf0a7e06944c887031342156c24588c106ce08cc4c680732272266a119c1a5165a26420d2c1a510ba0f244cf40bd834a21744cf8971017a0aa44c540bd86a626444cf8233133612c429f848b118215fc0d2885d0f562eec1c5838f0722044405e89951562265a088c14f023604421a9c23313360d4c05f83e70e0d0d4e258853f0afe122c46081a510ba02fc3818893132226340e784c28467144c4c941a5933e02fc29f823313221c0c4d081a5091623041d9898d2482262c2508353132908ce0d2848b1182457c1d5898d1326146c28989991126266a0d2c48b118214fc05f83d70afa06944ca899308d6265c32888250a26116425583f7101a203c408899b016a262c3c787ff0f0a1c6c4548497134210ac381899112e203f40c9808f131e08cc23686af026626643df889313190696250853e817f14fc05f857f03490f260e78500834b14fc71489990a36264a05fc48b1182266c27d885d09ba264405f8577133e0f240d2901509b620344ca87ff18b226843e08999247e265a27dc99f09ba0ac44c844dd891623046f8897089b714fc4c9856108d6163a245c525132511ae29f857f0a26266a16ac9a10c562652159c5990f1508164ca862d140d06b651e8a370c5a2972019c99f19fa2812014c0b5035606bc0d684dd0016189c01980e708d6008c0308029182a07ac102888f0eca0b542b485851f9a1412102c3db07420a548ed81eb0016189c2a6853b09161f94683402989ba00cc073846b035a06bc0118e350016189c1d0838f04ee07e409380ab00c2018c005862707420e3c13b83db20f60fe411b848308ce06ac01482d50b4218f2014cc6717e6326c6508ca30c1e31dc65380290bd61c82073c03309ba06b41c781ab1a36034400a90890076028c67f806d009100ce2d4803280db425c6338bf302ee3202019c38f07b60fcc005862709ba0e840d6838f07b613ec64581eb04ee029c3b48149027601840318033040a120c3fa88bf10b625ec0368c9c806707ac053800b0c4e0e841c78277035a15241408ec11aca083409384db0b6600cc07388be8067002c6358c7517de19bc159803289f7199471a872689bb13ec2d7837106ce0e841ed85b5052a304403084dd0ef217cc00a803f164e143a2dac38f0016189c27d85af06e20db41d081ab0dde16d424e8613082e2c9c6b28277199a098c2aa45b58c26105c65344fb8b5e0dc430984fb18ee261a27dc3a103560f6c24e85b524f606ac24e85430a7616dc00680d10b1e13ec28981d68b6f16bc1b886130356127459381ad035e) (ReplayFast.packedGroup 6 0x12640e6801d093a088425884a104ba1ad426a84d305e6041c8178cf8819316ec0644221893205ac125855f003a12743dc8a4919020e9c25086b502f20b840838fe109a503fe2af80ff0742069c2c583a304a6094425084650a9e12c40e683db16f2191c245825c81ff157c0d383db16f212640e682210942162c00e828d00920a648ed81790abe05ac7e980ff0d0241745904299809205e40b58d2501a203fa146c1a7003a162c24c81cd07b64904146819b034234941f880e701a20e9c1c5810b07aa05c2146c371034108862508221051a034407e428d84420f6c0e6828d0932411c5bc81a70c8e09742c5838b1f12122a146c11b0242346c07e422187b62de424c81cd0076477c058801f019a496c11691db024e0dc40cf8b03205211a43518414834f07341ed8f8b07f60fe41c681a706e21284110828d0236048468d8ce904590a367c583db16f20fec1fc81a70942088432383710c261f8c103838d09321c5c899828d07160c2c24e8271969202f2110c3fb07b60fe40d384a1071a0dc43f18b790932073414082991a4a03441c5861304e20c2c24e83010c963a8c246858f0a6a088401886d3069112361b886130afe1df412443018abe46bc7144271893209c4903826d0806109214cc19b034d09c6201842084432aac2848aac834f12841ed83f9071a0734138906f07163e2c5bc8299034e1f8c24c848d02d6481c32592070e6e191c024849d04421304180448d8092069c0bc438ba0aa415a14cc4a1091a07341ed81a707f20e341c58499084a108c903816b21be346c5818298891b07340d3849922021284235c1790091069e23581cd07b609c41fc906f09321f8c095920702d62de434084d1207a12848178049034e1242235c3db0fc611ac29e81cd07b61f8c09592070abe3e2c5bc825d09a6128452b848b8d7a07c405e8009040b33f4102447d82f636da235ce2902550eee2ce9274839b0eec0e6825c886f04ac0b742458d1a1a3c5f041cd87b60eec5bc81cd08d60914355849907b60fcc1c6838b12de1a0c4098fc9131210dc32b446b839a0f6c1dd8b7906ca26220e6c3bb0942073222cc2930f4a0a5a0e6c3db039a08641b29089071a1dcc90041cd848a0f6c23583b9049641ec22c832d03fa0a5423e8b03039911ae1dd82450d561264235848b0d06407c517448b876620343ff88a90e5229ca23ec3db052a1b748c2446b8776126412286ab165a256c34188131f9225d410c83652112451c1c684378266340c23e43bb8a3201ec7ec433f8ac6057219ec6e1211909161228367067a128402483650a4a25ea19ec24506ca1462122cb2d07be0cf415a90c720f60e2c1c683bb067e34042958133016a02f421b851904ba09144ad83a91381091639487fd048a255221bca25157e28d41d4c43710490cf61ef90c707160cf410c83a9094214621d4d0c707160ee41dd83a90c9a128c1ef833d043211ac236c46d091629f455c448b8c5a18ac539446d940a29ec3188acc88d712641ef833d043211ac5028acd0b7228ca235c49907be0cf410c89551fb620343ff8989115225f222cc3df21910fae00183ea882b105c20a44358bca45e2180c3011781105e63e80431fa50ff621091610d0d0be617c8e9287ef461c2c743d58d860cd47c443c98006424c2b84203877a0b0c101843504e90d761b0884286230c4455e43598ca2194c5414311862228ca1a9c1c1140907160e28962869b25940e589e285fb127416ec11513f10b562218e12856737740c18eb8832b3bac0ca8ddc853f054c0e5829c83d322140f441779d6e376c0bb8e9a84b3145c4f342278396145c4b441e98d7a14420e2c1cb13c105e65c981c5031605e46de41df8baa0b5a0e0c6530ca22d320c7c4e72305057e0af8a9e82c70e84311415f95422a9451583f714fd05461ae8a1c81ff12c40b39101208e026426a859b0849034e2de82ec812f0f2c07f40278f2a12c43a84003804e0f740018cfb037e034c0ae811501fa128c24187050e6d01ee0ae87048007057438286630006009c0ae811520a60fec03d8f93012e3e7c0af8fab02a208dc79c8263017905460a8855682bf0acc8814097889a38ba03dc29f20ae416c1598f9f0cde3eaa013c027031d015e7be8f9f08a638ba013c15d0e160a041f180d303be2c0c81481c104960a4c59291110946096408a81b101ca119c05292310de6057c73e8f851c9a388c02b807b004e058c04b41df9a1207061e782ad0179069638287e2831f0f3c0c0c2a707fd058e8d5873282bf19bc7c6866f089a38aa098c6510a0d032e7c3866f1f01028e08a815f02ba028c3af859f02aa494c3a6870b0006198c06780cb0972008c717882708a23df2051c15f01460574382813082a30a8c2aa41319be244ac1fd877d082e058a051c15f07fa057c0ae870b022a186c0c0818f034229340cf8105023e054415f813109ce028c39b916f239a1fda0c7c15f094506061b784170d7a058e17e86131f49057e0af816282db3dac2258e0682c7009408984990cc6009452d81c1087a04540b18513175d058e28986bd034a2e2208ac1150a5e057e15380be822b14bc01289de8227496424c81c124a605541df874d01962f4425c80230d52067c0208373047a48441da84fe804b02fc01281131926077a089c499022a181c0c783dd004a3f0c5748fe90226))))) (q (q (q (ReplayFast.packedGroup 6 0x61c37f44038a7a057419f835b8dda163a1acc47f08ca022407e434382ba128419f83c104ba01b4381834316f20e5435a835b0142100c1b8805786b2184c013866300ad0c4e33183131c39100e5bc83d9000a1c0c57480270092163c2bf816b02f20bcc09383f9803210f439b43e9832205fc6e4435b87820574002834316f20e541ec806d15d2128413a80fd05e20d6c0c691e706e201240938cff02f10f563038026879303b464b43aba4ae415a1d2c9b50b0e25b21c5c1f907890dde1b4861286b7007c00c80e28687057438183fa840f0284103425983f6081e832818c824b04941034227844e096219ac54702d6086a0efd0fd03be109218cc15d04610c5619f856304610c2e0009061243211d468c4301885a009a17ec6ad10d909961328e4104c63922132c26104ca3cc217dc49905bb000c0f742cd8b42009a14cc40f004d0a3604486be84a71494013421587a218d20b2c16519de0d0c943912484233fec04b41378962459208bc6ad0e59034e1f380d2812f025c7d186cb1f69025e36886c71f4901ce2be83d71f9e3f1c6a086fd0dd604cc355848f0e59011621e80170032307a013c52f004e27ec022849d12c2045c38189df13f215f403989bd07560d5c5b5900480e701cc02289610a5e009c4fd811707ae15f438189df093a04dc4e783510d5e00b48d98097076a203c1bf83ad0f0a0c644c98211187225ea09bc04512c214bc01389fb022e27e438189df093a25ec2d8915480e701144b089f9119601cc916879480e701144b0852f004e27ec08b89f9093a1c0c4ef82a7135213ac4e783d71a0a01ca08bc04512c21274297802713f6045c4ef821504be232c09b8c4913e904de08b89df0a5e009c4fd821504be0fd4022849d026d0856022802713f614bc2b1849d04a5045e022849d0a5e009c4fd8563042a045c129ce7f04a50856022849d0a5e009c4fd8563137a2ef473f89f4826f481c10a8caa822f011424e81171de20d844bd4117808a258424e835106ae273c4bd89bd0b62045a022c52f004e27ec16e8ae92021009e01389df026e25841ee8045137a3f0c4bd4045804e277c297813712c23fa4099804513ea0a344658a5b1882273a146c0450a2e27d209bc04513ea06c424e813718e6273a09bc1b1093a01144fa802713be1bac624881311963f241b38fa71a81045e25789a8822b48648f54045808a04544338961093a27e407089f0822b009c4ef852f04ba009c4ef852f094227bc0228961093a48b43fe8473132601b44d485e313e1011601389df008a14bc012825c808b14bc2bf83a50949009e80782fd004e27d402288cb0dc23fac2ba86ad06b6025a039c9bd0b6225ea013c115139e14bc92c8961093a15fc02288cb07961b847f5835b107a009c08b4045822a273c022815b174e25ea022c52f022a273c52d896113f2273c52d849d008a01ca08ac9f90dc23fac2978115093a258461e8c5917a901ce1568072808b273c09b801d07ce402c176804522a904de4b088cb07d21e547e7813713e90a2e0e5885884d3109445d842284a71af4727802c848b0ee476091a90b8e094a119c23102ba1c146f885188463424c2904221848a2722103c69d22ad06b62ae84711ae231620d3c6af0825059e15080bc8277022c1d340cf8b06033c62f410b87ce0bb207fc3c90acd0236128925b011a0a4c581902905f5039e03680ff034e0f6c5bc8499039a03f4250858d04ba162c05a80e7019a034400e810b0c26088409d92410092059c21e9057061a13bc7fd82490a4a12720b3c049003a02d40b381ad02f1059e0b58167046647da09dc613003a0ddc103819b04d208c43b8813a8463191c118864b0c8e0c8c23687b084d31f741c142078c96184c323820704620c8c2368e2708aa3e5a118c49d12c22d247e68afc84430f6c69a83f3021e0e340d0838b035b1c5c09dc5a10599042e00e8647016a476c325810b021e06840cf8133031209b41198315035a15f463883a91f92204c3e2410f886e0122085d1db07b60fc41b88049025605e40b58167209234b404c406d87b62de41dc824b20f601b40858275046212842318294821700741ed81cd16f20ee403691db20f60dc407f812b014a04ec087859d0c4e002c024824b074e24c40858178827741ec0368371014a012407f91db0256092c1dc8499039a0f6c13b8c6d04620a4c07380d1074e41240bc410f80921264313864100161e7c6968c8f02f101b600e806d24820f6c0e6824b080641ec1dc80ff093204ec07380d10fae0e9c08782210336042c19a8adf02e108865f3826911f609d209dc24b045a34941be406d87b60734125840320f603fc5bc8377184a077464181291a36029409d8d250092462c0368aea81ff03fc83d824b0772157c1ed8b7909320734110857f0962128435a84d509a60bcc340905d0e56123c5908371208d08862af8221003a03fc12583b907b62de424c81cd01920a640b5828b23b6086c0fe83a71fc2128414686b5205e134a145c299044203fc83d824b077207341bb8613190602941454299844203fc12583b907b6406c309828d89420a2e35a85a084a747cc676422187b603fc125822120362de41dc9241039a100c12986bd0abe126400e849d0c2600b43a58c77074e1d0c7f0867b0515094e250872b0829088607f907b04960ee42af83db16f2) (ReplayFast.packedGroup 6 0x7de222802683d3110c01341df88aa009a04dc39d0135058e1d1816283a70fa415941a9a47606a20d1c05508690096279867c8007009400140bf817e000a0b7c2db02b905b618a91d682970284304414380321a220a0c49f0a5a126a095c2ad054e29b2094caa50c562a7a093c51d004d04960eb872d17220752089c4b11642443c0a78140821f048c1b681a0821b092c1dc83db074d042615289ea8177042405d8a28821302dc05c8a82813315fc1fb40919566009a03fc4791a31011e1418932808b43541458864803f057400f80450686011c18491110dbe0afc1c09183033e0d040f44047867e0f040ae84a1008a015c2e98047003e0d0c01385a103460244309860b07160f142f985ed03f601fc04c8b770091026608d82ed053a025668d829680ff05b422882d4808f007c022815d004e128419f83c107fa011c2c0858b206612ec31d805704e601fc2d080950296043a04ac2f7078a184a03fc43d057e067c6a44047867e05741e084a107fa007c36d80470dee189c31b863b00160d642a78083015d011e022815d0942011c02bc1a102de0122023c0470dda057419f83c109420ff400f80450db6015c0cf809502c6093c13b822705ee495a02bc0470dda057402284a1067e0f0436d810f00ae0bdc084816304ed011e19f858f02b9007e0ae857f008a128419f83c10db6007c258807f02c6093c34e86b5008e1e841ad8d5c808f009c27c88ab0b41007e19f815d078212841fe857f004e1b6c023801f00320264415859b0b460c3430585a0808f05742bf833f0b1e01141a183c10db6015c08981a1033e011c13981590d8a18240fe87db01f9015e022815d09420f04024810f02de04a4050804105861bb43f3404782ba15fc19f858f078212841fe80450686009c08981a1033e09cc278812f0c1216843c68612808b0d0c0ae802709420cfc1e086db008a1bdc25d86270c6e18ec2c5800b06b2153c02b83fd010602bc25b874f008e044c086819b09e205642d080ed0c2603f411b8259192d04360138273025e0dbc17786130b4210e41e440478942020c057858b004e0124023812b0252049c05081dd0b2209cc13a8663016a0e540e184f10346077c14e83530796074c79b4047804e05e427885a10346184c84a85f303be08dc08680fd04ea011c02f84c4821b027405080fb02060a5c14f40afa2a6089a041c109021a09f202bc15d07820cfc02284bb0b161bdc313800b0db6128431b83590a9e18ec1a18415096a12cc3a780570d6a1364041812704ea03ec076812505f60de40578334824f0bbc52341258cc6128402486b5004e028409382e1024a0afc0d181df0a2a1dba092c18f07ca0d847338613110a0922041c6b50286189c005802702460bb409081970202063c13d920505ca0a744f586070625015e19f83c1008a1bdc0ae84bb0b16189c00586db094218dc1ac854f09661d3c25a863b082a0d0c01383950496020c13580fd03b202d402b90fd0ba604941038c17026607dc02480a305da144c5d941f78cc60d1c25080e502e60dec1ba821f044608940c382f91e3a37747828cad03ee3b52112ceb11d523a9c7528db918f607da02bc24b0cc609341ca839b094210542c580270b42068c26c8613115617cc11287af0312015c9348049053e0fa2112c0b50cc6048402481df04470a741a983cb02a2074e15381d283bf064416a816c80af198c0c48127068a0bb43a2829d1f22110c0b640458686057401384a1067e0f0436d8045049e088c349869d044a15fc2c0858b2066015c125808304d603f40ec820703be1cda02bc58b0b0215fc01384a10d6a135413983f900ad09ce02082070b21015e2bf84a10d6a050c2c585810a86049c176802304f644440ec920505ca09cc4f5823d00ad09ee0cb80270b42184c1b4821b056d050e0138017013a10f413a81430b410896022824f0446057411286ed1c510896022833f049e088c0ae84a107821b6c0b186b509aa1a741a18027044a09ec13b8237013a02842d082e3087610f415f82e5070244dc2d1801908ca049c2a78ba705da1d1414e8d7a85c70b8c2d184390132008a171d05700322c84093819320b9093e0ae84a1067e0f0436d863b0bae40cc13b858b02c5088e19f815d078212841fe82230afe1604113925705e60b8c01385a10346184c1b7835d009205ac5c94227804e182c21d85a084470cfc0ae84a1008a1b6c0b182230a9e163c0ae84a107821bb413d8277013a0bc40a2846484470574250833f0db6058c1e083fd004e0e5c0fe81eb0016189c13b8cd10ed208dc92b86a7164e10ec33b9222808b057425086db0a7a15142a48045099a14e2022c045049e057419f83c1080619e429e8343004e16840d18613012222ac84a8237110e1a9c361827704f212d405087af04460da4176829d0e8a0ec2111c15d068612841138048808b093c0ae833f0782100c33c834309421b6c888840f0d4e05141118044881f12c426582e3857e09f60cd846a84470cfc048881c808b444433c85490a7a0dcc1bd82231aba0e5413e8045057e132c0cd427d8a92151427784f10689093e0ae833f0782100c33c85490a7a0d0c01384a10db61a7413e82e305e60bc434d827704f20e54125824d049e03ec2fa90ab081e184c2d0804508720264285440f8cc60dbc1ae804902f205ac27881a3053e)) (q (ReplayFast.packedGroup 6 0xf6c12583b921c233b46a2802901b6401c13a82df0f2d03de10f826481cb069c2838413033a1a342bc83b30429036628384e907fd011e47f8046819328ac1588a328153009c0ef8e46811b388c1268e0c80ff381c1268e1c80c309346ea405f9c46081c70c40319bae07a46ea4001806203e4078800100c2017c62780a701ca433c000803101ee03e4046405f800200c407b80f9014e039402f807f219e023630982591b2501fe000803101e203e4030c61304b2368a02fc001006203c48498019001a017c030812f06da0fec38186131cf6342c7224061806203dc07880f9212603942af8beb1b122fb40558479090a07ac112812480bf000401880f701f2424c05380e500be018c0cf836d226601846c58d9109c648dc3be867f1b310186030800d21de02ac1dc80df19da02a4581820d1ff1000603f80c921260dc42e083fb006203dc07c80a7033e068411c81f500be010408280011b1e06240b8858b0b1a02242a784f30d9e366203fc0c901b2424c1b883fb0e06170401880f701f2029c0728061033e06840fa8cf7020a2fa467391db02e2023403f82c281930364849803101e20dc41fd83b50e06039411281d5019203d607a86cf0d8e39aa07ace890daa39b2064c3b5019103661b8824106e2424c06c819f00ca029c0d0810502e2010400080e501ea339c0fc90e505c204ba07ac37101b2067c03281a1008235a41998c5321ca476c10740d986e2090a03fc1c3044100c6018807f01b20dc408480f5005904261da83710d7a1eac872824081b3424c03f83710b820fec38180d9005a1af46298d0b0cee41742bf8e790abe12c467185ef02461354185823a81b3424c03f837107f61c0c07286ab01b203240848391076e0b84325410986e21eac2bf83fb0e060fcc1cc82e11ff6090c2eb86a1096e415c27c40d981ca0772064c37107f61c0c3d5807d20b61b0a03fc031212601fc016810906be036408680c90c1a03d2086d09306be029c072836d0c960432084d09300fe01e40ff40d980620584849855f077201fc072825f0afe123c258814f01b20fcc1ca83970732153c089810881b300c4072909300fe097c05380df0962123c2af81971b1a094426a85d5235901fe0188229212603940b086bd18a6446c634835f01b201fc81a81110c2a0db41f783231e49044605380e5202e043619180df17f101fe35e835f0afe157c90384b100fe152c636872f22c903665428c77151501fe35e84b1240e157c1af857f0a9e03641c9839507de0444084807f08ee116a084c3b922ca471c13b808501560c7a06cc6bd096215fc2af854f06be314c80b8e7918fa11d420a403180620364084408d8242157c1ed857f0f5612c42a781012106022404641098c2a03d41da802c81eb1b1c3678eec81b3424c01883db16f2405c340905d205e032601686cf15c5016e7e991c30f0100c684983db16f2405c140837100b60ee4125824504be15fc5b380c90c9603640cd803106460d2474f40d98772092c1ed8b6706e2065c89984fd045a482406c80290219032602d83b90496424c1ed901716f20dc412f8b6701ca03d40cb828d019103d6125819b234a34946b2810904e9016e84983db16f2405c07282a101ea094402d868120ba0b54170c57f0226129216ad09316f2097a128cfd304bd03d6150909307b62de480b864b04a2029c0728ddf17f203d462790cf1c750a8684983db16f2405c0728197051a03243258ddf17f203d47d78e3a8193065c84983db16f2405c08d812104be15fc2478c5301b239e465980c917f10a3684983db16f21a14128825f0afe123c63e8f8918a617ec8d683031b19097e07285a684a30dc48498b79202e0c8a0ebc6ad03ad07fe07281d703aa0fec3be825f06e20ba20f3c9eb039e25b20dfc08505a9042601f922081ff25940e789e28153094412580a88193157c2588f89051a153a053c0a7019203fc4f582a9134d03fe15881088193032452d80a701ca1d7c66f8ae91fd2075409980ff02ce06fc0e1c2af017906fe4e48c41166d05860f38a8b054229ea07fc0c91fd204cc0728ae90ebe07541ee8cdf14b6029c64983b907e60d1c4b982a91392206c54e40a7814e03260f782b1046603fa053c3e324a203940df82e119261cb412580c9061e16040e18add14b61af40ff80f901ee07ec17684a5032e029c0b0907485b70b6c15782b114dd0b6e2a98aa4837f0b6c1f19251061e296c0728b7903aa06fc07c80f705c2092c06486bd094a029c17141bf81ca0f8c9288b7903aa0c3c0df861305de092c1dc82a50d6a00fc20e848112350bbe17782af130d0bbe3098a7b14ea0f541808f0083ff03940ff42e18b3e089417042ed83ea0b8e6c884e11b310b86072872d03ae37c437c42db92f20ac44c342d588f21192160c18d084907ae2bf8d1881bb037c06e805f1fd101ee03d84a880e701cc3ca41dd8d5a0752056c2c1077a07ac12581dd23c60f7c05682748587192c6cb42b782ba0fac0f742b38fbe39fa152c2a51e0207a477a42a5840e0934779427384e62552145c9e512ce073c435427b84f60a0e124896684f7092443581cf13c909ce42d81cf12f109ae2af866684b30f544c3402788a2009a127c453004d093622780268493146c01342278a2a009a112c513004d088e2268026843f112c01342078892009a0fec447004d) (ReplayFast.packedGroup 6 0x37cc6e38e27007212fc20c879d0e3a068c10980591c4a0c148128008800f012c015805d046a17242d9805501e2013c01c887f0eba1d8c3a387a3004e481490a81e309be106425f81271bee372c8838285000e014a027c04f00960154015805d0b9a172c2e49211004e37ac25f9205242a31f46df91830366259a027c04f00960154078802b00ba17342e585c90b6614840ae80510e1e0dc403b80271bd6062482d4077807221fc3b187a3083212f40f640558056009c01585cd0b9216cc6e781f91bbd013e027802b0b9a17242d98ded03f238c2027c0270055012e01580270056017490885cd0b8e17242d98d9d1b4a07e46d4402b80ba48442e5805501de015402e9211046a17342e585c7005639847398e631cae013c07c817b242a394a015c05500ba08d42e685cb0b8e166c0158ef71da23b6c1318077217e3be2015c05500ba08d42e685cb0b8e166c0258f2b1e7e00ac0c88673217e3dda025c05d0b32415c2e685cb00aa012c0c880f90b923cb402e80671d7e06cc02e8067018e48442e585c9240a062463e9183050503e601584310cc1015602e9211046a17342e585c70b3637946f78e051b3e3754131805501e2306485f8e06818f172c706805d2422172c06380ef81f203ba063c0c700ba08d42e685cb1e823cbc13180771efa059c87640c78b96171c7bd405d80ba172c0fe8e010b8e17341108f691e5200ac330875d0e3a48bc8748f6a80bb17242e385cb0b9a07f411085b3043e37947048e0504c607bc116805d0ece417c13781f3236e36c202ec05d0eb2031c14090ed1c0d08b62e581fd043e1724704836918a61b1c70541ef8b92172c0f78c7d043e07f4704859d0b321b1c35c8e0a83df171c2e581fd043e38140f7866b21d2381a110c2351e76087c6f741fd804e17342e385c90b6607a46f38e151c2207e601c887f0ec61e8c25f841903c7119c02884a4831312a40ae870f06e20dac2c4814309b1059e908823521d20a5a062c4ef070101468f680c506d617242e3816d04420a640b387070b8e17240b6862b06c208d42e586031606062463f83bd00a203ec5ec89b6831318bc3158467162e2bcc0c48c7d0ca21abc0fc4167818a0dac2e485c702da1c1c2e380271c550316062846703c607f40b342298b1a10ca0b3c4a30b8e172c2e4859918fa415c90a913302ce066c02441fd88ce078c11480c503fa0882114d2110b32007c674905683c703141108299046a172c2e385c903c618bc114815d003e1d9416b8c7d15ee0e241c68b03054e0a5456a42298442119c06281e303fb18ac14c85cb0b92128c63e8a1883c7171c11440c5844208d42e38599018a10ec11440c58b32167435c82990c5e18a4062859908762c0c33581e91f2103162e485cd0b3219ac0fe80c508762c0c0f48f32818b17a42cc85b303c603143ae87130cea10ec58182d31f1d07f62cc843b160607f2114c02703d238420fecdf503fa3d12110c29902a207bc2e585c918fa285a10ac38f05ad08464f381cb12d106260c48bcb0c5e2c4a105c199099e16640ba801720ad08160e2862f017907fe55281cb146507e67cf8fb3077622aa0fac2cd21fa06ea0eeca6f154a18bc54f41cd857e0b320e1cf6b043e381a054c2cf0dda2e1a037c0a9004e3dcc79e8e71034642cc03741bb8376081c0ef8e108377386c10f8f7e835b3e1c10f8e24834f2ecc5298bb1171a2d0415c89c8834b1af414e8745033b38b410f8f90832b0654702824d1c35065601381df1ee10626316862b160904ee09d854e830b061470881e91c090616013821f1ed106060b08f7082ef0dd4183827f032905d62cd841b08c900ce0198205017904c64f682c902622bea0b3c17702ce06140ba8dc682cf11f474641318c5a06ec5024111875a02f2087c2071bad01860308dd881cb01ec2b080ad01b3094c02440ad82b60d8c0cf408f8a6614d404740a5a0b6084482b408fa1ae13e203dc07b0462036405e80e5077a02941e781ef011e02b40fc9065030102b605682bc81cb01ec1e7819d06ae07bc03d823102ba0294098870b01ca036405e8519070a0da47b040e581ca067403d83cf0aca4a2c1aa80a501ca15b4283823102ba104406c80bd00f60f3c689839f04160ffa052c07b079e02941ff82a703dd029603d83cf0462057420883af0826141c072856d0af60d3c2b2851901b202f414d819d00f60f3c118815d08220ebc209850706a2069c741880d101e1ffc38c833b03dd023e283823102ba104406c80bd00f60f3c04780a5035a14a2072c2dd0461036603d83cf055a07ba03dc0d9068e01ec1fd40d981ca1484087856d07ba06941ff85191f8606740b381890a420694209823320a61594644856f01b2304c873852881cb043c2b683dd03120adc119856503860392087c1890826073415d819d063210441bf857d03623a0440687ff179e148c0ee8111021e15920eec189082606941ff857d1d02204c7e4880f0f0a069c18e828518e107362be81b10312104c0d283ff079a069c740880f0f0a0c6c08882330ac906960e681a50ffa3f1c0c484131d06141a0e6c319082106960d2833d0179069637083db03de1ca40d2819c83873f0c28c418983120ffc0e68230831314641ec836503120a8c0f74189a03a02f20b0c24d03d23dfa088c413026a15b2061c0c30ac9043611288d28213))) (q (q (ReplayFast.packedGroup 6 0x16942cc85f70bf617fc0cc823d032a0104107801f0d4601a408d826f031e025436f810b13da069c03581b480d30e0c0978233010613f2032c05b20ae067c1b7805b002e006400681c700d208f4830843b00ca04ba035c19500fe19ac1904065846608c425882c704de443c00f80f080b70b34830806b048608f41b7836906e200740a581bb00b61c5c0cc8197013a046c161810b026209e4076821b21da069202dc2cd20c201ac11e824306d20dc400e814b06de066c032805b05f6028c82589eb0b32034c210405b859a418411e806502c609a4007803f01fa2b9c10e805a82c709b40b88423010609aa02dc065059a09a401f80fd05ea016c5e4814d837619bc3358f81043e387202dc05b20ba09fa0a5c62721fa07bc1678a5703da002c008800d104e412c17d805b02e204a611984cc80d70b34035801f02520ae40b782ff04ba0adc1698a57033504a603582cd003e04a40fa81bb001e209c01f804303de0b3c2e8879101fa068490686450c42052c1b98247064e0a5400d414b86c6224c13680a302a104a6166806b003e189c04e81a1025234f429c816c82530dcc029810b03b9027618a86db0e2e47342e9804309920b241c781f90312153c044808501f901ae166906100d6015c38b8a57149a06ec23682790a62052c80e810b025227b2035c2cd20c20b540d4823100d607e40e0809d001607d40dd88270242107c01f91652316095c906864101fa2f4c10184b10c420e240858295031a028c4f5409d835208c410090610c4e09e48d6809d0baa05d40a6819b0992133c0b1838f0d6905363138279032e053449e8372838301ac0fc82cd05aa06a4118820106ce091403683f10146198c35a83a1198e058c26784b103361df413681f5020304043158225159104060e0822507aa18cc7ce406b85aa01ac16681a9050a14f411881f50376048401f8b8704061e22035c2cd05aa06a4142853d20c2189c13c853101f646b401f809d0baa2c0c13581012082065c0359181012d0b56323803303750b4e327846901f90b2e3ea833282030404135407b83d23dd2039c07300f508a6114807a85930b2c03d404b809601ea161d23700f509ae135807a857b469403d41eb83d601ea02dc05b00f5037606e807a8133026403d406d80da01ea134c26900f50aee20a807a81cf039c03d42b995d201ea15bc35f00f5063e0c7807a856739fc03d42a18b2e01ea14ec72f00f50a6e200807a85270b5c03d428d891e01ea142ce2900f50a0e398807a84ff1b0c03d427595ba01ea137cc7d00f509967f4807a800b001403d426396f201ea12fc77700f509763b2807a84a3481c03d424794b601ea122c25d00f508ee8c1807a846b436c03d42338afe01ea118c55f00f508b62c0807a84431c0c03d4215894201ea109c58f00f507f62c6807a83f3162c03d41f38ac201ea072c07b09420b340fa82cf14ae44ec008817900ae03f45e180e519fd07be3cd801f04ad07b630f835880ff180c0ca81df0cd201fa0f1c2fb0cc5076e000885a836b293c3158a528317062c6468dcc8317062c0c18e8e834717dc0c9c1c720ad05ee1ec8fc50eb5026e86c809a82bf08e412080412491039619786c2815b0d9c38340ab83ce21c2047c2db017a06d4438405380f602b4047858d003a056c0cf819306c6184c05580e500a61292072c19b0afe20a41668545104e076a029c08f02b6066c0cf836306ce02b405591330b1a15fc52d801d00a6415c35b8707249e3ffc0ed80db05b216b2055c15b011e067c1b380ad0336064c2bf80530962123c91b841718fa1adc4189057015611d43838215045102ae00b801d01561c9c0c440ad811e056c25080ad091e057c91b40ad8942056c0cd871702b602b404784a100a6067c0cd82cd06c60d9c0f1913320ae1adc383834b05ae007c3cd408f82b6023c056807b240e128473f82b303361c5c07286b7226605ea056c61306d2001c0d1408f811e481c118408f82b601ec73f82b30336067c04780ad0d6e44cc82b41e3865a31320d9c1df004e3dd20d1c161048e182a0c4c717084a05d426741618c26001c455405382ba0584383805302b6066c0c9846f0c264734899925702f7415c166405380f60584029857f0ac61294376815b0962123c7c486930d321adc94391110166067c22f87e906521164331405380f615fc0b0815b0942014c2478f8902bf057435b9287028b415c07e812b8e0e007c8ef405380f605840bd864b0e0601ec250853902f6192c0ad8ba7003e495c42881450cba296c166911106060a5c09583111d5e014a095c12b02bd060653f8a6d055a2a2a0bdc15b08dd058603d920722720d8c0b0864a82cf3b1c2728f9482c3158c73f407380e6422a0aec15b06ce067a07cc0070c2503c62eb8e7881df092c3eb829280bb11d402184cf2345013e30980070c1500ae0b08181040e3da2003c02b222217242e5804f000e017400385cb01de37e40f48dfa81df17242e586d5009d031e129824910a901de129809280bb009c10f86d51ea500c60188027043e3bca02ac60511ad014e6d380271ce90146028821f004e3dba028ce1903d23832027c04f1c1207a470a404f843e009c7b6404ba1d21c1c16b8389200100e61ed83f321d24002015c0070b9a08e2003c007009600ac02e82350b9a171c2e4921503c616742d980271bd2) (ReplayFast.packedGroup 6 0x2c07e87f3016a00c403382810036030c1228a0503b200f409389eb0796202c5eb403d846608c42588432803708540f7800b00b6076421c80fd00a6006c03283bf01c6021c7f2812d0079019e0188067136a08542d1800b01fa1fcc02d81d90872005400d82330b320334198827d09e208a412884210065019e10a81ef0062091400580c3136a0bec01f9061047a09e42498b4914f500fe122849300c100c602782150bde17c42cc8031013201442108199084a08c413e8057001a084c116816306ee2f0a018c04f042a17bc2f88599006200fc210827f02a100fe17d804f0be200fa018c1f9048a013c00580fd042a07bc2f985f10b46166403380d1019a00542328031003a1084266804a8063002c07e821501a200540fe81f90b46033423284330106346c0f785f30bde17c4122803109260124309804b02a2450487c925680cf06348cd803f9e6e01fa01ec24513d5002e005803f046600f490281f900a100f600581f90079002e00581fd007e019c046c05100db17c4027406783fa00f601f803383660232005c033001500d60368f851ede093c70c4033837e168c01f8033009e0b32019c1bf0b46166c10a840903da021401f80fb061a444421d8067052e493c067827d115606540308033006a0124029809500ca00f201ac1d30cd6091414f4033807e01840cf8035018605f4335824503fd002e00580fb0066013c2f985ed0be200fc0a2809700fe1864056807f052e028410f8d9f1bde125420340a19cde092405040ad807e01fc10a8a0501f60a5c14c81e9004e3684050c22505122d7c2588b5c812f00fc0d3807f834a07a40e1407b842a0714249862b090d01ae1228492806701ec0618033001600fc07d8195059a01ac15f913705ca08ec0e9866b048a0a7c030406b807e0b3410a8083096213c4615827c807b01ac01e801a80f700cc005803f042a084c04182cd222201ec03f80a108160afc1c0827d012e067c265834b052602b2050c03f059a444410a84f100a609f40cf806500d60dca03fc03f059a444410a8083192201fc25884f104fa067c03588fa80ff00fc1668215087a0afc04b921f23bd01ee2ce84b3096e02ba036c07b03ee088c7064033842a02a4109400b8866002c313843304260e3c1cb81af035600fc07d82150066007c131829323be02c401d827d09aa015c036804f0c2603c492b836104d901b60a482cd2222463416c823d25060602019c1af042a00cc0588707071e0e8413b803f00da1704122866300fe185c005866b1aa900ce0058215014200ca095c1ab092500fe09581df235a085491d859303ba0704061803f03ea04ac087859b037e19bc0c3417f848a05fa0c3c245040e061c6028c071b66133c0bfc22d092504ae10a859303ba48ec8d6859b037e070406181911c1e37646048c0b030e05fc6da8dc5099e0414116823303f205ac0b4812b07ea050a0c8c21f03223c020eed1ad0b3606fc2cc913b20c248ec82b842f046609442588229071e0e8413b91de838f19340a641c1842a016a0d3c2150cd605142c9803f03e9051610a805101520612095c21106020d3206cc261017902a625280a9028a088412b804f0c8e04ac06c40a9828a088412b804f01520b320a2c4a5034e07bc05482cd06060512054c62720c2458452b90fd038209f4008800d094a03640d381ef047a002c82b832b0152016c68e41c194ae015a054c1fd03f20b3c054916482570c0c888890f01f903660fc86270c26036425281ef00b6002c0f69057087608a403381c7096200f40cf836d025506d60e789a680c301840ef80271de9043e0ef810e835306a478681df1bb906a60c38ead03be36e20d3c1ef009d01160228594834b070c0138e12832f03fc32880aa831f092443540ff81fe21a20b8c2330d8a13cc085416f84a212c4252816d88ea0a72065c0cb0cda19ac7bf414f866e21c20a5c10b094904de1ea80aa8263096c42c411b84f209c208cd26504a9042e0f981af20050406376864719160276119809c81e308cc0278161196103b625882bc81a7013c0b08ac6813b08c409b4089875221a2034c4f7066500f60ac837c803700f402d823300a6415c2d181ef00d2053c0aa84f1013a1a54118825101a6006c07e82c7037e06bc114401b8c92006c044822881a70b640668649061a08a201ec05b00a6444482b859903de01941068209007a010407e845b0d52034a04ec155029e016c2208067013a444482b859903de01941068209007a03f422d80d381de063204ec3ab0466444482b823d0b3207bc2108695013a0dcc199409d832a08f414d846c80d3027402d80650336067c04a90570bf601a401d859106e60994073818c813b05640cd8095226501ae0ca819700b6456c1b68ffd05d6047c08c82f3077e00740b6803304f214c47df83c901f60e8421c82c50cbe1c1c5ec8a2900d62a2a04bc09500b6066c0cf8381013a0db4179816d0e0e025a04ed1330879025602d80650336067c04a8123013a10f41729137070207648ef801f032a0dcc0808244813b0a3461a826e812b1c5c0cc842f18a60a32032c09500ca066a04ac05b006a065c220806706de00748889057057e08f42cc8233029e13c48308149032a0af492b8095041e003c186854f062a00ca04ac14903f603b401180fd011208a404b406580b6067c1b7837100ca)) (q (ReplayFast.packedGroup 6 0x164030c36d07f6075c1b6866300c2067c0ac905b00fd0186365866306da1b3c7aa4019894e01643af80df02a641ac060801880b31ab43b7404d80b2013400784811a79016609181a106da1c1c02c405d82e2044a02dc10f1bb2087c7804059800608c415987c1044a075202bc7070425013609180ed0342066c1b786130399012e4b281c910d100fe396829b03a9009e0018858803712c4078801a803f1af435680168037007c076801b096208c4119843308ee11e40a180ed04de0b34888800320ae17ec340828d04ba1a940208061008a05941ba823f04f2023a00dc26f0d2e12c4118811d0d3e04e411980f1059a006c219801f803e077c0138d20803f30241268c008037117c23080b30872008a00cc0b91359004e001885a801300640dd8019030a002400c801f003603cc009401b843e3c0a009c0030fca00fc00c80090b26004c25284a708ea006c0fc8229009a013c2f9804b098e486448d80f70179013602785f30c262ea401c80bd046e03da01fc0190359007e2c9821f1c91006e10f8f8c801300640c2801b0376164c6ca8e110006184c0b082370012246c06c8de8801308c4004827f09c2049200dcdfd246a006c46b801f078e389200dc019030a06ec00f8ddb1c4a303c00180130342006c11681f907f6065a00fc01903761f940c2401b80ba03aa00cc019081a01b40ca4019801e006c026803f003201b48888f4703e6004c0018475003e002402b82bf024a139476440578026137c119854f09e23b2418b80590ed61d2489086c71d5647347cb4019803601b47b8400f80061292006c42f04660064134800f001a415c18685990842133415d404d9aa6349c2e5813e807f006c7028e1b0b9617c401f81bd084900fe2e58c0f0026481482d800d084e11d40f5401b8026077c7028c0f00061b4471391cd1b6e00fc0f98475003e44440048df30036137c119854f09e2051c6e3403f8baa14e4212800f001a10bc1868128805713d400f85fb0702006482b800d04d1007e0f984750189006e09282bf09ca371a00cc20b0e2d005e00b8e17040e388200bc21f03be3e0a008c5f3009d002e25880f08007005c005821501fa006c001801100a202a401a40118032002c10a806503b219242d187f30079000e00d8017000616642e585d100ca0532001c01b001603f400c8017042a0664212800f001a000c3f9830d248e168c0084015810e019c04a40118a6e21440a6400380160854212800d002a00440cc8019002e00f4217805704fa007c00180a306ee058a001c215033200640058425001a0054008803d04fa08c400b80c302d208b400180bf0866084c26380a9009a0a9c151851715f1007e10a827d0036006411880170382030c0b4822d042602a40e381a88037002c07e8019042a006c40c801f0c260704061802b16060664212800d002a00f433182fb178605e2015c01b003e184c166401fa1d2006c00580fd042a007c148823d20c20b3200fc01b001603f410a90ed059a4184212926f001a020c0c64019803e43a400c821503de013c00f4019803e00ac10a80190842005c01ac1850cd601fa015c00b242203f200fc01f006a01ac10a80190842005c00d81950cd63dcc0138e1c803f00d410a80190842005c015805b054a030c01f81e300ea01ec00f820480eb002c0738662806b08540f78065042a006421080a9006901ae10a80190842005c04b80a903de01d4032866d00d501d610a918b003e01d204bc1950cde005a04ac66d1f55021e0338f9a8033005c581801901f2019c2cc80871f360b3c0328034810f005c33680171606006407c80670b323eac167806500d73df40fb8f9280cf19bc3358f9e80332c0c2cc8017042a02a40328019009e00fe015866b0cde032c0f48f7280333ee40a64017801603f40358215007e418400b8019047a090c17a8291065643b40cc827c8033005c01f821500322c0c21040198016005c035801b00ce06ec01f81c1042a418413c82450032015c1bd8d3d08d9006600b8215003200fa035d0e9002d00fe00b806b010e0bec874803e810f198c00b406b8036005a033c017042a07bc8284031a22203ba00dc00b034500665818198802f08540339061003600c403280170032021c018801b00ca070403580c2803300c4033801b00ca005c0e080c3042a41840058019001e03f404a80e3012e02645a48bfd01c902661228afb162229ec51d8111047a08642bd834f15e1025e00b80110382030c10a90610d2a189c072409580ce00c400d8065042a418400b808785f6261c041c22d047a090c117904a803308540339061001643f408d40178382030c10a9061048a002c006842321fa09e400b84b109920064249805716920d1c57d8b1b147604443e44019801a00641f64017842a00342118231002e10940ba85d50382030c122800b09ae020c095817f0865020e87e9061003a020c0fc8189194e081c65140839e123c4c71f8ed905a23c6a033c01b00ca00c416640658016064a01fc21500b6030c12284930549006e00d9111006208542fe8599007e1084166403fa222085402d827f059a0664212827d0d9a015a00dc03100ce0a0400d80c3042a166400580fd00ca06ac160803e80cb08542d1800b01fa1fcc01880670502006c2cc80650c020b342108199084a00f413e8057065e0b9a032c2150b46) (q (ReplayFast.packedGroup 6 0xf0c00583d5004600b40b0802508823c4c0b682a4800f001c00a80030032218a005c003001500660018869000a000c00e83d104be02d41ee8001035607cc438840508ae308c01e8003018d00560028003000e07cc438889d002a0a0c4518fdf0af2203c40887bd0e3600643fc819f112a0d1c1518707111a0f541158ffe8033000c43886510af204cc0aa802110d90056001884f002a049c45240158006001c42782270e5a06ac005c16f0035001e0018015000e2274001889510e221dc7ee88131f9215f445182a307a6223409a8011109d001e0018871000200ac253866307aa006400580d30c2601b40039101084e01fa00cc00301be01dc73b40158006005400c8001113a21dc2be801080431acc00fc301037213b2008c005000607cc1098001026e1c1c7ff868511020d1c008819e8033000c022907b07b600ac0849029204a00c413f818e802b000c4388019008a007c1ed80bd004e3f6c40887ef04c60f54338862d10e5004e0b98176801b000402a4005846600ac001822d000a21644af82b112d9001600180050cc608b406f800d094e096c0fc8e86801b000c0028663045a037c0098015016e194c72c800304661cb400a80130ca608b400680fe802b00140da8013000a03844d6401380060014119872d045a02ac0a78bff1f92204c00991f11681004e0018233045a02ac002814f17fe3f244098c6f0e59001600182330e5a0014009886510e231cc15680bd10c642b442d401380260ac4002850d0027283c00180050466336c3964005800608cc396822d015603fc0cb8005001b02e41eb902710221c6c0484005800608cc002822d01561cb40098089026600340cf836904e5004e00180b50466001411680ab10ca1cb4009804d10c21544156827310c6151c05e4005800608cc00286bd0e5a1ab4010802c800b000c01c82330e5a00846248003009600840208033008600e41eb80050ad61a0c4098fc9036e04cc00a8219109202e447a4041800600e4119872d045a024c0208c48809700e40198c79000600e41eb82330e5a08b40228a26802b08cc00a4043800608cc05a80390e5a008466040418006072c0e488648073000c01c82330e5a1ab41168045005a1af486c80410a2e237a020c0c9050e42a43fd4039800608b442c4021800608b40224005804207e40024033800608cc08b4021800608b4119816b065e0084396402b84a600ea011c003232500860228078801308cc06a80d702060082002c0050012008c02f81df043e3e12011c023006600740154023983a077c6b0400984a600140198003004600e4272803f046613fc8879219059e0c94004911100821b2c711404183be3cd47268f490b7e099c10b40399c66077c7d24005800600e421580510082062c8e6804323460b0c1138004808300e4001802309c6034c01fc03b0e5900e60018023007238640c180d300761cb40b08166807700040864039827a023400185cb2336120411a806d01a605840b381248047008c766803900da3b1a01cc21f1b99008e0ef8dcc803f0f1c328804a8033000c0008864800b1cb400281d4802f214c450813510f500561a08e4b051e026a009c00300021424145401180020074112827b0e5a0104090823300b9003604f8858800300440008c91003e004a000c001003e005a000c011001a000c00f80190d7a0002006c01f00321af42a18541007200440fc800d05ca44dc2408059002a1d2c7d9401f86ce0fec0fc803906ce06845968043033e041409784c902ae008c3ad83910006052a00bc0110032000c8bd801f007d000600b800105f900e600882cd003245ec01c8367228e11040bd403980320044166917b1922004a008c03b00720d9c008817a807301b4309801906e2000c01d804f21d217cc01c805900020bf40ce403b80321af42f7801906ce1d6c0d0819f07720ce48a48b2d02bd006601d8613003200ec309837101e2013c2f984b9001608e466181a08033476c00c403b80760d9c1b880138002004a020c23301da107402e403b803a08cc0d0819f02b200ec02683b70662003c0f9810b056613c403082cd0726045201dc03b033e068415b864b020a04bc0218069059900ee032819f02b206840828003003a0adc3af823302e600ec090805c8077192c09780430076010406d82cd2222463411f832304b201bc70f40618342067c0ac8331023e0edc0ad801d00ce01840b882ca80cf06bc11982cd09e213dc0fe8333020e04ea032c19f02b6068403082cd09ee0ccc08384f102b2007411982310246048464381af00ca04ec1dc80672046090a033c251033e0564643815b00c20b3427b8333003a08cc11881af09e2019400181010232153c3f98e7b01161d7c69280bb10b501960cf8061059a000c0ad919f0482076a030c19f02b60684001801d056e08cc21f80430666185436284f300c206bc1188123013a133c08c87f3010a314c7228e4301d2216c03283db14c9019680d8c9e80c3010c6298428803301645968001202e0e4c1b68003076e013403086ab022a0062030c36d0006337c06f83fb04422cb4331804d00c2342c0988e690daa3a12030c36d07f60884331804d1ebe1b5c36a8f9d00fa3ec202ccf370ca2194c4d6401986da0184253801900b21d7c0ae80df02a6019405b80b90d5e2cba032c2b706da013403e80f480b3) (ReplayFast.packedGroup 5 0x1000e000a000c00104a62324129801111ad000e001800f0003000c12980010026094c01d8017000201240d582650016007446b80090cc600ac006800500fe12048d1814c8013094c00088d7002e005401d8009006e094c000804900760ee4641824b18b5005e1298003000222f200ac2530002012446b8483090a005416690e900690056129801501020004024802f0052121412e803b0906006c23c8063250e0084052826509e200c200ac00304a60004009c25f1179003e4af801112d9000e01180170362007c00c8015004a0f5c328902707520894007880d102204cc001803900261ffc38d80bd028210ac161802700020a8483d88bf11a223641b581e1179d009e1618032802b006401180150049006600f8023002e06c446b800113d600b400c80bd130e0e9464290ad13b5007e01f801f008227aa00fc023003e00fc0138fcf0f2a005c64289db070e19340d883a5007a42a44c34041803e008c0d8803f074a005c64289db08ba1aac1c3864d056a261a01fc01f004a008a01ec1d11046140c2d889c88073230c00089a68047283c0118037802602f2011c023119e000401b4023941e008c00889e28047007c507802307b6007c2758c6313a608644bf403793c600445074023804626b2002c4f1000a040a001c003007d0016002810a8067000c13d4031800a08a2003c0a7000d00be00180dc805b079c003402b80063432013cb65000d0096070800680472fec00340218006433a00fc1c9000d00661558006802f02e40034015839e001a009c2af000d00461588006801f0aa4003c00f000a001c1f381f300ae00140018871002a194436d80110356008400383e70032007c00b80b504ea3f5433183e1055a02f42448012802f000c1e583e7002e1014396845703d5007e002800310e2353440887ef0ca20f9c1ea82a70ce22134023862700e2092c3fc827508f621241e081e48033000c0108871000e3534408871b101e1ef42bc8651048e00bc0f8886d003e005c09980b50475004600a80210032000c42c8003000e21c400882ad017a12244304011800621c4003857907ce008c03982ad044a02f4396801100a600da011c00307ce011403940218006063a00cc005000e0f9c0f98056802f0c046a6865110221c6c0a04015800621a2003c003000e089443640078006001c00a805304a6213a00ac0030002094c42240078006001c432800310e2005400083d50032005c011802c802f000c43881611d6a005c3288f171e19006609980190d5e00b40b0844100b50066001887110ea34cc45040158006000443881ab04ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32764 : (runProg 6 (evenMask 217) (s32764,get4 s32764 0) p32764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h44 h60 h63 h64 h68 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R (R Z5159 u14 14) u78 78),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5990 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,(R Z6839 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),(R Z4785 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,(R (R Z5330 u20 20) u100 100),Z1148,Z1148⟩,⟨(R u104 Z1962 104),(R Z6234 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2939 113),Z7164,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4956 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R (R Z5469 u100 100) u120 120),Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z6496,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7455 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z573,(R (R (R Z5081 u14 14) u20 20) u78 78),Z573,Z573⟩,⟨(R u29 Z1471 29),Z5638,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R Z6700 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3572,Z7783,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4136 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,(R (R (R Z5183 u14 14) u78 78) u120 120),Z972,Z972⟩,⟨(R Z1759 u100 100),Z6030,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2714 113),(R Z6872 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R Z4841 u103 103),Z285,Z285⟩,⟨(R u24 Z1204 24),(R (R Z5365 u20 20) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z2071 104),(R Z6310 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2993 u124 124),(R Z7200 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z500,Z4993,Z500,Z500⟩,⟨Z1388,(R Z5504 u120 120),Z1388,Z1388⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6546,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3341,(R (R Z7485 u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5100 u14 14) u78 78),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z5693,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z6739 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,Z7840,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z5227 u103 103),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z1817 u103 103),Z6088,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2781 u120 120),Z6950,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z320,(R (R Z4906 u14 14) u78 78),Z320,Z320⟩,⟨(R u93 Z1281 93),(R Z5398 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),Z6350,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7323,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z5029 u103 103),Z531,Z531⟩,⟨Z1410,(R Z5538 u120 120),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6586,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3410,(R Z7596 u64 64),Z3410,Z3410⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5772 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R Z6766 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4755 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1107 24),(R (R Z5288 u103 103) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),Z6158,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7085,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4927 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1336,Z5438,Z1336,Z1336⟩,⟨(R u44 Z2197 44),Z6412,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3158,(R Z7421 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z555,(R (R (R Z5063 u14 14) u78 78) u100 100),Z555,Z555⟩,⟨Z1441,(R Z5577 u120 120),Z1441,Z1441⟩,⟨(R u109 Z2357 109),(R Z6670 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,(R Z7729 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z802,(R (R Z5139 u14 14) u78 78),Z802,Z802⟩,⟨(R u93 Z1591 93),(R Z5848 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R (R Z6791 u68 68) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z931,(R (R (R Z5165 u14 14) u78 78) u103 103),Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6006 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2651 u20 20),(R Z6845 u68 68),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z4799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),(R Z5335 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨Z2952,Z7170,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z441 65),Z4964,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,Z5476,Z1363,Z1363⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6512,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7460 u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z579,(R (R (R Z5086 u14 14) u20 20) u78 78),Z579,Z579⟩,⟨(R u93 Z1484 93),Z5657,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6713 u68 68),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3585,Z7788,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4152 u14 14) u78 78) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,(R Z5194 u20 20),Z984,Z984⟩,⟨Z1763,Z6046,Z1763,Z1763⟩,⟨Z2737,(R Z6876 u68 68),Z2737,Z2737⟩⟩,⟨⟨(R Z294 u78 78),(R Z4855 u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1211 24),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z6328 u80 80),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2998 u124 124),Z7261,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),(R Z5002 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1393,Z5515,Z1393,Z1393⟩,⟨(R u45 Z2299 45),Z6554,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3355,Z7522,Z3355,Z3355⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,(R (R Z5713 u100 100) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R Z6745 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,Z7844,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4735 u20 20),Z88,Z88⟩,⟨(R u29 Z1056 29),(R Z5248 u100 100),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1826 44),Z6102,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2785,Z7004,Z2785,Z2785⟩⟩,⟨⟨Z325,(R (R Z4910 u14 14) u78 78),Z325,Z325⟩,⟨(R u93 Z1293 93),(R Z5406 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨(R u60 Z3056 60),Z7383,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z538,Z5036,Z538,Z538⟩,⟨Z1414,(R (R Z5547 u100 100) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6594,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R Z7622 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z782,(R (R (R Z5123 u14 14) u78 78) u120 120),Z782,Z782⟩,⟨(R u29 Z1556 29),(R (R Z5792 u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R Z6775 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1120,Z5305,Z1120,Z1120⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨Z2841,Z7124,Z2841,Z2841⟩⟩,⟨⟨Z355,Z4935,Z355,Z355⟩,⟨Z1344,(R Z5444 u100 100),Z1344,Z1344⟩,⟨Z2207,Z6428,Z2207,Z2207⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7439 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z560,(R (R Z5067 u14 14) u78 78),Z560,Z560⟩,⟨Z1447,Z5593,Z1447,Z1447⟩,⟨(R u109 Z2363 109),Z6678,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3501,Z7736,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5143 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 Z1611 24),(R Z5956 u68 68),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2590 49),(R Z6801 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R (R Z5170 u14 14) u78 78) u103 103),Z936,Z936⟩,⟨Z1729,(R Z6014 u68 68),Z1729,Z1729⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6851 u68 68),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z263,(R Z4809 u120 120),Z263,Z263⟩,⟨Z1193,(R Z5345 u20 20),Z1193,Z1193⟩,⟨Z1994,Z6274,Z1994,Z1994⟩,⟨Z2965,(R Z7188 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z455,(R Z4971 u103 103),Z455,Z455⟩,⟨Z1374,(R (R Z5484 u103 103) u120 120),Z1374,Z1374⟩,⟨(R u44 Z2249 44),Z6522,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3317,(R Z7477 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z5091 u14 14) u78 78),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1488 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z6722 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3596,Z7792,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,(R Z5203 u20 20),Z1017,Z1017⟩,⟨Z1772,Z6062,Z1772,Z1772⟩,⟨Z2754,(R (R Z6882 u64 64) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),(R Z4872 u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1221 24),(R (R (R Z5378 u20 20) u100 100) u120 120),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u109 Z2110 109),(R Z6336 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),Z7287,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z511 u78 78),Z5007,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1400,Z5525,Z1400,Z1400⟩,⟨(R (R u45 Z2312 45) u61 61),Z6562,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3366,Z7534,Z3366,Z3366⟩⟩,⟨⟨Z724,(R (R Z5109 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1505 29),(R (R Z5728 u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R Z6754 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3672,Z7849,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4741 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5263,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1833 44),Z6130,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 Z2795 63),(R Z7033 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z332,(R (R Z4914 u14 14) u78 78),Z332,Z332⟩,⟨Z1321,Z5419,Z1321,Z1321⟩,⟨Z2182,Z6382,Z2182,Z2182⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7401 u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z543,Z5045,Z543,Z543⟩,⟨(R u60 Z1420 60),(R Z5555 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,⟨Z3465,(R Z7629 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z786,(R (R Z5129 u14 14) u78 78),Z786,Z786⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5807 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2554 113),(R (R Z6780 u68 68) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1139,(R (R Z5317 u20 20) u100 100),Z1139,Z1139⟩,⟨(R Z1948 u40 40),Z6196,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7131,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u24 Z361 24),(R Z4941 u20 20),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1348,(R Z5450 u120 120),Z1348,Z1348⟩,⟨Z2230,Z6436,Z2230,Z2230⟩,⟨Z3205,(R (R Z7443 u64 64) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z564,(R (R (R Z5073 u14 14) u20 20) u78 78),Z564,Z564⟩,⟨Z1456,(R Z5610 u100 100),Z1456,Z1456⟩,⟨(R u45 Z2386 45),Z6684,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,Z7754,Z3528,Z3528⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1645,(R Z5966 u68 68),Z1645,Z1645⟩,⟨(R u113 Z2604 113),(R Z6809 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4123 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R (R Z5176 u14 14) u78 78),Z967,Z967⟩,⟨Z1737,(R Z6022 u68 68),Z1737,Z1737⟩,⟨(R u49 Z2682 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4818 u103 103),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1198 u88 88),(R Z5357 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u40 40),(R Z6294 u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2989,(R Z7193 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z488,Z4979,Z488,Z488⟩,⟨Z1382,Z5494,Z1382,Z1382⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6530 u64 64),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3333,(R Z7481 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5095 u14 14) u78 78),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1492 93),Z5674,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z6729 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,Z7835,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4316,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1036 u68 68) u88 88),Z5217,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1811,Z6078,Z1811,Z1811⟩,⟨Z2777,(R Z6941 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z309,(R Z4894 u120 120),Z309,Z309⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5388 u20 20),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u109 Z2122 109),(R Z6342 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7303 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z522,(R Z5015 u100 100),Z522,Z522⟩,⟨Z1406,(R Z5532 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6578,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3378,(R Z7563 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z748,(R (R Z5115 u14 14) u78 78),Z748,Z748⟩,⟨(R u93 Z1528 93),(R Z5748 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R Z6760 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4751 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z5273 u100 100) u120 120),Z1095,Z1095⟩,⟨(R u45 Z1873 45),Z6148,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2807 63),(R Z7078 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z347,(R (R Z4919 u14 14) u78 78),Z347,Z347⟩,⟨Z1328,Z5426,Z1328,Z1328⟩,⟨(R Z2186 u108 108),Z6394,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7410 u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z547,(R (R Z5059 u14 14) u78 78),Z547,Z547⟩,⟨(R u60 Z1429 60),(R (R Z5562 u103 103) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z6662,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3471,Z7721,Z3471,Z3471⟩⟩,⟨⟨Z796,(R (R Z5133 u14 14) u78 78),Z796,Z796⟩,⟨(R u93 Z1580 93),(R (R Z5824 u103 103) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R (R Z6787 u68 68) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3773⟩⟩,⟨⟨⟨Z194,(R Z4774 u100 100),Z194,Z194⟩,⟨(R Z1144 u88 88),(R Z5322 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1954 104),Z6214,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2927 113),Z7160,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4947 u20 20),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1354,Z5458,Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z6444,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7449 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5077 u14 14) u20 20) u78 78),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1464 u124 124),(R Z5621 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6693,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3550,Z7761,Z3550,Z3550⟩⟩,⟨⟨Z920,(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),Z920,Z920⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5976 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z6829 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R (R Z5160 u14 14) u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5992 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R Z6842 u68 68),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),(R Z4788 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1149 24),(R (R Z5332 u20 20) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u104 Z1963 104),Z6238,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2942,Z7165,Z2942,Z2942⟩⟩,⟨⟨Z429,Z4960,Z429,Z429⟩,⟨Z1359,(R Z5471 u100 100),Z1359,Z1359⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨Z3306,(R Z7456 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z5082 u14 14) u20 20) u78 78),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1473 29),(R Z5639 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z6708 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3574,Z7785,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4143 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R (R Z5185 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1760 u100 100),Z6034,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2719 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,(R Z4851 u103 103),Z286,Z286⟩,⟨(R u24 Z1205 24),(R Z5368 u20 20),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z6314 u80 80),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2994 u124 124),(R (R Z7201 u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z501,(R Z4994 u103 103),Z501,Z501⟩,⟨Z1389,(R Z5511 u100 100),Z1389,Z1389⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6548,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3351,(R Z7486 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z618,(R (R Z5102 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1497 93),(R Z5694 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z6742 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R Z7841 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1041 u68 68) u88 88),Z5230,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u44 Z1820 44),Z6090,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2782 u120 120),Z6986,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z321,(R (R Z4907 u14 14) u78 78),Z321,Z321⟩,⟨(R u93 Z1286 93),(R Z5401 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),Z6358,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3051 u127 127),Z7349,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z533,(R Z5030 u103 103),Z533,Z533⟩,⟨Z1411,(R (R Z5543 u100 100) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,Z7599,Z3413,Z3413⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5120 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,(R Z5774 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R Z6770 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4756 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1108 24),(R Z5290 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1917 109),Z6162,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7097,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4928,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1337,(R Z5439 u120 120),Z1337,Z1337⟩,⟨(R u44 Z2198 44),Z6414,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7434 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z556,(R (R Z5064 u14 14) u78 78),Z556,Z556⟩,⟨Z1442,Z5579,Z1442,Z1442⟩,⟨(R u109 Z2358 109),(R Z6672 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,Z7730,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5853 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R (R (R Z5166 u14 14) u78 78) u103 103),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6008 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6846 u68 68),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4801,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R (R Z5336 u20 20) u120 120),Z1167,Z1167⟩,⟨Z1975,Z6258,Z1975,Z1975⟩,⟨(R u60 Z2958 60),(R Z7173 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4966,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R Z5477 u120 120),Z1368,Z1368⟩,⟨(R u44 Z2246 44),Z6514,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7474 u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5088 u14 14) u78 78),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1485 93),Z5658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2469 104),(R Z6715 u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3589,Z7789,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R Z5197 u20 20),Z985,Z985⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨Z2748,(R (R Z6877 u64 64) u68 68),Z2748,Z2748⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4860 u100 100) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1215 24),(R (R Z5375 u20 20) u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2083,(R Z6330 u80 80),Z2083,Z2083⟩,⟨Z2999,Z7278,Z2999,Z2999⟩⟩,⟨⟨(R Z508 u78 78),Z5003,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1394,Z5516,Z1394,Z1394⟩,⟨(R u45 Z2301 45),Z6556,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z7526,Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5106 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5719,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R Z6748 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R Z7845 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4736,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R Z5254 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),Z6106,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2786 u120 120),Z7024,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z328,(R (R (R Z4911 u14 14) u78 78) u100 100),Z328,Z328⟩,⟨Z1304,(R (R Z5408 u20 20) u120 120),Z1304,Z1304⟩,⟨Z2172,Z6368,Z2172,Z2172⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7384,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z539,Z5037,Z539,Z539⟩,⟨Z1416,(R Z5549 u100 100),Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z6596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,Z7623,Z3460,Z3460⟩⟩,⟨⟨Z783,(R (R Z5125 u14 14) u78 78),Z783,Z783⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5794 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2551 113),(R Z6776 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4761 u14 14) u78 78),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1128,(R Z5308 u120 120),Z1128,Z1128⟩,⟨(R Z1945 u40 40),Z6182,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u24 Z2844 24),Z7125,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4938 u20 20),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1345,Z5445,Z1345,Z1345⟩,⟨Z2209,Z6430,Z2209,Z2209⟩,⟨(R Z3183 u61 61),(R Z7440 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z561,(R (R Z5068 u14 14) u78 78),Z561,Z561⟩,⟨Z1450,(R Z5594 u120 120),Z1450,Z1450⟩,⟨Z2382,Z6680,Z2382,Z2382⟩,⟨Z3503,Z7737,Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1623 24),(R Z5958 u68 68),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2591 49),(R Z6803 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z957 u20 20),(R (R Z5172 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1734,(R Z6016 u68 68),Z1734,Z1734⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6852 u68 68),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z4811,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1195 u88 88),(R Z5347 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1995,Z6278,Z1995,Z1995⟩,⟨Z2978,(R Z7189 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z459,Z4973,Z459,Z459⟩,⟨Z1376,(R Z5486 u103 103),Z1376,Z1376⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6524,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3318,(R (R Z7478 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u44 Z584 44),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1489 93),(R Z5666 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z6725 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3613,(R Z7793 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4265 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,(R (R Z5204 u20 20) u120 120),Z1019,Z1019⟩,⟨Z1788,Z6064,Z1788,Z1788⟩,⟨Z2757,(R (R Z6883 u64 64) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R Z299 u78 78),Z4874,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z5380 u20 20) u100 100),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u109 Z2115 109),(R Z6338 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3018 63),Z7288,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z512,(R Z5008 u120 120),Z512,Z512⟩,⟨Z1401,Z5526,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z6564,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z7535,Z3372,Z3372⟩⟩,⟨⟨Z729,(R (R Z5110 u14 14) u78 78),Z729,Z729⟩,⟨(R u29 Z1507 29),(R Z5739 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R Z6755 u68 68),Z2522,Z2522⟩,⟨Z3675,(R Z7851 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4743 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R Z5264 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z6132,Z1834,Z1834⟩,⟨(R u63 Z2796 63),Z7058,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z334,(R (R Z4915 u14 14) u78 78),Z334,Z334⟩,⟨Z1322,(R Z5421 u100 100),Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z6386,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3067 60),(R Z7406 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z544,(R Z5052 u120 120),Z544,Z544⟩,⟨(R u60 Z1423 60),(R Z5559 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2330 45),Z6656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,Z7688,Z3467,Z3467⟩⟩,⟨⟨Z787,(R (R (R Z5130 u14 14) u78 78) u103 103),Z787,Z787⟩,⟨(R u29 Z1567 29),Z5809,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R (R Z6782 u68 68) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3764⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4766 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1140,(R Z5318 u20 20),Z1140,Z1140⟩,⟨(R Z1950 u40 40),Z6198,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2893,Z7132,Z2893,Z2893⟩⟩,⟨⟨Z364,(R (R Z4942 u20 20) u100 100),Z364,Z364⟩,⟨Z1349,Z5452,Z1349,Z1349⟩,⟨Z2231,Z6438,Z2231,Z2231⟩,⟨Z3207,(R Z7444 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z565,(R (R (R Z5074 u14 14) u20 20) u78 78),Z565,Z565⟩,⟨(R Z1461 u124 124),(R Z5612 u100 100),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2393 45),(R Z6688 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3545,Z7755,Z3545,Z3545⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z5150 u14 14) u78 78) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5970 u68 68) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R Z6813 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4126 u14 14) u20 20) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,(R (R Z5178 u14 14) u78 78),Z968,Z968⟩,⟨Z1755,(R Z6024 u68 68),Z1755,Z1755⟩,⟨(R Z2705 u61 61),(R Z6869 u68 68),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4822 u120 120),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1199 u88 88),(R Z5358 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2000 u40 40),(R Z6298 u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2990,(R Z7197 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z489,Z4980,Z489,Z489⟩,⟨Z1383,(R Z5495 u120 120),Z1383,Z1383⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6532 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3335,(R (R Z7482 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5096 u14 14) u78 78),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R Z5676 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z6733 u68 68) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R Z7836 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4319,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),(R Z5218 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6080,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2778,(R Z6943 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z310,(R Z4899 u120 120),Z310,Z310⟩,⟨(R u29 Z1255 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R Z6344 u80 80),Z2133,Z2133⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7305 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z524,(R Z5016 u100 100),Z524,Z524⟩,⟨Z1407,(R Z5534 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,Z7588,Z3382,Z3382⟩⟩,⟨⟨Z750,(R (R Z5116 u14 14) u78 78),Z750,Z750⟩,⟨(R u93 Z1530 93),(R (R Z5757 u100 100) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R (R Z6763 u64 64) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4752 u14 14) u20 20) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),(R Z5281 u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1879 45),Z6150,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2810,(R Z7079 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z348 u103 103),(R Z4921 u20 20),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,(R Z5427 u120 120),Z1329,Z1329⟩,⟨Z2187,(R Z6398 u64 64),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7413 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z548,(R (R Z5060 u14 14) u78 78),Z548,Z548⟩,⟨(R u60 Z1432 60),Z5566,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2335 45),Z6664,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3472,Z7724,Z3472,Z3472⟩⟩,⟨⟨Z797,(R (R (R Z5134 u14 14) u78 78) u120 120),Z797,Z797⟩,⟨(R u93 Z1581 93),(R (R Z5828 u103 103) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,(R (R Z6788 u68 68) u80 80),Z2575,Z2575⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4776 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),(R (R Z5323 u20 20) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z6217,Z1956,Z1956⟩,⟨(R u113 Z2928 113),Z7161,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4948 u20 20) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1355,(R Z5460 u120 120),Z1355,Z1355⟩,⟨(R Z2237 u108 108),(R Z6446 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7450 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z570,(R (R (R (R Z5078 u14 14) u20 20) u78 78) u100 100),Z570,Z570⟩,⟨(R Z1465 u124 124),(R (R Z5628 u103 103) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2397 45),Z6694,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3555,(R Z7762 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z921,(R (R (R Z5155 u14 14) u78 78) u100 100),Z921,Z921⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5978 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z6830 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,(R (R (R Z5161 u14 14) u78 78) u120 120),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5994 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2633 60),(R Z6843 u68 68),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4789 u20 20) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1154 24),(R Z5333 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1966 104),Z6242,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2946,Z7167,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4961,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z5473 u103 103),Z1360,Z1360⟩,⟨(R u44 Z2243 44),Z6500,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7457 u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z576,(R (R (R Z5083 u14 14) u20 20) u78 78),Z576,Z576⟩,⟨(R u29 Z1477 29),Z5645,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z6710 u64 64),Z2435,Z2435⟩,⟨Z3575,(R Z7786 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4150 u14 14) u78 78) u100 100),Z35,Z35⟩,⟨Z981,(R (R (R Z5188 u14 14) u78 78) u120 120),Z981,Z981⟩,⟨(R Z1761 u100 100),Z6038,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2731,(R Z6874 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z289,Z4852,Z289,Z289⟩,⟨(R u24 Z1209 24),(R (R Z5369 u20 20) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z6316 u80 80),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z2995 u124 124),Z7211,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z505,Z4996,Z505,Z505⟩,⟨Z1390,(R Z5513 u103 103),Z1390,Z1390⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6550,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3352,(R (R Z7487 u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5103 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5698 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R Z6743 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R Z7842 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4733 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R Z5231 u120 120),Z1042,Z1042⟩,⟨Z1821,Z6094,Z1821,Z1821⟩,⟨(R Z2783 u120 120),Z6989,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z323,(R (R Z4908 u14 14) u78 78),Z323,Z323⟩,⟨(R u93 Z1287 93),(R Z5403 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6362,Z2156,Z2156⟩,⟨(R u60 Z3054 60),Z7351,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z534,(R (R Z5032 u103 103) u120 120),Z534,Z534⟩,⟨Z1412,(R Z5545 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6590,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,Z7601,Z3417,Z3417⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5121 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5775 u100 100) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R Z6773 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4757 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),(R Z5299 u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),Z6170,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7106 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z353,(R Z4929 u103 103),Z353,Z353⟩,⟨Z1342,Z5441,Z1342,Z1342⟩,⟨(R u44 Z2199 44),Z6416,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7435 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z5065 u14 14) u78 78) u103 103),Z557,Z557⟩,⟨Z1444,(R Z5582 u120 120),Z1444,Z1444⟩,⟨(R u109 Z2360 109),Z6674,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,(R Z7732 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5141 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u127 127),(R Z5864 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2588 49),(R Z6796 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R (R (R Z5167 u14 14) u78 78) u103 103),Z933,Z933⟩,⟨Z1712,(R Z6010 u68 68),Z1712,Z1712⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6847 u64 64) u68 68),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z244,Z4802,Z244,Z244⟩,⟨Z1187,(R Z5341 u20 20),Z1187,Z1187⟩,⟨Z1989,Z6270,Z1989,Z1989⟩,⟨(R u60 Z2959 60),Z7183,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4968,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5479,Z1369,Z1369⟩,⟨(R u44 Z2247 44),Z6518,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7475 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5089 u14 14) u78 78),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1486 93),(R Z5659 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2475 104),(R (R Z6716 u68 68) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3591,(R Z7790 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4167 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R Z5198 u20 20) u100 100),Z986,Z986⟩,⟨Z1770,Z6052,Z1770,Z1770⟩,⟨Z2749,(R Z6879 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z296,(R (R Z4864 u100 100) u120 120),Z296,Z296⟩,⟨(R u24 Z1216 24),(R (R Z5376 u20 20) u100 100),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2084 45),(R Z6333 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7279,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z509,(R Z5004 u103 103),Z509,Z509⟩,⟨Z1395,(R Z5517 u120 120),Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z6558,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,Z7528,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5721 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R (R Z6749 u68 68) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,Z7846,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R Z5258 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6114,Z1828,Z1828⟩,⟨Z2787,(R Z7026 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z329,(R (R Z4912 u14 14) u78 78),Z329,Z329⟩,⟨Z1307,(R (R Z5413 u20 20) u120 120),Z1307,Z1307⟩,⟨Z2179,Z6378,Z2179,Z2179⟩,⟨(R u60 Z3061 60),(R Z7387 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z541,Z5040,Z541,Z541⟩,⟨(R u60 Z1417 60),(R Z5551 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R Z6598 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,Z7625,Z3463,Z3463⟩⟩,⟨⟨Z784,(R (R Z5127 u14 14) u78 78),Z784,Z784⟩,⟨(R u29 Z1564 29),(R Z5798 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩,⟨⟨⟨Z159,(R (R Z4762 u14 14) u78 78),Z159,Z159⟩,⟨Z1131,(R Z5313 u20 20),Z1131,Z1131⟩,⟨(R Z1946 u40 40),Z6190,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u24 Z2847 24),Z7126,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z358,(R Z4939 u20 20),Z358,Z358⟩,⟨Z1346,Z5448,Z1346,Z1346⟩,⟨Z2215,Z6432,Z2215,Z2215⟩,⟨Z3195,(R Z7441 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z562,(R (R (R Z5069 u14 14) u78 78) u120 120),Z562,Z562⟩,⟨Z1451,Z5603,Z1451,Z1451⟩,⟨(R u45 Z2384 45),Z6681,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3505,Z7738,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5146 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1629 u64 64),(R Z5960 u68 68),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z959 u20 20),(R (R Z5173 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R Z6018 u68 68),Z1735,Z1735⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z6853 u68 68),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z269 u14 14),Z4815,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1196 u88 88),(R Z5350 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,Z6282,Z1996,Z1996⟩,⟨Z2979,(R Z7191 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z475,(R Z4975 u120 120),Z475,Z475⟩,⟨Z1377,(R Z5490 u120 120),Z1377,Z1377⟩,⟨(R u44 Z2251 44),Z6525,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3319,(R Z7479 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5093 u14 14) u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1490 93),(R Z5667 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R Z6726 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3614,(R Z7796 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4274 u20 20) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,(R Z5206 u20 20),Z1024,Z1024⟩,⟨Z1789,Z6066,Z1789,Z1789⟩,⟨Z2768,(R Z6886 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z300,(R Z4878 u103 103),Z300,Z300⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z5384 u20 20),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u109 Z2116 109),(R Z6340 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,(R Z7301 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z518,Z5010,Z518,Z518⟩,⟨Z1402,Z5527,Z1402,Z1402⟩,⟨(R u109 Z2314 109),(R Z6566 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z7556 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z746,(R (R (R Z5111 u14 14) u78 78) u120 120),Z746,Z746⟩,⟨(R u29 Z1509 29),Z5741,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R Z6758 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3677,(R Z7852 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4744,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1838 44),Z6134,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2797,(R Z7069 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z340,(R (R Z4916 u14 14) u78 78),Z340,Z340⟩,⟨Z1323,Z5424,Z1323,Z1323⟩,⟨(R Z2184 u108 108),Z6388,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7407 u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z545,(R (R (R Z5057 u14 14) u20 20) u78 78),Z545,Z545⟩,⟨Z1425,(R Z5560 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2331 45),Z6658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3469,Z7719,Z3469,Z3469⟩⟩,⟨⟨Z794,(R (R Z5131 u14 14) u78 78),Z794,Z794⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5812 u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2556 113),(R (R Z6783 u68 68) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3765⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4772,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1142 u88 88),(R (R Z5319 u20 20) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1951 104),Z6210,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2895 49),Z7133,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4944 u20 20) u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1350,Z5455,Z1350,Z1350⟩,⟨Z2232,Z6440,Z2232,Z2232⟩,⟨Z3208,(R Z7447 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z566,(R (R (R Z5075 u14 14) u20 20) u78 78),Z566,Z566⟩,⟨(R Z1462 u124 124),(R (R Z5613 u100 100) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6690,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3546,(R Z7758 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5151 u14 14) u78 78) u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z5972 u68 68) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2612 113),(R Z6814 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5179 u14 14) u78 78) u120 120),Z969,Z969⟩,⟨Z1756,(R (R Z6026 u64 64) u68 68),Z1756,Z1756⟩,⟨(R u113 Z2708 113),(R Z6870 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4838,Z276,Z276⟩,⟨Z1200,(R (R Z5359 u20 20) u120 120),Z1200,Z1200⟩,⟨(R Z2001 u40 40),(R Z6306 u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2991,(R Z7198 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z495,Z4986,Z495,Z495⟩,⟨Z1384,(R Z5499 u120 120),Z1384,Z1384⟩,⟨(R u44 Z2257 44),Z6534,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3337,(R Z7483 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5097 u14 14) u78 78),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1494 93),(R Z5681 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z6734 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,Z7838,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4336,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1038 u68 68) u88 88),Z5220,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6082,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2779,(R Z6944 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z316,(R (R Z4904 u14 14) u78 78),Z316,Z316⟩,⟨(R u29 Z1267 29),(R (R (R Z5393 u20 20) u103 103) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,(R (R Z6346 u64 64) u80 80),Z2136,Z2136⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7306 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z525,(R (R Z5017 u100 100) u120 120),Z525,Z525⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6582,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,Z7591,Z3385,Z3385⟩⟩,⟨⟨Z768,(R (R (R Z5117 u14 14) u78 78) u100 100),Z768,Z768⟩,⟨(R u93 Z1531 93),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R (R Z6764 u68 68) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4753 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,Z5283,Z1102,Z1102⟩,⟨(R u45 Z1886 45),Z6154,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7080 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z4923,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,(R Z5433 u100 100),Z1330,Z1330⟩,⟨(R Z2188 u108 108),(R Z6400 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7419 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R (R Z5061 u14 14) u78 78),Z550,Z550⟩,⟨(R Z1434 u20 20),(R Z5568 u120 120),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2337 45),Z6666,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,Z7725,Z3488,Z3488⟩⟩,⟨⟨(R Z798 u14 14),(R (R Z5136 u14 14) u78 78),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u93 Z1582 93),(R (R Z5833 u103 103) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),(R (R Z6789 u68 68) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4779,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1146,(R Z5325 u20 20),Z1146,Z1146⟩,⟨Z1957,Z6218,Z1957,Z1957⟩,⟨(R u113 Z2933 113),(R Z7162 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4952,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1356,(R (R Z5465 u100 100) u103 103),Z1356,Z1356⟩,⟨(R Z2238 u108 108),(R Z6448 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7451 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z571,(R (R (R Z5079 u14 14) u20 20) u78 78),Z571,Z571⟩,⟨(R u29 Z1468 29),Z5633,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6696,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3563,(R Z7765 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z922,(R (R (R Z5157 u14 14) u78 78) u103 103),Z922,Z922⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5980 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z6834 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z930,(R (R Z5163 u14 14) u78 78),Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),(R Z6844 u68 68),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4795 u20 20) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1155 24),(R Z5334 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1967,Z6254,Z1967,Z1967⟩,⟨(R u60 Z2949 60),(R Z7169 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4962 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z5474,Z1362,Z1362⟩,⟨(R u44 Z2244 44),Z6510,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7459 u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z578 44),(R (R (R (R Z5084 u14 14) u20 20) u78 78) u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5648 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 Z2448 44),(R Z6712 u64 64),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3579,Z7787,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4151 u14 14) u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R Z5193 u20 20),Z983,Z983⟩,⟨(R Z1762 u100 100),(R Z6042 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2734,(R Z6875 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4854,Z292,Z292⟩,⟨(R u24 Z1210 24),(R (R Z5373 u20 20) u100 100),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6326 u80 80),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R Z2996 u124 124),Z7223,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4998 u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1392,Z5514,Z1392,Z1392⟩,⟨(R u45 Z2297 45),Z6552,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,(R (R Z7488 u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5104 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R Z6744 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,Z7843,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4734,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u29 Z1044 29),(R Z5243 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z6098 u64 64),Z1822,Z1822⟩,⟨(R Z2784 u120 120),Z6995,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z324,(R (R Z4909 u14 14) u78 78),Z324,Z324⟩,⟨(R u93 Z1292 93),(R (R Z5404 u20 20) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7369 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z536,(R Z5034 u103 103),Z536,Z536⟩,⟨Z1413,(R Z5546 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6592,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,Z7618,Z3422,Z3422⟩⟩,⟨⟨Z776,(R (R Z5122 u14 14) u78 78),Z776,Z776⟩,⟨(R u29 Z1555 29),(R (R Z5784 u100 100) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R Z6774 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,(R Z5303 u120 120),Z1114,Z1114⟩,⟨Z1924,(R Z6174 u80 80),Z1924,Z1924⟩,⟨(R (R Z2839 u103 103) u127 127),Z7122,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z354,(R Z4933 u120 120),Z354,Z354⟩,⟨Z1343,Z5443,Z1343,Z1343⟩,⟨Z2204,Z6426,Z2204,Z2204⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7438 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z559,(R (R Z5066 u14 14) u78 78),Z559,Z559⟩,⟨Z1445,Z5587,Z1445,Z1445⟩,⟨(R u109 Z2361 109),Z6676,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,Z7735,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5142 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5954 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R Z6797 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z934,Z934⟩,⟨Z1723,(R Z6012 u68 68),Z1723,Z1723⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6850 u68 68),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z247,Z4804,Z247,Z247⟩,⟨Z1192,(R (R Z5342 u20 20) u100 100),Z1192,Z1192⟩,⟨Z1990,Z6272,Z1990,Z1990⟩,⟨(R u60 Z2962 60),(R Z7187 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4969 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z5483 u103 103),Z1370,Z1370⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6520,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7476 u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z582,(R (R Z5090 u14 14) u78 78),Z582,Z582⟩,⟨(R u93 Z1487 93),Z5661,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6720 u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3594,Z7791,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z5200 u20 20) u103 103),Z988,Z988⟩,⟨Z1771,Z6058,Z1771,Z1771⟩,⟨Z2750,(R (R Z6880 u64 64) u68 68),Z2750,Z2750⟩⟩,⟨⟨(R Z297 u78 78),(R Z4866 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1217 24),(R (R Z5377 u20 20) u100 100),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u45 Z2090 45),(R Z6334 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7285,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z510 u78 78),Z5006,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1396,(R Z5524 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2306 45),Z6560,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3363,(R Z7530 u64 64),Z3363,Z3363⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5108 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5726 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R Z6753 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R Z7848 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4740,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5259,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),Z6118,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 Z2792 63),Z7029,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z331,(R (R (R Z4913 u14 14) u78 78) u103 103),Z331,Z331⟩,⟨Z1309,Z5418,Z1309,Z1309⟩,⟨Z2180,Z6380,Z2180,Z2180⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7390,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z542,(R Z5043 u120 120),Z542,Z542⟩,⟨Z1419,Z5552,Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R Z6600 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,Z7628,Z3464,Z3464⟩⟩,⟨⟨Z785,(R (R (R Z5128 u14 14) u78 78) u100 100),Z785,Z785⟩,⟨(R u29 Z1565 29),(R Z5803 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R (R Z6779 u68 68) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4763 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1138,(R Z5316 u20 20),Z1138,Z1138⟩,⟨(R Z1947 u40 40),Z6194,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u24 Z2853 24),Z7128,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4940 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1347,Z5449,Z1347,Z1347⟩,⟨Z2229,Z6434,Z2229,Z2229⟩,⟨Z3197,(R Z7442 u80 80),Z3197,Z3197⟩⟩,⟨⟨Z563,(R (R Z5071 u14 14) u78 78),Z563,Z563⟩,⟨Z1453,(R (R Z5609 u100 100) u103 103),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6682,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3506,(R Z7740 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z883,(R (R (R Z5148 u14 14) u78 78) u100 100),Z883,Z883⟩,⟨Z1639,(R Z5962 u68 68),Z1639,Z1639⟩,⟨(R u113 Z2603 113),(R Z6808 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4049 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z960 u20 20),(R (R (R Z5174 u14 14) u78 78) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R Z6020 u68 68),Z1736,Z1736⟩,⟨Z2681,(R Z6854 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z270,(R Z4816 u100 100),Z270,Z270⟩,⟨(R Z1197 u88 88),(R (R Z5353 u20 20) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u40 40),(R Z6292 u64 64),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2982,(R Z7192 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z483,Z4977,Z483,Z483⟩,⟨Z1380,Z5492,Z1380,Z1380⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6528,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3320,(R Z7480 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z594,(R (R (R Z5094 u14 14) u78 78) u103 103),Z594,Z594⟩,⟨(R u93 Z1491 93),(R (R Z5668 u100 100) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z6728 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,Z7834,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z5213,Z1030,Z1030⟩,⟨Z1791,Z6068,Z1791,Z1791⟩,⟨Z2769,(R Z6932 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z308,(R (R Z4879 u103 103) u120 120),Z308,Z308⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z5385 u20 20),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u109 Z2121 109),(R Z6341 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,(R Z7302 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z519,(R Z5014 u100 100),Z519,Z519⟩,⟨Z1404,(R Z5528 u120 120),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R Z6568 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7559,Z3375,Z3375⟩⟩,⟨⟨Z747,(R (R Z5113 u14 14) u78 78),Z747,Z747⟩,⟨(R u93 Z1527 93),(R Z5743 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R Z6759 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4747 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,(R Z5271 u100 100),Z1091,Z1091⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R u63 Z2805 63),(R Z7072 u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,(R (R (R Z4917 u14 14) u78 78) u120 120),Z343,Z343⟩,⟨Z1327,Z5425,Z1327,Z1327⟩,⟨(R Z2185 u108 108),Z6390,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7409 u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z546,(R (R Z5058 u14 14) u78 78),Z546,Z546⟩,⟨(R u60 Z1426 60),(R Z5561 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6660,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3470,Z7720,Z3470,Z3470⟩⟩,⟨⟨Z795,(R (R Z5132 u14 14) u78 78),Z795,Z795⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5819 u103 103) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2557 113),(R (R Z6784 u68 68) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3767⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4773,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1143 u88 88),(R Z5321 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1953 104),Z6212,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2921 113),Z7159,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4946 u20 20),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1353,Z5457,Z1353,Z1353⟩,⟨Z2235,Z6442,Z2235,Z2235⟩,⟨Z3209,(R Z7448 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z567,(R (R (R Z5076 u14 14) u20 20) u78 78),Z567,Z567⟩,⟨(R Z1463 u124 124),(R Z5615 u100 100),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2395 45),Z6692,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3547,Z7759,Z3547,Z3547⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5152 u14 14) u78 78) u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5974 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2613 113),(R Z6815 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4132 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R Z5181 u14 14) u78 78),Z971,Z971⟩,⟨Z1758,(R (R Z6028 u64 64) u68 68),Z1758,Z1758⟩,⟨(R u113 Z2713 113),(R Z6871 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,(R Z4839 u100 100),Z277,Z277⟩,⟨(R u24 Z1203 24),(R Z5364 u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2002 u40 40),(R Z6308 u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,(R Z7199 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z499,Z4991,Z499,Z499⟩,⟨Z1385,Z5501,Z1385,Z1385⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6536,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3339,(R Z7484 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z5098 u14 14) u78 78) u120 120),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R (R Z5683 u103 103) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z6738 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7839 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1039 u68 68),(R Z5225 u100 100),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6086,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2780,(R (R Z6945 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z319,(R (R (R Z4905 u14 14) u20 20) u78 78),Z319,Z319⟩,⟨Z1278,(R (R Z5395 u20 20) u103 103),Z1278,Z1278⟩,⟨(R u44 Z2150 44),(R (R Z6348 u64 64) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3049 u124 124),Z7310,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z528,Z5027,Z528,Z528⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6584,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3386,Z7592,Z3386,Z3386⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5118 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5769 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R Z6765 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4754 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1106 24),(R Z5287 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z1905 109),Z6156,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7081 u64 64) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4926,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7420 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,(R (R Z5062 u14 14) u78 78),Z551,Z551⟩,⟨Z1440,(R Z5573 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2356 109),Z6668,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,Z7728,Z3489,Z3489⟩⟩,⟨⟨(R Z799 u14 14),(R (R (R Z5138 u14 14) u78 78) u100 100),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R u93 Z1590 93),Z5845,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R (R Z6790 u68 68) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3799⟩⟩,⟨⟨⟨Z218,(R Z4784 u20 20),Z218,Z218⟩,⟨(R Z1147 u88 88),(R Z5329 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z6220,Z1960,Z1960⟩,⟨(R u113 Z2934 113),Z7163,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,Z4955,Z406,Z406⟩,⟨Z1357,(R Z5467 u100 100),Z1357,Z1357⟩,⟨(R Z2239 u108 108),Z6494,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7452 u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u44 Z572 44),(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1469 29),(R Z5634 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),(R Z6698 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,Z7782,Z3564,Z3564⟩⟩,⟨⟨Z923,(R (R Z5158 u14 14) u78 78),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5986 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6835 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32764 ok32764)
