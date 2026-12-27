import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s13264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107763280150566) (lf 57349) (lf 57349)) (lf 581699) (lf 2105599) (lf 10603724830)) (node (lf 110511187370117) (lf 15101206729) (lf 3391821) (lf 1130485978969063432)) (node (lf 48929945346069) (lf 17114587351) (lf 819738699561877528) (lf 137999715860516)) (node (lf 7181033515) (lf 7315693645) (lf 116561319460940) (lf 82472767504396))) (node (node (node (lf 1335435) (lf 13154058308) (lf 1335435) (lf 1335435)) (lf 8412670170696942895236) (lf 3522833) (lf 622636)) (node (lf 9463480452) (lf 121510330671253) (lf 3195235) (lf 16845488142)) (node (lf 237595) (lf 942147) (lf 10469531676) (lf 1130537659237564472)) (node (lf 3825508373) (lf 1941713) (lf 954846689523597328) (lf 936825694213242892))) (node (node (node (lf 10000375941) (lf 16509747288) (lf 10000375941) (lf 10000375941)) (lf 40136939708425) (lf 3309861) (lf 17046683694)) (node (lf 1543675923) (lf 1108003719927611542) (lf 3342711) (lf 1130511268676403222)) (node (lf 157232243359758) (lf 7852630117) (lf 1144001175226966046) (lf 1130534362313244752)) (node (lf 9076653869361651925158) (lf 69826975031351) (lf 5100797968) (lf 17181032462))) (node (node (node (lf 10134560903) (lf 101162049798200) (lf 10134560903) (lf 10134560903)) (lf 114912455598217) (lf 3391803) (lf 13422395464)) (node (lf 47830836387863) (lf 1827037) (lf 3539327) (lf 16845946950)) (node (lf 125355399856260) (lf 16577847527) (lf 1597504) (lf 108860778528776)) (node (lf 2056381) (lf 16510779576) (lf 10201071640) (lf 91269531746326)))) (node (node (node (node (lf 548883) (lf 129753513033766) (lf 548883) (lf 548883)) (lf 1630403) (lf 3219847) (lf 117658348077086)) (node (lf 5033271307) (lf 16309215443) (lf 3293529) (lf 1130511267736879112)) (node (lf 31337759285257) (lf 193520556769360) (lf 89620398833688) (lf 1130504672680280102)) (node (lf 1351104630041640972) (lf 15906717924) (lf 14362894422) (lf 107761535320076))) (node (node (node (lf 7158066364012550996100) (lf 114362497499206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12027736542807803314182) (lf 3375389) (lf 15033172012)) (node (lf 25840603766799) (lf 1098999269653364884) (lf 3211625) (lf 1130494775867523092)) (node (lf 1302683) (lf 1876131) (lf 89620801224734) (lf 138001863344196)) (node (lf 1387139474911428628) (lf 16443662547) (lf 1008892084880637968) (lf 90169483231246))) (node (node (node (lf 13221798021) (lf 2097256) (lf 13221798021) (lf 13221798021)) (lf 48933166964745) (lf 3260711) (lf 1144014369366573110)) (node (lf 46731190542357) (lf 48934106603593) (lf 3375485) (lf 1130537656955863062)) (node (lf 999903581552459926) (lf 16443613413) (lf 1335340) (lf 138005219033176)) (node (lf 1515577) (lf 16577880279) (lf 622608) (lf 78072305614862))) (node (node (node (lf 11208417415) (lf 936857581124190278) (lf 11208417415) (lf 11208417415)) (lf 114362699776136) (lf 3375425) (lf 14362001484)) (node (lf 100615985504407) (lf 1827027) (lf 85766403489808) (lf 851995)) (node (lf 10847144907794593103878) (lf 15503777959) (lf 13423108168) (lf 17180983304)) (node (lf 2056363) (lf 2056435) (lf 10469343260) (lf 7305658333195195957270)))) (node (node (node (node (lf 1204357) (lf 17181229094) (lf 1204357) (lf 1204357)) (lf 46734412161093) (lf 3482023) (lf 116553870065708)) (node (lf 7453250302387237781643) (lf 64327403610133) (lf 3539291) (lf 137997836943368)) (node (lf 10330428896601853558792) (lf 141302345490641) (lf 963853888912908312) (lf 137999850209318)) (node (lf 61026049777679) (lf 1648378493627318318) (lf 17046986878) (lf 134149814779916))) (node (node (node (lf 2483101701) (lf 135253218738246) (lf 2483101701) (lf 2483101701)) (lf 1035945575462789314) (lf 3522845) (lf 524334)) (node (lf 10604372102) (lf 65426915254343) (lf 3195245) (lf 137998642249748)) (node (lf 156132597514252) (lf 1925283) (lf 86866519416862) (lf 138001997561926)) (node (lf 65424767508503) (lf 958549) (lf 360464) (lf 108861181181966))) (node (node (node (lf 2617319431) (lf 135256305746036) (lf 2617319431) (lf 2617319431)) (lf 48933166948361) (lf 3457325) (lf 1144024264971190336)) (node (lf 117108525703317) (lf 48934106505241) (lf 3473789) (lf 16845668388)) (node (lf 303139) (lf 1892455) (lf 376867) (lf 1130538762775740532)) (node (lf 4362543129) (lf 16577650871) (lf 14227767312) (lf 9932963860))) (node (node (lf 13745036271623) (lf 128656485138570) (lf 3506497) (lf 123159530176596)) (node (lf 118208171532435) (lf 2056395) (lf 548880) (lf 16375513115)) (node (lf 11208532105) (lf 1621353597059760200) (lf 954873085252239432) (lf 7674737322161552801800)) (node (lf 17114325175) (lf 25502318700) (lf 85767007764508) (lf 108862657576996)))) (node (node (node (node (lf 1204359) (lf 135252279214136) (lf 1204359) (lf 1204359)) (lf 117111478853765) (lf 3211529) (lf 524332)) (node (lf 42334217707533) (lf 12544308434414017740820) (lf 3490145) (lf 1130538755527983112)) (node (lf 101165338640532) (lf 140752589652176) (lf 711654507528044572) (lf 1130511270958104632)) (node (lf 417811) (lf 17248936145) (lf 1144030862041055299) (lf 882782498684698636))) (node (node (node (lf 4630814725) (lf 129756331606096) (lf 4630814725) (lf 4630814725)) (lf 1035945575395639430) (lf 3490079) (lf 116553870311470)) (node (lf 44531361882121) (lf 135804116066455) (lf 3162487) (lf 16845553686)) (node (lf 990895282651873428) (lf 7315726437) (lf 954849988058832926) (lf 1130538759688732742)) (node (lf 11437512781245968695318) (lf 2023543) (lf 123151745138704) (lf 129751902421006))) (node (node (node (lf 2617434119) (lf 882806687940509752) (lf 2617434119) (lf 2617434119)) (lf 57729796874249) (lf 3408183) (lf 14227767360)) (node (lf 954846693886673028) (lf 53332287234073) (lf 3383707) (lf 13154607172)) (node (lf 1400995) (lf 7047274535) (lf 10939367488) (lf 81372987424776)) (node (lf 417835) (lf 17249001657) (lf 1008922871206674448) (lf 882786896731209748))) (node (node (lf 9740205143286557491204) (lf 1712209) (lf 3162439) (lf 138005084799003)) (node (lf 7896026202252887867526) (lf 14832803997) (lf 123151745048592) (lf 2097403)) (node (lf 1351817) (lf 7449976939) (lf 622659) (lf 140746615881736)) (node (lf 21475369016) (lf 9445881521099734106302) (lf 116558702215196) (lf 134151425392676))))) (node (node (node (node (node (lf 155653) (lf 108862791794726) (lf 155653) (lf 155653)) (lf 614467) (lf 17249067233) (lf 10603823134)) (node (lf 13490135177) (lf 15034097864) (lf 3457357) (lf 1130493675550572552)) (node (lf 31337759301641) (lf 14967038111) (lf 83567380529176) (lf 1130534359360454692)) (node (lf 15771984011) (lf 7315693613) (lf 139646433067075) (lf 90169349013516))) (node (node (node (lf 1597579) (lf 13154189380) (lf 1597579) (lf 1597579)) (lf 1026937276495052932) (lf 3277079) (lf 123151745384492)) (node (lf 10470137994) (lf 134704470204565) (lf 3228003) (lf 9932333076)) (node (lf 253979) (lf 106994141370981130044981282) (lf 954848888547205148) (lf 1130538758749208632)) (node (lf 7852204069) (lf 2105553) (lf 85766202163216) (lf 76972793987084))) (node (node (node (lf 13221601413) (lf 2097240) (lf 13221601413) (lf 13221601413)) (lf 48933703852103) (lf 3326245) (lf 100060658925622)) (node (lf 10134659219) (lf 1108007568553853078) (lf 3449251) (lf 1130512368188047382)) (node (lf 122606218043535) (lf 7315693605) (lf 10939121708) (lf 16845176920)) (node (lf 9076653869361651925142) (lf 13798732086116386390102) (lf 524304) (lf 882783598196326414))) (node (node (node (lf 13355786375) (lf 7674737355146901635140) (lf 13355786375) (lf 13355786375)) (lf 114362699792580) (lf 3473723) (lf 1144024264971223112)) (node (lf 47832447000599) (lf 1810643) (lf 1335363) (lf 16846028880)) (node (lf 1368103) (lf 16040911047) (lf 116553870237760) (lf 114358336749576)) (node (lf 1564851) (lf 17181884600) (lf 10201169944) (lf 108861718052886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 130853024677926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1663171) (lf 3293443) (lf 123155906297886)) (node (lf 9597722763) (lf 1744981) (lf 3359067) (lf 1130512367248523272)) (node (lf 48929945329673) (lf 23623114840) (lf 10201096216) (lf 1130511269750145062)) (node (lf 1351139264859291684) (lf 1957999) (lf 15033720928) (lf 114358605185036))) (node (node (node (lf 1089541) (lf 13288276038) (lf 1089541) (lf 1089541)) (lf 98531217821732469624815622) (lf 3391773) (lf 100060658843694)) (node (lf 86871016292486) (lf 1098995421161226388) (lf 3309929) (lf 1130504671472320532)) (node (lf 1269899) (lf 1925351) (lf 86865915412510) (lf 138001863475268)) (node (lf 1499191) (lf 16577880275) (lf 86866519113744) (lf 91268994875406))) (node (node (node (lf 1105927) (lf 134156257230956) (lf 1105927) (lf 1105927)) (lf 57729259986953) (lf 3309863) (lf 116560447045686)) (node (lf 5704458261) (lf 48934106603545) (lf 3391869) (lf 1130538756467507222)) (node (lf 999903581552459918) (lf 16443547845) (lf 548908) (lf 138005084799080)) (node (lf 4362543159) (lf 17114783959) (lf 116553870311440) (lf 82473304375316))) (node (node (node (lf 13355901063) (lf 140750776631366) (lf 13355901063) (lf 13355901063)) (lf 1663051) (lf 3408193) (lf 15033172044)) (node (lf 118208171548823) (lf 2056415) (lf 4496654352) (lf 1269864)) (node (lf 10847144912192639614982) (lf 1108016365720617126) (lf 13422362691) (lf 7305658325498614562824)) (node (lf 2056347) (lf 2056427) (lf 1144000075715149852) (lf 91270471270436)))) (node (node (node (node (lf 1335429) (lf 108863999754296) (lf 1335429) (lf 1335429)) (lf 97926681079912863791333380) (lf 3514795) (lf 100059853537324)) (node (lf 1155085) (lf 64327135043605) (lf 3318163) (lf 1130533257969762312)) (node (lf 84122774184073) (lf 141302345474257) (lf 1143997876692082712) (lf 1130534359494672422)) (node (lf 1360112928808026126) (lf 17114718443) (lf 17046683715) (lf 135249326424076))) (node (node (node (lf 4630585349) (lf 17181491270) (lf 4630585349) (lf 4630585349)) (lf 963880284776317062) (lf 3359007) (lf 139646432968750)) (node (lf 9346855575561) (lf 48934106488855) (lf 3244399) (lf 1130537656821645332)) (node (lf 103914386137229) (lf 1990819) (lf 10940039198) (lf 138001997692998)) (node (lf 65424633258023) (lf 16443662549) (lf 123151745122320) (lf 114358739402766))) (node (node (node (lf 4764803079) (lf 17181868148) (lf 4764803079) (lf 4764803079)) (lf 57729259970569) (lf 3359023) (lf 622656)) (node (lf 117108525670533) (lf 53332287332425) (lf 3506557) (lf 16845684774)) (node (lf 319523) (lf 7449944167) (lf 1335342) (lf 76974940848136)) (node (lf 1515703) (lf 140204310192311) (lf 14362001424) (lf 134150351650836))) (node (node (lf 40133315338247) (lf 59928551661581) (lf 3522881) (lf 123159664394326)) (node (lf 118208171532423) (lf 9224371956932425629850) (lf 116553870237712) (lf 16375832692)) (node (lf 1515687) (lf 1621353597059760200) (lf 963880277192015939) (lf 1153030365385375752)) (node (lf 17114325151) (lf 25636626550) (lf 10469507100) (lf 114360215797796)))) (node (node (node (node (lf 1335431) (lf 17181376568) (lf 1335431) (lf 1335431)) (lf 1026937276696404162) (lf 3293449) (lf 139646432968748)) (node (lf 42334217805837) (lf 134704470319301) (lf 3514795) (lf 85221547114508)) (node (lf 828746454143238280) (lf 843877) (lf 89620667023388) (lf 1130512370469748792)) (node (lf 3825623077) (lf 2105583) (lf 1144030866671910996) (lf 882782499758440460))) (node (node (node (lf 9463472261) (lf 130855843250256) (lf 9463472261) (lf 9463472261)) (lf 1646665) (lf 3522847) (lf 14227767342)) (node (lf 1225023080250851340) (lf 1108007568553951430) (lf 3252619) (lf 1130493676490096662)) (node (lf 990895282651873420) (lf 7852597349) (lf 963859941058854942) (lf 140754334302278)) (node (lf 101717107859607) (lf 69826975260759) (lf 100059853537296) (lf 130851414065166))) (node (node (node (lf 4764917767) (lf 882806689014251576) (lf 4764917767) (lf 4764917767)) (lf 57730333745161) (lf 3424567) (lf 14362001472)) (node (lf 954848892909928580) (lf 12691760790363645214744) (lf 3408255) (lf 16845930564)) (node (lf 1466531) (lf 7986864231) (lf 5100822592) (lf 82472499068936)) (node (lf 172626681348122) (lf 17248985273) (lf 1144037459110920208) (lf 891794095985967124))) (node (node (lf 9740205143287027277830) (lf 44535388905489) (lf 3260743) (lf 138005219033115)) (node (lf 1253401) (lf 15101321431) (lf 702645109250031640) (lf 1130504672546062372)) (node (lf 1515657) (lf 9224444023324234301610) (lf 1597516) (lf 140746616012808)) (node (lf 2621505) (lf 9445881521099733975230) (lf 117658213859356) (lf 135250937036836))))) (node (node (node (node (node (lf 286727) (lf 114360350015526) (lf 286727) (lf 286727)) (lf 680003) (lf 2105569) (lf 1144001175227039774)) (node (lf 900803497552822404) (lf 5839167571) (lf 3424597) (lf 1130494775062216712)) (node (lf 48929945346057) (lf 17114587295) (lf 900803493190197272) (lf 1130537657895387172)) (node (lf 59926403964965) (lf 7315497005) (lf 14227767363) (lf 91268860657676))) (node (node (node (lf 1335443) (lf 135253084520516) (lf 1335443) (lf 1335443)) (lf 1630279) (lf 3326231) (lf 139646433067052)) (node (lf 10470137988) (lf 1098999269653364932) (lf 3309923) (lf 16845537300)) (node (lf 221203) (lf 1892581) (lf 963856087936163868) (lf 1130512371275055172)) (node (lf 7852204053) (lf 7986913395) (lf 10469212176) (lf 140746884317196))) (node (node (node (lf 11074183301) (lf 16375513192) (lf 11074183301) (lf 11074183301)) (lf 57729796874311) (lf 3162407) (lf 12214435894)) (node (lf 1220629) (lf 9076798001593970114710) (lf 3187075) (lf 137998776336406)) (node (lf 855771350710796430) (lf 7852564549) (lf 100066497314860) (lf 138004547862616)) (node (lf 9076626847213796245654) (lf 13798700558169410289718) (lf 139646432968720) (lf 882783599270068238))) (node (node (node (lf 10134610055) (lf 936856481612562500) (lf 10134610055) (lf 10134610055)) (lf 110514207752328) (lf 3506491) (lf 9371954905720602493000)) (node (lf 47832447049751) (lf 1810635) (lf 83567380201488) (lf 720923)) (node (lf 56628540203047) (lf 16577781959) (lf 117653516083264) (lf 9127526408)) (node (lf 2056383) (lf 17181868216) (lf 86871887822876) (lf 10067050518)))) (node (node (node (node (lf 1106053) (lf 134151559610406) (lf 1106053) (lf 1106053)) (lf 1728707) (lf 3350935) (lf 139648580960286)) (node (lf 13624254603) (lf 64327403610181) (lf 3391835) (lf 1130517864806744072)) (node (lf 48932092846101) (lf 23623114832) (lf 13087473688) (lf 1130512369261789222)) (node (lf 1351139264859291660) (lf 69826438324271) (lf 15033172035) (lf 9395961868))) (node (node (node (lf 872488965) (lf 13288407110) (lf 872488965) (lf 872488965)) (lf 127008023060679) (lf 3473693) (lf 12214255662)) (node (lf 9597698182) (lf 1098999269653250196) (lf 3342697) (lf 1130512368053829652)) (node (lf 1286173) (lf 1990887) (lf 900806791725080606) (lf 1130538759554515012)) (node (lf 31339772698647) (lf 2007157) (lf 10603446288) (lf 101164599672846))) (node (node (node (lf 1006706695) (lf 135255768875116) (lf 1006706695) (lf 1006706695)) (lf 57729796874309) (lf 3326247) (lf 123157516910646)) (node (lf 5704491029) (lf 53332287348809) (lf 3416479) (lf 140754333909014)) (node (lf 8191210140077751713934) (lf 16443547813) (lf 139646432993324) (lf 138005219033192)) (node (lf 3825655833) (lf 17114783927) (lf 123151745384464) (lf 91269397528596))) (node (node (node (lf 13356032135) (lf 114356189331536) (lf 13356032135) (lf 13356032135)) (lf 12175328511995280900106) (lf 3440961) (lf 17046683724)) (node (lf 118207768879239) (lf 1728715) (lf 109955995164688) (lf 2056296)) (node (lf 1035927981061849222) (lf 1621353597059760200) (lf 13423370312) (lf 7674728314962298044424)) (node (lf 9224227824150015983770) (lf 3113076) (lf 10469359644) (lf 101166076067876)))) (node (node (node (node (lf 1597573) (lf 12348883000) (lf 1597573) (lf 1597573)) (lf 97926681115941660810297348) (lf 3547567) (lf 1008906378532012076)) (node (lf 24740957921293) (lf 12544308436063486623812) (lf 3375457) (lf 1130534357481406472)) (node (lf 101715094462613) (lf 140752589668572) (lf 1144021517937393688) (lf 1130537658029604902)) (node (lf 1360147563759878158) (lf 17114718439) (lf 963886874261880899) (lf 17181016076))) (node (node (node (lf 2483134469) (lf 13959364688) (lf 2483134469) (lf 2483134469)) (lf 1035937878814244998) (lf 3408159) (lf 13422362670)) (node (lf 44531361898509) (lf 65426915254295) (lf 3285391) (lf 1130538756333289492)) (node (lf 846763051944411276) (lf 8929278100447367282850) (lf 10603749406) (lf 1130533262130511942)) (node (lf 65424633159703) (lf 16443547861) (lf 139646432804880) (lf 9530179598))) (node (node (node (lf 2617368583) (lf 936839987864404006) (lf 2617368583) (lf 2617368583)) (lf 57730333810761) (lf 3457327) (lf 116553870311488)) (node (lf 702645114753925252) (lf 53332287332377) (lf 3539325) (lf 16845832248)) (node (lf 1351843) (lf 7986815079) (lf 12215148598) (lf 78074452492296)) (node (lf 12416639129) (lf 9372058511608756486326) (lf 15033171984) (lf 135249863294996))) (node (node (lf 40133852274697) (lf 12248998395249496195084) (lf 3547567) (lf 139653010145376)) (node (lf 118209782210711) (lf 15101305045) (lf 116561319460880) (lf 16846323828)) (node (lf 1368201) (lf 197919140266056) (lf 1144024264971190339) (lf 936823495189987336)) (node (lf 21475369016) (lf 25636626542) (lf 10469605404) (lf 11006705700)))) (node (node (node (node (lf 1597575) (lf 108864805060676) (lf 1597575) (lf 1597575)) (lf 954873085387358340) (lf 3326217) (lf 13422362668)) (node (lf 85771370446980) (lf 117112149942421) (lf 3539297) (lf 137998105247756)) (node (lf 101165338640520) (lf 942181) (lf 900805692213452828) (lf 138001058037816)) (node (lf 7852204083) (lf 1958097) (lf 1144031961552699459) (lf 891789697939456012))) (node (node (node (lf 10000343173) (lf 135253889826896) (lf 10000343173) (lf 10000343173)) (lf 48933166964805) (lf 3178789) (lf 14362001454)) (node (lf 1225023080250851336) (lf 999917328870719638) (lf 3277175) (lf 1130494776001740822)) (node (lf 1302559) (lf 7047258181) (lf 963857187447791646) (lf 138002668650576)) (node (lf 135801968320663) (lf 69826975260727) (lf 100060658843664) (lf 134149948997646))) (node (node (node (lf 4765048839) (lf 891813887195267128) (lf 4765048839) (lf 4765048839)) (lf 114912455614661) (lf 3473719) (lf 15033172032)) (node (lf 954848893111279748) (lf 12691792317210438467608) (lf 3441023) (lf 13288128539)) (node (lf 6778363941) (lf 7986798631) (lf 1335360) (lf 6124994647185017716744)) (node (lf 1564861) (lf 17181884660) (lf 10200907800) (lf 81370840498196))) (node (node (lf 9740205143287027277828) (lf 53331750395921) (lf 3293511) (lf 1130480481410842632)) (node (lf 13745439023113) (lf 17114603743) (lf 734173610880778264) (lf 891802896575283236)) (node (lf 101166211170440) (lf 7315742797) (lf 116559171977292) (lf 78074720927756)) (node (lf 21475369016) (lf 9445881521099197104318) (lf 10603560990) (lf 17181212708))))) (node (node (node (node (node (lf 548871) (lf 11140923430) (lf 548871) (lf 548871)) (lf 1614019) (lf 3187075) (lf 116558836432926)) (node (lf 1138699) (lf 14430150867) (lf 3277145) (lf 1130504670667014152)) (node (lf 48932092846103) (lf 1843297) (lf 900827138058944536) (lf 1130538757407031332)) (node (lf 59926403915789) (lf 13429720636300764741676) (lf 14362001475) (lf 101164465455116))) (node (node (node (lf 1597587) (lf 17181474884) (lf 1597587) (lf 1597587)) (lf 12027736550504451858498) (lf 3424537) (lf 14227767340)) (node (lf 1171471) (lf 990909030104334484) (lf 3178857) (lf 1130493676355878932)) (node (lf 1286299) (lf 1925349) (lf 1144021518205829148) (lf 1130517868833275972)) (node (lf 7852040213) (lf 16577896691) (lf 954848888546885648) (lf 82472901722126))) (node (node (node (lf 13221666949) (lf 16509747304) (lf 13221666949) (lf 13221666949)) (lf 57730333745223) (lf 3211559) (lf 1008906378532192310)) (node (lf 1946361877) (lf 53332287348821) (lf 3219847) (lf 137998776467478)) (node (lf 999886538786652302) (lf 6778560549) (lf 4496818220) (lf 138005084799064)) (node (lf 9076653869361651826838) (lf 17114783987) (lf 13422362640) (lf 936826793724870670))) (node (node (node (lf 13355835527) (lf 140750642413636) (lf 13355835527) (lf 13355835527)) (lf 114362699792520) (lf 3350935) (lf 14227767372)) (node (lf 84023517546404981246148614) (lf 2056413) (lf 107212584452112) (lf 2056280)) (node (lf 10846928735012479320070) (lf 16577781927) (lf 139646432993344) (lf 135249057988616)) (node (lf 2056371) (lf 2089211) (lf 85766202294300) (lf 135249997512726)))) (node (node (node (node (lf 1138821) (lf 135251071254566) (lf 1138821) (lf 1138821)) (lf 1613893) (lf 3416479) (lf 376876)) (node (lf 13624270987) (lf 48933972254741) (lf 3490139) (lf 137997836812296)) (node (lf 48932092846089) (lf 193520556769360) (lf 954846689523949592) (lf 137999850078246)) (node (lf 61026049810471) (lf 69826438291503) (lf 15033983072) (lf 9396092940))) (node (node (node (lf 1409359877) (lf 129755660517446) (lf 1409359877) (lf 1409359877)) (lf 118210990497927) (lf 3490077) (lf 1008906378532012078)) (node (lf 10604372106) (lf 1761367) (lf 3178861) (lf 137998642118676)) (node (lf 156132597514260) (lf 1892515) (lf 89620801486878) (lf 140754334285892)) (node (lf 65424767508519) (lf 958579) (lf 4295327760) (lf 107761669537806))) (node (node (node (lf 1543577607) (lf 135255903092846) (lf 1543577607) (lf 1543577607)) (lf 57730333745221) (lf 3375405) (lf 13422362688)) (node (lf 117108525670547) (lf 53332287348761) (lf 3441021) (lf 11006148635)) (node (lf 1335331) (lf 15369543845) (lf 10939367470) (lf 1130537662861443182)) (node (lf 35737953558553) (lf 16577781975) (lf 139646433067024) (lf 9932832788))) (node (node (node (lf 1122313) (lf 1071971067906162768) (lf 1122313) (lf 1122313)) (lf 15772246155) (lf 3473729) (lf 963886874261880908)) (node (lf 118209782161559) (lf 2056403) (lf 1335312) (lf 16846258284)) (node (lf 1368229) (lf 197919140266084) (lf 954873077803057219) (lf 882780300735184904)) (node (lf 12819292319) (lf 3113068) (lf 100066027552796) (lf 107763145932836)))) (node (node (node (node (lf 1138823) (lf 134152767569976) (lf 1138823) (lf 1138823)) (lf 125908377215173) (lf 3178761) (lf 5100797996)) (node (lf 42333143965709) (lf 12544308436063486623764) (lf 3408225) (lf 1130537656016338952)) (node (lf 84122707067016) (lf 140752589668560) (lf 734173611149213724) (lf 1130538757541249062)) (node (lf 450611) (lf 1958125) (lf 1008922877850550356) (lf 7305793435686459179020))) (node (node (node (lf 4630683653) (lf 13959495760) (lf 4630683653) (lf 4630683653)) (lf 8486466154191170060422) (lf 3473695) (lf 622638)) (node (lf 44531361898505) (lf 118211661586583) (lf 3482023) (lf 10403102742)) (node (lf 990878240020267148) (lf 1876069) (lf 13087522846) (lf 1130537660177088582)) (node (lf 11437233557518980268054) (lf 134706416615636) (lf 4295344144) (lf 9530310670))) (node (node (node (lf 4764852231) (lf 7305793459875714990136) (lf 4764852231) (lf 4764852231)) (lf 48933703852041) (lf 3391797) (lf 139646433067072)) (node (lf 954848893111279762) (lf 48933972287513) (lf 3359103) (lf 13153894427)) (node (lf 1368227) (lf 7047274567) (lf 109955995164736) (lf 639585919782993928)) (node (lf 1515673) (lf 17249001717) (lf 17046683664) (lf 17181081620))) (node (node (lf 9740205138888510980100) (lf 12249124496039062568972) (lf 3195205) (lf 138004682096667)) (node (lf 6715326495144419672198) (lf 15101304989) (lf 117653516083216) (lf 16509747227)) (node (lf 1515685) (lf 197919140249672) (lf 622627) (lf 936823496263729160)) (node (lf 21475369016) (lf 9445881521099734106334) (lf 1008892084881031196) (lf 129753378816036)))) (node (node (node (node (lf 1204363) (lf 114362363281476) (lf 1204363) (lf 1204363)) (lf 1026930679425286276) (lf 3457297) (lf 1144024264971190316)) (node (lf 85771370446980) (lf 134705007206597) (lf 3162467) (lf 10403037198)) (node (lf 101165338624136) (lf 843843) (lf 900827138327379996) (lf 138001058168888)) (node (lf 7852154917) (lf 2105581) (lf 702645106632753168) (lf 891789699013197836))) (node (node (node (lf 13221568645) (lf 852056) (lf 13221568645) (lf 13221568645)) (lf 57729259987013) (lf 3195173) (lf 15033172014)) (node (lf 1225023080250834952) (lf 1108007568553951382) (lf 3309943) (lf 1130504671606538262)) (node (lf 157232243359766) (lf 7047258149) (lf 1008895937332641822) (lf 138002668781648)) (node (lf 7010591510958326464662) (lf 69826975162423) (lf 12214255632) (lf 135249460641806))) (node (node (node (lf 9597689991) (lf 891813888269008952) (lf 9597689991) (lf 9597689991)) (lf 110514274869385) (lf 3359035) (lf 17046683712)) (node (lf 1237015) (lf 190221015138330) (lf 3506559) (lf 13288824902)) (node (lf 10773348923200854310916) (lf 6912794663) (lf 548928) (lf 7305586267904576503816)) (node (lf 1548467) (lf 140753999134904) (lf 7379517368183718068248) (lf 90170020102166))) (node (node (lf 10268778629) (lf 53331750363153) (lf 3293515) (lf 1130481580922486792)) (node (lf 31337759301653) (lf 15101321375) (lf 711652308504789016) (lf 1130512369127571492)) (node (lf 3154485291) (lf 7315742765) (lf 116553870311491) (lf 81373255860236)) (node (lf 565315) (lf 9408965512754617893054) (lf 819741998700740638) (lf 101166210285606))))))
set_option maxRecDepth 524288 in
private def p13264 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfac1bd41478252051a0a6c129029905160948144843f081c10f421b840e086a11bc365046d0f4e0f883d2814b0f9c052489780da225a452c207114922fe1ac84c4844f0d5c10088bf044d131612784c491b70cf40b5c35902a61eec0b548ab84be227a20dc24f083508ce10482af04650d8e1b1889e888b0d5c22288ab115d11e617182ba888b054c100844508f205ac11581ab055e03e2262c03707fa222c20d4425898a109246cc07d0f771eec1b948d7867a0d5c43f441b83fe0cf420d48d582ae05f2466c05106e612ec46742a18402233214ec2a1053908560ff821491a7054c0b548c382a60d64461422986ae08a2468c0b300ed05b60348157037a05b2467c02f021601e2466c2b30455131e04682f2895b0cec457441d883a12b41b844bb895a107211bc20900d60ae411b40c180b2030211ac20900c608d2156c05106ba0ab2258c4c7096112ce25d84b288bf136422f81da91970acc465446788ce1092465c20106be232c226c1ad11890ab603e83a5078a131422641c587a20712155c2ab05c60ab2465c47d0455232617c8136918f06c41e248c3835a05aa454c2070086087a03ec15300f90e1e1bc838688fb230c23e43c7878e0cd2262c4670981128626384a1064512e626284b89013054c028807d86ba202203dc07b000201f23f0c1ff0066085208ac115115111de3f08476858700cc16148c582a60d7c0b548c183e60c1406e423186b206b411887bb1181230e249844a91830ce41b948bf86e622f621f84a6858707fc1a2828d04290b0616082e905852276036889c91770a1c15f441b851e0852110c2070441000e02780e7000601e20dac1b50461078e4578053095601e40e3c493083507160e281e3038d08c60a982309173054c0d7816b0f760dd2118c35900b205aa07fc209046103060a980c101fe06b40b580e70892108e25a8422916f019c11a48b581d60c0c15f485381a20be4154429f879a0a7a3ebc8530ffa069c3eb40d581860352446c281111922ce04c83f9070a0634458c4d108a312dc22848af86ae0dca456c17f03290a7614e82f2914f0d3c0b0488d880a0c5a256c467095921fe1b9882f894e131423c822882bf054401a818702bd202e06180d889bb022c0564319811602820b6c36702d90c5e18c82e1062d130e0dc84dd08b7130c22d413b824e04ea095c12b024e027a404c1af02d51f8e1af8229840208a23f0c4c708311eee27084a68f4f11e426284168d671c840d086b28d6f133c242c4c309090eae19a83e907560bca265c1db08d2136422f440f8996103c24b830a842707fc10945df8402089a21fc4c508f1109e0a8815e87530fa41d482f287fb0cf41278372814b0c140f983fc8147028c00780a4881b07bc43f440984720c2a1e9c3e706020f4c1fd43f9870a0fba1cec30d047307ec0a4c499093611c206ec1290291035e06b801101b906ee023821c809701ac025407389ae1252038c4c3084d012e10482b906ca08e2002c04f00a2014c03980b900e220a43f1880300960d4400240b1867e057a002c82d000a00040b788a68097012c4168157000a00040b6816f037a1fc4418833f06aa20ba038c04f00a20134025820900e21adc3d387e106d202c411c8897060607bc0a44071841202e4028804d009601c43d9880506d2103444b407180e201cc028804d009606ec40583631012227c12e88008377012c456839d0f7501c605c807300a2012c002800100e2201444b8837037606f40b783530fe60cfc1b984a9081210fc0af818710720e7c1f1407180a201340258071100e22b43db407184122234038807300a2013402583f90f562024058880104ba08cc07a80eb0bbd0fe6025836907f222b644b83690412103605880f504710fe644f825d0f5e10340b787a8853f07c41fc429b85360a7c17948a3800e000445148ab898a129a454c0c301f10ffe1f383fe911b013c028804b035622a444688970fc122a60d580b900e60144029804b000a0004414880302ae05b41a8816f105a229e3f8833f105f0dcc2548409087e057c0c383a1105d223605c807300a201340258209114e20143d580ad001e2024400825d113e0c9410f48098096201c104888d04720d94404488d900e0ae4404c80f111a09cc1d08808914f06ac0258896914b0d3c024821e912b131c21f4443808a0362206c353067a0014000889506e60264256815f081a110a048c12b0121228e19e837311160852243c4b5090d22861048232913f082411a489d8412227a219c89d086522361aa888c913f0da411a489d89b2125244dc0d3019e00a209cc2f9027122661048238912f055c1b4816c912b0d4c4464893898e11da448c42b092d223e43c849687f30f9c1fc488d800e000419e821306e6222e23b84c70951104620984d28177104420f80ba911311ac215c4cd0855221e44181f688af133422b488584160834179488390f211aa440c197037121fe09480e9029108861a5822089c3131422240af815e005c058449f89c211ce0fb8415882a11ca203c407093e0c8a22ac4b708a9114e26c845290fb030c014414b8252052a43dc287055121e626684ca90ef11a443ac4d90865137e26f8439893610e226bc4d909ad10be19184a7098a127a209c413085d04e609380d1027121ce0938138825f0484097413f824604fa438c083023d) (ReplayFast.packedGroup 6 0x23de06684111209222618188ba8987074444488f688e725bc23943c78772074c0e040f583de03d20ecc401078d06260ec819b03110f061e084c310f925ce43a84d712e304fc15a83f292df10ac43c896d825e06941f6445b88b611d24b5c3b507c90336066812e886f135c21b4969876a0cd2486c20d040e0a92484c7c70f4202cc3ba48b1802e00340504883875a0f8221cc00d015907c60f8890c83b7076c4a943f1910607ea0edc43903b507a622884d107e106360bf814c812307a4048414d921222c40c640f5860603d40a64889911207e23b8c23f0ee1259e26484d710f910be01d8084878f0f344a143bf877a0efc21740a5814a0e4c1e3419392be24d20b1c163014e064a21bc3b907e50a7e200829e817702ec21b4965850e214a4b1c12f08220fb2032c14b011601924b0c3050819257e44481fa92bb21dc0a0495b808609a24acc873027601040504957827621cc020831892ab081c104826292a702a40a0406581ba052c03280ac92a3007c07c43ff860a07cc1ff494985f225220c6c3850319253e1f680c5075a0aaa4a6c3f91297135420a81fa925f037c08c40e581ca04fa0c6c099031923a61a588e883c708fc0f1487f848a21fa047c127011d1bae02886ea91c309244974441806a110220dc24f0835236e12788da91af08fc46b402d867624c2002c02d000920be12d882e914f0144470434580860282136c20304d9084e01c8212858709441614037806e0d12243c34b090d012602488a6929321cc09d808b11350326064812e928f0bf40f883fa8d3b1004052469b8d3a1a6c17949458366117a3aec1410eba02f2039c07307e5250e18281f307f5250607481ef037d24d604b8130878f07cc18280a507f60e541e341e380660cf40f18357067a22bc01984a9094e224c21f8215059624d249fc031067e078a252c0510949222e449888a890f011c243493d80c2030c08980f890ff017443f459f8f7605a2213c1ad02d50d1e01c8347084d032e06680cb0b3d04ae021812a927721dc0fc48e384b20cfc471435f820a0acc1af46df8dbe1b6249cc23f06ae128a49bc045123124d6029822a926712a418d493186aa0dca497c0530dd7043c03c44418882057a36fc6df047e1baa220c441038e0012496c4bb094524ae058889509520dba494c09b0261249e44383ee857f0c0c1e880f5057d06de0db845b83f2116c236408f85f2023c04582f303c204ea078c0f101e600a2492c12108c5248e14382a6924307bc18180f501b905160f780e90289247e18180eb028d247618180eb01b9246e432886991220c32210c421093910ce219830a90cb0254098477790ca1ddc1208868885f10bc1b84919869a058248bc3cb07c524561e5830107f5232606888c886130c241fc4913882a0b7a488c405062922ce0bf88b2852f0a5c267490f85fa0c52227c45f089e062a486c3cd07f5242e17a87e892130e141f8490785fa100c18a4297890a0a5a482c3b107d9220e44183ec9207221c1f6490191060fba47fc34b043d23f626b83f488bb0a1c15e445588aa1172184c4d3091e0c2247dc8b10315137e1f984df028123e61b280fe91ef031c09748f5850e0a9243ec3c107e51fa617d8314885b10b413a47a785ea0c52216c48308591dae1b282348ebf01ac450475d883e10da02dc7a70ebe017402d875c8ebf1e9c3b580590ebd1e9e027805100a61fa21afc05104920d7c03c87a704551186032887c80f700c420c8417112a138405884a502fe0652002c079000a01ea0cac35900a212944698197032a115423048f386b2233e19f837088ef019c1b1441b805e233c23b841a868b0a4c1a248f18066078a477c35906e523b61ac83fc91d70abc07f488b868e222a474c041090d239e021821c9187071c46148e5806601e2468c02d009a2342471c02d06a602e420e807691c3064425248df81fa01e243fc35310fd0886023822084270d1c10948dd80ba0d6419e823f10fd236617082be91970c9444f48c389560c6a45cc1ad11b5222e01c821505160362440c40b08b206e2417c051119d177e1ab882e88f711ec2ef42a180b60a823f1c30b08c6125a243c2a3044511ee243847a8dfb016446144d983e60c140a544cd835605aa25ec33b06e50d161a2821486ef129c27088d286eb087c10e834b05510c6e1bb831b06e908861518220896f018c45044b58dfa1bfc17944ad9116128a252c35902d1128e19e837088fb1f8c23e88c489370bdc09b449986b222e20f1c24b03c5124e1ac88d889230174465444d848e12b2156c1af0559054602e844c81630544058414182460502098c121026111d60e5888082cf054c0b3422b840208aa0b4c15302d110ee23a843a886311d4218442188ea1082232c49b08c9123e24d849884db124c136400b8926002a244c4930911120e25b8482883f12dc20f4463899a118a205c4cd08151206266848088ff136423f448d896a12f2191c4a50645122e251832285bf124416f447f89160b7a232c48f05bd118e24682de84db11fc13641db88ca076a230c46303b5102e23081da8017102c00548c9824e2322462c05d118922de10488b6914f0554453415f8686057a3f1c05d0fc506ee10381ba87ef0f9c1fb43fb87ce0fea138c20b04e104d60938134826f049c09b416182aa058210ec2070439088e103822286f7)) (q (ReplayFast.packedGroup 6 0x4be2158879129e04ba084c42b10f204bc14983ec8207081c10682f502060a9c1d680c512c5040e103820d05d9036e146828f12c503061038826807700ec4ad4077809a02dc12c8076809f013c018810300f1016e02d883f106a0914415405b80b620dc123882880b70954121882c8097077409a403980720852022c2a10d7d00de028859e800305bc0004033863612ec0a8402f87d60fa4104836880570fa41f38367037a0f5200fc68d04aa1a3a001c33d04a61f82000c1770dda1b54001817903ca079c024802b0d0a1a241ac833d11ba1a2c017800100aa19fc02581c10d3206bc1b781790d320cf41ac83e90952129c44984b9003e0abc1e2868f074a093c34b8215069a00ca00fc06b067a05e40f082e70ebe137409d80ad0476003c00f8951042a047c14580da805f05e446e868b06b20fa41f3802f094e138403e88d30d3206ac4cb402f867a0d641b7402b809200ac02988d70db500ae02486d500060554015870b00a200bc24c825b0e5100be39283e907ce1cb402d82b906ca08dc19b83d504761332015c6d500060cf4129802b021200bc44984a906e623bc4c9804b0e2d00be36a802b04a60cf401781c7095623bc060402f8daa00ac1298045005e1c5401b86a8805f01440178150808b0cf412987e10516000c36a802b008a030c060805102a203ec06c410984a60cf41aa83730952129c44984e11012030638a82c30e1d00ae1a68253067a0fac1f481550056082419a835106e612a444987e100670a2c1db402b84a60cf4019870d11de12ac0e3802b0e61016e1f582f103d60bac173872d0e4a08241d5402f821e0424357402b84b61baa001c17900061a1c384871f0d7e01441ac802b0e46016c0178719094612ac0e38151020a1c72017c1790d0e1c7c02d805107d60bc40f582eb05ce0554103834f07561c6c2ef81790d0e1c7c02d80c1005e1c82060c359097900be1758155040e0b9c1f582f103d60d3c1d5871b126e1aac017835f0e39016e129824b0e321c6c1b28994805705e400186870e12014435f871f036a112c27081c7094e00ac12d871c805700b439089370d5600bc46f400382f2000c015805b0e221b1c028835d1012040c22581c700921cac0198079047608a4060891902c21d2c19288eb0559030600680450d6208cc060405b800600ac02d831b04b2094c024872707461cba02dc4a7095613840e388090d7a013c081815100921c2a015c1790d221a1434081b509c2129c224848d035e0d640bc836f063a0f1415a868e800705e4001802b0d221a14340869906b21bf41b284e1132a129c34483fd0d1d00ae10483eb05e207ac17582e702aa00ac38886bd0e2e013c0818365075626541a6870b0e2a0544387805b083100ae028802b06a20d943a686cb0dfa040c22584e1038e129c366825b0e91054612988e48057014410483eb07d205544ca8335066e0d34015815106b2014421383730d821b24362805b0951054601586c70e561d2c081803300f210643a1805b91260b0a015c02b0e5609443a1402b84b6094c394400383ce07940df8179005626544ce805b02a2000c348868511721a22001c15100060d820a8c3e907ce1b1c36586c30d82264c1ea82af045622f449c4003835a040c00181510dfa1cca001c3e907ce11242258423038e000c03c82af00660f5439643618e221af4386870b02060cf4478402b82f2016c1a8802b0e221a1435e870d04961cec1b084168e77040c1258079005e1aa449b8715097a129c1b0c43f05421c3a015c35102f2016c01583610e9a1a64365873904961bf4081844b09c2071c25386cd80f212f40178751126e1ad2015c35102f2016c1b5802b035a1a0436386c30496177c366402b86a2234c27084a700561cea4cfc33906dd1cee1a881790e66267c25e873b07ae1cda4cfc68b04b61cc2015c35111a61384253844b038e0c940bc86cd005626843488247133d26860bc824b009208a2015c17906361a44081807900560582366c6810d8e092c25e86cd07ae1b224cfc74304961a3a4cec99d0d1e1cc41208728933b267434482490e49267611e82510d15266e38e82470e351b8e37382550dc526664cc823f048e1ca24ccc731049e1c924cbc36505720f524cac3eb07d20554103834f0669264e1ab83590e1908a6399872b04821a4202bc057045126461a589868b3f0d642cf4149861605240fc498f806201da4c6c1f301b9262e163830a85db0bd415242e585da0b94152498985f611724c3c2f510f526161868495092e127426b8879082a0fcc470c3ed03f20ee41d681c907c10a5e48283b1052d14ee0eb83e4888b00c4470405d80ba111227ec53b059e13f2208c41107f10dee1fc85ae86d30da419a418383060dea039c0730619004600f80110141260e0b682ba91ab055446a4981843e004c19a497f87fe07cc11b80dc8ea707240fc40b392fe1d4c3c580b30ec51d4e05a80b70ea525fe3d9877d01721d52219c433027d25f602c842692f7025c2f34969870a249a4a8c01712a1006600c800d01b50ece1d989688873003c21c449f893e21f2443c1cb110e24124bcc9050ce125de054875c879303a408c428987920a2415d43ab86ca0eaa205c17f081524ee0e5893a88b7072c22d40ab8042006c0554975879622ea0dbc197036d25be15382a9076a087a0dbc1cb036d) (q (ReplayFast.packedGroup 6 0x29207bc015129103c600a80f081c3005444d40db802a0cd2014c015005101ee1ac8051006201ec46980db039a01e206dc33f083901ee1ac833f0f7501a644f832b04e10116028807b005900e618083cb07ed00be03188aa8057036c0818760803f00fc10e40018372227400a8045007200bc0dc81570dda007c00083eb05e20fa417582e705de01a425a835700560d9c19a8337115e129c21f82a102da1aea015c2ef05e2000417582e7096a00ac37d83e907c20d2c11083b70d4e0a2c086847b05b500ae00082af05620acc383802b0d7501a600a86ed067e007c0dc802f07d20fac0ab803900d20d2c19a822106ce0114070816104121c6a070c0e10e4501a600f86ed067e06e40228039005e06040a98357115e011c25384ab087e071c15086d503461114364869700d203da022c039003e0004380871d03421abc110818e807300bc0dc86ed003e0114394889d00021c0419f83e90e6222bc0c784a91126225401c8213068e0a2c1db8349070a1d12022c02f03721bb400f86f9034a06bc36d820d0e360d5c19f81e3115e131434384a9094e1aac103843f0089083619f81a302ea089c0f18737041a0cfc1f48893112a00e4109834705160edc1a483850e69089e19f83e90d161a5c45784a91126225401c8213068e0a2c1db8349070a1a4a106c4a912620f5c39c42078186044c01e888a834b22740dc402f803e1bb40dc802f075a00040d2818f0e0106ce1a981b2834b00bc1d68001048e22740d286fe805f055c103871d13361c84127802f06961c62103c207048e000444e89990e6e1bfc110820983421ab2103c747040e22744cc420780021c0411081a10d5d06e600f800102fa1be41cf801f0dda08340dc8227040e0822113c03f041106e608481b8841b0e8c37142098dce1b4c35288bf0db506e635c86d30daa08c437741b3912a12a44cf41a5831e091c0c0418f8e3a068c3a341818e6e068c38d41538002054c37d8705034a1a9a0a9c6b30346069c35540e180021c1c0d086b4805b01444c7401f8df20e8c37c86ed003e0f6c104401f841a1be40b9801f0dda00b436980510392000407088ef0952129c255889509c2071c25283d90e0e19ec01880b100f2065c2058459037204143a440e18dda05cc00f86d301c206cc0c786ed02e61b4c1ac8153030212820d9c01f0ad5063e37c81730736007c376820d005a1b4c0d9835903920f9c1d283bd06e6129c1ed84e10cf21d3c32884a5031e065626581f683031be40b9839b003e1bb410686d303920f9c0c0865103ee11ac43c861f06fe0fba0c0c35900020dcc25384ab09c2071c252838d03021d043818677006201dc0ca402d841a1bb400f86f902e60e6c000802d0e061c4c19f805102d500b610686ed003e1be4000822700a200b410a83d90e0d089e0b986d2805b0d4c000805111a61384253802d042a0f6c3824215867e05aa106c17b0dda007c37c81730736000434686850d2a1a0c19f887f0d16082c33f80010d060d6446784a9112a083403384dc841b0004341867d02be0e7c349420b832201542cf401f803e1cfc3a1825702f61a4200fc17b003d0826000833f06761c1200fc01f04b2096c39e420785ce0bbc1ba41af80021b420b0c2b1044d04c645e844c821300f403080f782260212070c4a911dd016e4af8130803b07ec43b8952802b06bc02d801502121584070851f003a081c29340e182c203842b0820d003a082c07b82078412081c1318279130905861d68109042a141c1f684d3091e0584186421587da135420a81f10ac1083620485608417145416a859a83e307440fc41db85fa0fda07bc10901ed03e609181da80b7016c2c740f78ae20b5428340bb81760502070c2f91219009e125876c803b06bc00e840101ed00762008027003a082c0f880f901c2263429b420b860a14dc070c5890a1a0384167843281c31624070850c81ef24540f98209004e0074106840107a60c041e580f7058907ae0f9891c835f04240d7856c83cf21e448241b584fa0c320d6c2fb0579042608481b5048e06b41038822836b081c0d68209103906b6084823d049e0824416412f85fe04b617b8314821320fc1038109047e2082084c2091055036e12480da820708f4123876e81b7094440e40c1904220ac120876480b7016c446856c80b7082410380c101b61b7c02d40db84121b8411f86ec80b7036c081820900b5040e105820d06220c4c17940db81820824419823d108503060608209040e036a00ac103040e082440e80151046091c4104103802a040c11e823f107d040e00a8209105a093c41540db903a091441140c984a61dc2011c41112510056084858f0ada040c0da81ad025a0054011809f019204bc06d81e6825f20d41898842819300540968023013e06d40d681eb01b604bc2bd81b50ada025c13983ef09a6104c06481af09cd07ae00a812d004615b404f8103035a079e2c084f5012e0a043c5412f8416083434d87a106221e92081c1090206163a084c109036a04bc24b842b10f204c413983ee825f06b41864109835a0c340da8207092e04240978580836b06b40608207036a04bc24b830d0b1d06f604b842c836b23dc0d680c10b2e16041868497085624d427a41af8412081c0418264818306bc060820706220c4c36d86d9110906be103881e835b15b40b0c27912a9) (ReplayFast.packedGroup 6 0x6ac05680af022a003c0a182b701b2023c06a4041805a2094496884680072104423802d104a015c3b3833d00ba000c145841d00ae1d9c423802d104a013420d87d511a205443c980fb020a010440587e680bb211c01684ad1049015e423802d104a0434420404f80a20582022c847005a235c412402d908e01743fd802d0ece017c130883d009e20c403b84a7087e015c3df804502ea203a03bc05d0ff60cfc02f823b009e22bc418405d817201e402f823b009e20c41ab884100ba1f9c09882a080bb00b43b3805d02e2203a02ec02d0ece017c05c80c3022601dc428833b00c208ec027805d106101de1518442809f00b43b3825f00be211a016c847005a013c407402d80ee014402f823b00de02e403d87fb005a02c412e88411062121c42885df089902c641e8045016d01ee0bb805f0476206403d80490ff501de1ac805f047601dc05c4079890e214203bc1c7090e12ac25e8850809f013c41888410302043c49f816f0ff5013e0ab805f047602e412e8841107a01e4427835302de1fec01888cf0956071c03b87bf02e62064087804f000a1f9c00a879280f3060402f8841047602e4087816f0ff6068c4288397109a1104474879280bf017c0e480b904420f8202fc81902b220640b0881900be02e4110885106761bdc1ac817b0ece00c4028884111de05ac25484a70956225427081c7016205a403c819f02fe0414440405f82f6017c3b340b982b620640ac884702b620640b3884101721d9c12d87d5067e0614466880e830b056c0c0c1731031059e1ac816182e6203a0adc7d502b606843fd415b908e210405c876704b61f540b7880f118620ba0acc1770ff502e60bc87fb0faa05ec0d0881880bf096c4204045808a1e4c0458344808b029c37b805f0ece014412c80b911c6011202fc33f00be056c418824502b22104041817b103212440d087e70faa030c02e4159807e02140bd8819108212440d0815882b700fc02f833f04be02140bd8819108209540d0897d02b31f5408987e6827b093c420410d867a05ec0bc817510321fec407897d034223b43f387d5040e12a207cc401053e07541e68393072a040c1ef40c9849a0322077c353133d00d60ea803481830bd447a4057848a015a05ac40302c102ae182897e814b100405240a19276039204ec39d03f602d44ae4059830a251202ac2d50615006e202812e80270164009801b111a02142028331065e0ca4199831700aa04342b4802b8056030203ec0df078101660eb84ef065e0ca4199840507ca0f8c1db82f51216241c01083d480ab0cbc00d8281113d00d607781c4805f10540f84025860225d2010c02503a600d40098155004202843c181a30f0d00960e9815702aa05f401281ab006a074c07c813d03ba0ca4009801b066602140178119044201641db402f804a004c00d8085006a074c0aa8113005e1e1c3bf81a10f0500be00980210141009609e81d3035607bc46a8083047602ac0ab8155004a1ffc3f588070f56068418d87cd094e00bc21f825f00ae200a012c13d03a606ac0f788d5047602ac012825f00aa11f4416405586b20c6c25384e1118a234c02a87b0804b06ac01a81d3027a07bc44688d5010608ec0558013004200941ac831b094e1384469805501421df2012c013004a05540d58815107e1fd43db882303820154445844700fa059c42380a907a213f429f402f8476027402a802f04c60e840ad8158813b055c009802502aa1fac4038801111624ca017c32f02aa0d6446984e1094e0dc4467802e80b3055c009801b0042021409c8113013a1e043c2878d0f12016446d878e82b7015410a415982ae05543f687eb0fea1ea43fb8055030104f607c81d3006a055c009815b004206fc09e809d0f0e05543c1801311aa06843bf811301a904f60ab81d302b606fc01a83290026056419980210356049c46a813d03da0edc17c8187014204da0e0c8150fea06843e841878516055c009801b0266044c15187850f1a1e3c042878906b208ec45188da827b008417381e112b103e6010801303a600d43c8809d0dea05543fc88170de605640ad81ab01f207bc0f6813303421f4a07cc157101a05543fc80ab0f7a0154422833f06b20ddc1b740358aa604f407c8035013205540e084d903ea061c0548532830f024c0c3817b041107d626c87ad015214ba0e0c01b004202b209ec035013203e40e0813d0156153c05481d30f59070601a809901f207042ae859102ae056c0fa846909ae0f1c1f941c183de14ba0c3c7a9030e1ee201ac1d301f2150c01a81ef0a5202ac05487ac806b055c07c87ff02aa1fb40ad81ab038206fc01a843d112a138425488c5102608dc11d88f3102900d601a80b1102903e62a4809901f214240e8855884130e8405940f9841202540e4815702b6250428b81550156146c054817f0f52066c07c42098412024c4648099076215f2104c09306520ccc46483b7066205543fc81870712212a04fc017001a027a0f1c2cd04fe0c3a0e6c27d0739063e201818e837324040fd41af812a016a0d2c40f1209063e17b890e805f0cf401787ee83030ce4118849302d61f7c3fd81ab00c2030c49e805d05721fc200ac08b008200520b6c14b03ba04ea0b0c3cd128d054e1d4829b076d02de41e87bf016e1d9a00ac01508c1043600a8980820700541d940a5802a)))) (q (q (ReplayFast.packedGroup 6 0xc34017849c805b027402d40258696086a001c55f000608141018925024211942698025086211ac4b681f8804b000c090820504060b7a00ac13301a6040c00a804f00ce01e2001c02d0b1a000c29040098272077448e400785f203cc02680450171000e071808b00120094190831f0086144c281850f058e14441e5805f09fe000c1e18425000d017e1e580f680870b5416785990ac616541e5804301ee14e2021c2050406048c23f807b08d2041c0fc402583fe0094021851300be144416680810a09010e0ff82d9059e010c02f8573010310040298217104d017e182810d07960a1c05582ba808715d4086859c804b081410180250a82144c06a8566804b009410282030102048c23f805f08d210d40218511027e039415a8501079a000a040c4ff059e14f2021c2cf03e21592012c02501be01ec29a40098102038c045800903fe02b41d680b10b3210044138487008502c60ff82031192024c1f684d1090609dc13a838504fa13aa056c009015a034446482ab0126012405883850a9a10043eb40ad8b32100429d40818abe020406281ff040a0ec448286b705310206071808b015a0a2c1028203120a132405b80430de211fa021c0e706960334111821b074e0204021811f026a04dc1ed81dd05c20fea073c1ff0802209a066c34b076d02de102820305221a8c23f40ad8a9a2534004c1ff040a02b4004859905a602dc2ba4009815a15fc0ff820505a60b1c0048573016f0ec448284cf090a0a6406280a583ae21c2004c0ad014a0b1c1698321063e07ac1e580030786130423380fb03fe08141008203000e14b448284c908fe1b7436b825f01fd001e0048007040a080c091847f00f611a407381b103f10296052858303d6081410185630a56048c23f8130815b156c0688205040602b4091807b08fe037c2348753023102b646481ff0b0614c426c83190802010c413408b81c607fc0458587058e043c056857f01a2156c06686d70d4601241f881a70d9d02b62c3810f022a232404980b70a8e02b427541158b0e0b1c2c2410f859e142a056c27d130902962b282c70ac5022e05282050406022c09c896503ba0eb448e810f07d9022e0528585022a03ac48e891f03ba04f403380ad011604ec0a1c2e3116a0ee41f981e709b504f6102820104060b041dc83f309b61b74231410f821e132208ac115026313244824115840a080c087c47f024614d207fc1ff040a24141d884cf090a0a6406281d7023d0296071850b05b20b542c280ff014a157a07fc28705f203fc234846b09ae21e41f983ed07720eb415480d30a6a023e14383031112040c047804c81ff03fc08681f10aad0436181828705f2049c086887b10e60a9c09b83b503ba078410c815301ba0234026410d86060a1c06780d30206023c0268029045e01e2081c303050e0be40938147029605b402681e5098d03fe0f8852a81f30be443d40f78802250a078c395007102c60ff820301620fba05bc1ff040602da071c0e3040a080c37287e281c71634016c02d0abd02ae26c8477015500b6016857881c3000417940db81fe2284192800d043d036610f80c0805b223406c818f005903662b584f101b2148206ac12308ca11c40f8402d805a14d410282030246119426983f90a950336101820508ca11c40fd40a583a20352016c2ff005a0bd4488402d805a223420281ff0402219c435821d04360034465402d805a033405282c905ae0bfc4468405025e0c5417180e101b213dc06d84e481c313ec29280db923e03ac45a82bd079e22da052c88d09da1014446812f062e147413c80a4819b00b4279888d0ade036400d8522805b164c0708585019a036c17b8307080a1fa42c382c9059600b206dc2f7111a14b416484050fd214f2066c0db02420814101847f0852033206dc20504061464274812308fe10a406d40e1880a210a06dc9350a41036613d80a481ab048c1028203122607e2061c0e308b502e610c8922816f0fe41c280b189a2120c13b40a583fe080c0de893480f7048c102820305be10ec09f402d824608141018463005a136c21a8970805b048c102820308c600b4190831f09b610d423583f3027e231c0fc40798606117203bc17f032901b60da88911269017e101820508c5017620181da805b0b7424484be8027004c0164059802603e200ac0130029015e009810280a7004c052404f802603da026c01301e1011600980e08083004c06d4029802600a2019c135026e077417080dc80430fe41c288fa802715742778021002605543fe81571022010440d803302f6150c2a2876910920594018833f125501060d183f08067004c0aa87fd02ba055c408814f03fa11ac43c884907da0fbc1ac836f075e0dfc25484e30941004e009858b0aba0e74277840102ae053c0aa827d04fe00842c881fb07e206e4234834109ae00cc1f9837f0aaa138c1df86e9100e01643fa403389ae0d041fa83f306b60de41c383a5095e12c420384a9040608141b686e908fd00b617c80e110f5001620287e88007211c0168825027a015c3b380031062014c0224003805a209402b8767108e2104001835106b2059c407881900da043c44b8899124202bc3df804d0065000e0168825108e0cf43dd884100ae1d9c00187bf00ce010426e8793000a03ec0878105021620643f387d5009e05cc061880f11a6) (q (ReplayFast.packedGroup 6 0x21d409f80df08e2123c0f181cd01a2008c331808300c100b601681fb08d211c426b848f10fa0fcc0da83b90bfe075407b402d929a1812014c01500ce07ec0e68471091e262c333401580ce00a400a80790b9d00a6004894d0b55009e1fc83850992249c43a81c900ed008e0508648802b07ec204897308d1002e0058009004600540258602804716940e685f4801700ec18684970856002a00ac02d004e1722008c0090c05002e01786528013002400580530802075c4b540098016008c033830301d622ec0048029002200541dc80728023002c0118067060603ac45d83b900520fcc26d887900220fba014c02300ce002c01c80090052016c2f54029807202043364023804600d4028800b01a200a405280b08053002c0688093073a00a41864051806a008c005813903ba0344464809300da014402182e90b7e03740cb81cb00f901b62e0837b12ce16ea028c0d10149010e06882f910a60a9c1da88a8806b00e41ce865e804700d401185b104fa1882011c0350086008c13e81af0ca5008e02180230b91010e01a80e70b4900d6028804300da0e7401a406d80f616ba02dc5b501c61892028c043073a179a021c04312360c3424b842b073a016a021c5a500a20e742f8403580da185a005c03500162584048864b0cb2072c02140918b9602441ce8654808719644b48626801700d40f58067012e0b1c02184090015010e16386370086183a04bc03512c2170c44385be806b025c01a8091073a1962055c61100a218e204bc0350ba1024613e8666806b02440478067006a247c48e81dd0286255a049c1d50791024604e86570b8a186c4598632806b00d432c8091006a024c0d78626812700d42e840918bf200d647b85f3012210240fd82c708d217ec2f685e9006a114c07a817f02c5024644385ee811f0b1c0d240878396127a02dc05b0b8101e64a685b480ef24bc09f4071819616da014c495092e135c43c887d0052190a005c00b0b85018e21c831880c3075408d405f889e06740f4818a80bb1f3c3e581050eb1015e023821e80ab115423a400585ee001201bc5e30bba25342f0401387960172003c0070026015a003c0070ca500be01b85f2800f01540178055000e174c009c2cf0025015602f81b5092e21e402a405f800e019c167830b092e21e41bd405b8b5e24a42d14057800e019a02ac3f90c31014613e80808097179401185fc809309f42d840458746210a020c097013217a2009c1d10291001e0098007008218dc301801d0b91001e00980410b9207ec1f8846908e2017c1d684d7091e19b41f9805507720a1c1ee82bf000d00e605685d68027004c13e8041129a16c2018c401006200e2020c013007702ac2e1403792521862018c0f107260332014c3f90c25004e1ce865301021862003c013000e00a4055827d0c4207ec235842b10ca17d4238848f08d2135c21c80af080202b41f983b9011e0152014c39d0c62002e32988b30c31001e1d180070016004a013c0230b61002e05180b3073e0e6c0bc800b002b02ac13e85f5035e1882005c78b107220ec41b800b0fe5001e0098007002a02ac13e8637003a180a00ac007073a03fa003c0070027170c0dc80118b920e142d8400b8366057a003c4010606001c05580ad04fa07ec2bb86370bc61884322846908d611b423881cf07e206e426b845700e2123c47e83ad06820de41f9805506b603e41dc83bd018a033c06980f31176016c01480df036e065c03b8087022201440d480310015001e013839b073e004c0498011116200ec0148049002a01bc0ba80bf016e018420f800708de07ec0814015807608ec1338269112e08b401b8287002a0be402b82a8806f012c11188550f8e21bc4368775066e064401b401384760c0c009817902ea1fcc41c88370f6620ec40283430415001e1818287008a097c10b8079051201040248006808b0be415282a700ae0114024c26f0305004e093826704d2242444b822f041e012c17c804902fa0f6c43d839d002602441358653036a125c24080628123024414e406384ea026430c404b873a040a013c39b073e0c0c058804b116210bc0a38763107220dc3d9883b01de129c27088a7100a225c03188e7004e0e74327404b8606051c18180b30212012c0a540638002049c14382f900c60aec17983d907ae0b94452817c810b0f641604061845a0182031c897130501861e7836a807b0a1c01e8061010900f601f803d054d0186030806308b9043630680a90c81041e04f842e819b015c06641038cb20b542f040ff815e1ecc065c0cb0c0103de44183f081e70a1c15d806b117503361e580cc81cf09f42fa40e390d224d2065c0a90c61031e06585a7018e168206ac0a90c75033620083dc81930b8c46c40278eee0324013886281730edc1ee40b7861e108405f40b184fe09f43304055836a01542f1402f84fa00ba02ac1b500aa199a056c27d0cd902ae13e8652813b0ec41f84077824a066403b407b861a125c239849c80cf196c03d80670ba501ee04e85fb0036174c20280af00f50276339865b0ba60734334408b84da016a040c30d111e0fe203dc7c1009f013c304400383720fc40fd838106fa11a426b83f307ea0d6c1d283910966000a033c1930cd1000e001848a80b7000c191400b8006002a027c0a90c79013647381bb0935010e13e8308805f) (ReplayFast.packedGroup 6 0x3c00c8037000e00e413c8977005a154403880030c6d003e2d6800b0bae002400c8037000e00142e1814110ea11a421a887911c2137a002c057000a210c0288016801300242e185a5003200ea004c007003200dc004804500a2012c00b800f00ae01f2004c009015e001c34f86a1001a014a004c009003602bc00c8037000e004c2e980510f69004e3d8801300ca1d52009c03d003d0026009801b015e009c00c8037000e00a43be809f11ce04ac454832700da002403585d300a21d5a014c007003200a2013c0af003200dc00380390efa041c3aa401b815e001c01887ae803301e400c8057004e075c1f183e511f2010c00d402783ae015c1f28027007e23fa013c019096e017a008c0110b9200ac2d7401980ee015c03d805700f20064012853a8033009c02b80790066006408e4033804e006c02b807901da227c11b832d064a02e200cc077010a01ec02d8061022e0f3c00c4017809e174a007c0d50c0d003606d8077002e00cc007800d113e01a4192821b0536011a00bc017037500c63d880310f6d002603b8067050e002401740218042016201ec07700ce00f2021c221023d008602188610042216a021c2250062010a013c05d010601fc10f821d00c6009a02cc05910bd01760eb808300ae01741f182b900bd014e3d787b500a61eda02cc85700a62172021c8590086215a013c087050e044c02c4009804e002202ec05d0011016e02d8008810f2624004406180c2002202cc059001100ce0198008808f011c0044015802a0022002c005001102160968008810304bc004407d9216002203dc7a7001101e6446800880ef0bec004406785ea002202bc4050011012617f800880830c5c004402f862a0022015c09b0b45006e132802a8013006c004402d80721d7200cc019113d004e0208621012a17d2005c00b031e004a014c1070ef9004e0148279002617d431b80a9017602543104013801600a40098067005a17b449a842910ea039405a862c805b09e40548041017500a600580b50b8616fc00980a100cd009e18980e0802f015c14e8325004e005c44f4027864e09c2011c827108601243b4400b8506001e140800b004e001c05183a30f29002e14080090502009c0058037005200bc0168023001600dc0e881fb08d20e8c48183ad086e0f72016c02703b2004c03b802d00ce0ee4061407792860e641ff40758ef21dec021877280d701ac03a8049003a1f1203ac7c300aa1f22035c8a9064a227c035407380e61e8c3cf80210f3501ce039879900621e72039c04300a61e5a036c08d04e101ae3d88065809a1eda031c3250469018606487e880bf017c416883f0042208a02fc05f0086014c40e405f905600c4410405d8fd20b8c064876b0359016e17d82bd010a0b8c18a405985ea25ba024c25100910156129804880a7093c024405185a20122026c24b0091010e1238048806308fc0244021847a012200ec25b0091000e00e800280270084009840307961fa402180c900d622341b14021809a0024018803703a207e42358879004101360eb8401122d012e16b804880870bec021403980ea0122016c02d007100d608b8034805700ac024c64f0c3a2534330403b898600da01ac03b006d00a6014895d03e100ce10f89910439001e0208007006900563d380d6800f0054003809b0065005604c80950029011e02380d88023010400880950be1011e0608047130d010e23c83148077017401d80fd02161f9201dc76502021d6a003c0070b9900e6003862e806b001c3114033800e16a200ac0070bed002e0058067000a001c32e800b00ce001400580670066259400380150cb900ce4a58021800e25e200dc007006a2534335400b8016006c003863f000e00cc0048021000e00e433a4033801600e420682e103aa051407481ef12ae018c0ef88c90066070c06283b90076001c338403b800e0a14482829709920b2426b811d07e6020c3324039800e009c004800b12c2230426c830503e61a7420080df014e01941c5894311920ee43388007076200d40bf814d115a01543234035800e18a2016c0070c8e22cc30a4021810e1932005c02d004200d44468405025a0ba4005804d1086209c1f8828d0c0d00d6010802f800e182a010c021006a001c31f8021005a00bc01ac405111a04b4174800a805f00740134021805a0084017801d080a223405788430f8203541648634805f001c31f802d003a008601085d1050a0ec448284cf090a22342e382c9052a08442e44021800e00bc01681230bb216e427c85db050a241426484d109aa135c23f8451082a0fd41f9838d071e0eec2d9817f03ee117c0cd81890042017c0448383011500be003818f0ba900b60048405111a04b4174800b0b8619641d886310ca6063430c4029800e02a431f4027800e1752011c0070ce9002632e8007800e002401b401192f6185a005c0431191001e07d80068013002c004861880170024005803b0101002e32980098012188411c8049061900264a6800b002200244b28015875a0fc2004c0090c0602742e5801d0155004600a80110016008c0688026802b019c0088015004607ec234887501ca0164315801d0b7900464a6801080472534011809d0cdd008e0478666802b00540048067005a07ec2348471091e008c4b9830a80470054004800b00ce00a401681fb08d2))) (q (ReplayFast.packedGroup 2 0x202000c3a3000205ec00c8007020e000c0248037005e019c00f83e30ed601cc01081d100210006003800302520e8c0008023001a01d2001c003000e006401b800f007209e43008005002602f2002c019006e001c00280088007003c0058003021a006401b8007007209e405e865f0027107c23781fa8007) (q (ReplayFast.packedGroup 1 0x1c00c8037000200e4037805700f6005406380350016002401287dd00aa1f62005c01d0fa1002602b87dd07ba013411b87da80030004002c00300ae) (ReplayFast.packedGroup 0 0xae01040018049000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13264 : (runProg 6 (evenMask 217) (s13264,get4 s13264 0) p13264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h16 h26 h31 h39 h46 h47 h56 h62 h64 h80 h84 h88 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1246 84) 88) 120)
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s13264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7413 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 (R u120 Z3295 120) 124),(R (R (R Z5260 u39 39) u96 96) u103 103)⟩,⟨Z182,(R u120 Z2073 120),Z3672,Z5968⟩,⟨Z569,(R u109 Z2420 109),Z4075,(R Z6376 u108 108)⟩,⟨(R u29 Z1057 29),(R u62 Z2751 62),(R Z4596 u102 102),(R (R Z6917 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1762,Z3399,(R (R (R (R Z5473 u39 39) u86 86) u102 102) u103 103)⟩,⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z2180,Z3767,(R (R Z6112 u16 16) u80 80)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u49 Z2502 49),(R (R Z4159 u39 39) u103 103),Z6524⟩,⟨(R u26 Z1321 26),(R u120 (R u88 Z2882 88) 120),(R Z4744 u72 72),(R Z7009 u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1822,Z3495,(R (R (R Z5565 u39 39) u87 87) u103 103)⟩,⟨(R u1 Z408 1),(R Z2239 u108 108),Z3857,Z6256⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u49 Z2527 49),Z4251,Z6616⟩,⟨Z1408,Z3018,(R (R (R Z4850 u72 72) u96 96) u102 102),(R (R (R Z7081 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7712 u108 108) u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1857,Z3591,(R (R (R Z5753 u39 39) u102 102) u103 103)⟩,⟨Z519,(R u109 Z2313 109),Z3886,(R (R Z6316 u16 16) u80 80)⟩,⟨(R (R Z934 u86 86) u90 90),(R u113 Z2612 113),(R (R (R Z4524 u39 39) u96 96) u103 103),(R (R Z6784 u16 16) u80 80)⟩,⟨(R u93 Z1488 93),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R (R (R Z5004 u39 39) u96 96) u103 103),(R (R Z7294 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7418 u16 16) u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u113 (R u65 Z1701 65) 113),Z3320,(R (R Z5286 u39 39) u103 103)⟩,⟨(R u1 Z201 1),(R u109 Z2121 109),Z3730,Z5992⟩,⟨Z579,(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z4086 u102 102),Z6408⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R Z4628 u39 39) u103 103),(R (R Z6936 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7453 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1788 u39 39),Z3451,(R (R (R Z5483 u39 39) u86 86) u103 103)⟩,⟨Z308,(R Z2185 u108 108),Z3794,Z6184⟩,⟨(R u109 (R u93 Z660 93) 109),(R u113 Z2510 113),(R Z4194 u86 86),(R Z6544 u108 108)⟩,⟨(R (R u26 Z1328 26) u30 30),(R u113 Z2927 113),(R Z4763 u72 72),(R (R Z7068 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1827,Z3503,(R Z5679 u102 102)⟩,⟨Z472,Z2244,Z3873,Z6284⟩,⟨(R Z773 u80 80),(R u113 Z2553 113),(R (R (R Z4338 u39 39) u86 86) u103 103),(R Z6648 u108 108)⟩,⟨Z1413,(R u124 Z3028 124),(R (R (R (R Z4868 u39 39) u72 72) u102 102) u103 103),(R (R Z7152 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7770 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1870 u108 108) u116 116),Z3614,(R (R (R Z5790 u39 39) u102 102) u103 103)⟩,⟨Z544,(R u109 Z2318 109),(R Z3979 u72 72),(R (R (R Z6325 u16 16) u80 80) u116 116)⟩,⟨(R Z959 u20 20),(R u113 Z2617 113),(R (R Z4558 u39 39) u103 103),(R (R (R Z6792 u16 16) u64 64) u80 80)⟩,⟨(R u93 Z1497 93),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5094 u39 39) u86 86) u103 103),Z7323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1723,Z3335,(R (R Z5424 u86 86) u87 87)⟩,⟨Z244,Z2152,Z3741,(R Z6008 u116 116)⟩,⟨(R Z586 u16 16),Z2469,Z4099,(R Z6428 u116 116)⟩,⟨Z1167,(R (R Z2810 u39 39) u56 56),(R (R Z4646 u39 39) u103 103),(R (R Z6943 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7459 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1812 u103 103),Z3458,(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103)⟩,⟨(R (R (R Z351 u72 72) u87 87) u103 103),Z2197,Z3811,(R Z6212 u116 116)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R u113 Z2517 113),(R Z4219 u102 102),(R Z6576 u108 108)⟩,⟨Z1370,(R u62 (R u26 Z2965 26) 62),(R (R (R (R Z4805 u39 39) u72 72) u86 86) u103 103),(R (R Z7073 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7486 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1833,Z3531,(R Z5716 u96 96)⟩,⟨Z498,Z2251,Z3877,(R (R Z6296 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2575,(R (R (R Z4389 u39 39) u87 87) u103 103),Z6704⟩,⟨(R u26 Z1425 26),(R u124 Z3035 124),(R (R (R Z4876 u39 39) u72 72) u103 103),(R (R (R Z7196 u16 16) u80 80) u116 116)⟩⟩,⟨⟨Z146,(R (R Z1920 u102 102) u103 103),Z3618,(R (R Z5818 u39 39) u103 103)⟩,⟨Z551,(R u109 Z2325 109),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z6337 u16 16) u80 80)⟩,⟨(R u84 Z1018 84),(R (R Z2651 u20 20) u56 56),Z4564,Z6848⟩,⟨(R u93 Z1592 93),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z5139 u96 96) u102 102),(R (R Z7402 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7442 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1753,Z3352,(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103)⟩,⟨Z263,(R Z2161 u46 46),Z3762,Z6024⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z2487 u80 80) u108 108),Z4123,Z6496⟩,⟨(R u29 (R u26 Z1260 26) 29),(R u120 Z2874 120),Z4671,(R Z6994 u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7463 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1817 u103 103),Z3465,(R (R Z5552 u87 87) u102 102)⟩,⟨Z366,Z2235,Z3850,(R (R Z6236 u16 16) u80 80)⟩,⟨(R Z720 u80 80),(R u49 Z2523 49),Z4227,Z6596⟩,⟨(R Z1383 u31 31),Z2999,(R (R Z4821 u72 72) u87 87),(R (R Z7077 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7690 u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1837,Z3574,(R (R (R Z5725 u39 39) u96 96) u103 103)⟩,⟨(R Z509 u90 90),Z2260,Z3881,(R (R Z6310 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2579 49),(R (R Z4518 u96 96) u102 102),(R (R Z6749 u16 16) u80 80)⟩,⟨(R u29 Z1477 29),(R u124 Z3085 124),(R Z4884 u72 72),(R Z7250 u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z2030,Z3642,Z5942⟩,⟨Z562,(R u109 Z2362 109),(R Z4029 u72 72),(R (R (R Z6348 u16 16) u64 64) u80 80)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R u49 Z2682 49),(R (R (R Z4591 u39 39) u102 102) u103 103),(R (R Z6868 u64 64) u108 108)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z3259,(R (R Z5165 u39 39) u103 103),(R (R Z7408 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7414 u16 16) u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u124 Z3296 124),(R (R (R Z5277 u39 39) u102 102) u103 103)⟩,⟨(R u84 Z187 84),(R (R (R Z2078 u72 72) u102 102) u103 103),Z3675,Z5976⟩,⟨Z573,(R u109 Z2421 109),(R Z4079 u96 96),Z6388⟩,⟨(R u93 Z1088 93),(R u62 Z2752 62),(R Z4619 u102 102),(R (R Z6932 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1763 u102 102),Z3427,(R (R Z5476 u86 86) u102 102)⟩,⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z2182,Z3769,(R (R Z6173 u16 16) u80 80)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u49 Z2505 49),Z4163,Z6528⟩,⟨(R u26 Z1322 26),(R u120 (R u88 Z2886 88) 120),(R (R Z4757 u72 72) u96 96),(R (R Z7016 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1823,Z3496,(R (R Z5654 u96 96) u102 102)⟩,⟨(R u65 Z434 65),(R Z2240 u108 108),Z3861,Z6260⟩,⟨Z768,(R u49 Z2529 49),(R (R Z4314 u86 86) u87 87),(R (R Z6632 u108 108) u116 116)⟩,⟨Z1409,(R Z3020 u60 60),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R Z7130 u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7733,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1865 u108 108) u116 116),Z3594,(R Z5760 u102 102)⟩,⟨Z522,(R u109 Z2314 109),(R (R Z3943 u39 39) u103 103),(R (R Z6320 u16 16) u80 80)⟩,⟨Z936,(R u113 Z2613 113),(R Z4527 u96 96),(R (R Z6785 u16 16) u80 80)⟩,⟨(R u93 Z1489 93),(R u124 (R (R Z3103 u108 108) u116 116) 124),(R (R (R Z5021 u39 39) u102 102) u103 103),(R (R Z7298 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7419 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3325,(R (R Z5287 u39 39) u103 103)⟩,⟨(R u65 Z221 65),Z2136,Z3733,Z5996⟩,⟨Z580,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z4091 u39 39) u103 103),Z6412⟩,⟨(R (R Z1117 u24 24) u30 30),Z2787,(R (R Z4630 u39 39) u103 103),(R (R Z6938 u16 16) u80 80)⟩⟩,⟨⟨⟨Z35,(R (R (R Z7454 u16 16) u80 80) u108 108),Z35,Z35⟩,Z1789,Z3452,(R (R Z5523 u87 87) u102 102)⟩,⟨(R (R Z347 u72 72) u87 87),(R Z2186 u108 108),Z3799,Z6192⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2511 113),(R Z4211 u96 96),(R Z6548 u116 116)⟩,⟨Z1360,(R u113 Z2933 113),(R (R Z4775 u72 72) u102 102),(R (R Z7069 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,(R (R Z7480 u16 16) u80 80),Z88,Z88⟩,Z1828,Z3505,(R (R Z5680 u39 39) u103 103)⟩,⟨(R u26 Z475 26),Z2246,Z3874,Z6288⟩,⟨(R Z774 u80 80),(R u113 Z2556 113),(R (R (R Z4339 u39 39) u86 86) u103 103),(R Z6664 u116 116)⟩,⟨(R u26 Z1414 26),(R u124 Z3031 124),(R (R Z4869 u72 72) u102 102),(R (R Z7173 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7781 u64 64) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1871,Z3615,(R (R (R Z5791 u39 39) u102 102) u103 103)⟩,⟨Z545,(R u109 Z2320 109),(R (R Z3991 u72 72) u86 86),(R (R (R Z6326 u16 16) u80 80) u116 116)⟩,⟨(R Z960 u20 20),(R Z2626 u116 116),(R (R Z4559 u39 39) u103 103),Z6809⟩,⟨(R u93 Z1498 93),(R u109 (R u93 Z3151 93) 109),(R Z5101 u86 86),(R (R Z7398 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7435 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1735,Z3337,(R (R Z5443 u86 86) u96 96)⟩,⟨Z247,Z2156,Z3756,Z6012⟩,⟨Z593,Z2475,Z4119,Z6436⟩,⟨(R (R Z1169 u24 24) u31 31),(R u120 Z2815 120),(R (R Z4647 u39 39) u103 103),(R (R Z6944 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1813 u103 103),Z3460,(R (R Z5541 u87 87) u96 96)⟩,⟨Z354,Z2198,Z3821,Z6224⟩,⟨Z714,(R u113 Z2519 113),(R (R Z4222 u39 39) u103 103),(R Z6580 u116 116)⟩,⟨Z1375,(R u124 Z2975 124),(R (R Z4808 u72 72) u86 86),(R (R Z7074 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1834,Z3536,(R (R (R (R Z5717 u39 39) u96 96) u102 102) u103 103)⟩,⟨Z503,Z2253,Z3878,(R (R Z6300 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2576 49),(R (R (R Z4390 u39 39) u87 87) u103 103),(R (R Z6716 u16 16) u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z3044,(R (R (R Z4877 u39 39) u72 72) u103 103),(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨Z148,Z1943,Z3619,(R (R Z5823 u39 39) u103 103)⟩,⟨Z556,(R u109 Z2328 109),(R Z4023 u72 72),(R (R Z6338 u16 16) u80 80)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z2652 u20 20) u60 60),Z4567,(R Z6855 u64 64)⟩,⟨(R u93 Z1595 93),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z5140 u39 39) u96 96) u103 103),(R (R Z7403 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1759 u102 102),Z3357,(R (R Z5463 u86 86) u96 96)⟩,⟨Z267,Z2170,Z3763,(R Z6074 u108 108)⟩,⟨(R Z615 u108 108),(R u49 Z2490 49),(R Z4134 u87 87),Z6500⟩,⟨(R u26 Z1309 26),(R u120 (R u88 Z2875 88) 120),Z4672,(R Z6995 u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7464 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1818,Z3467,(R (R (R Z5559 u39 39) u87 87) u103 103)⟩,⟨(R (R Z377 u16 16) u24 24),(R Z2236 u108 108),Z3854,Z6240⟩,⟨(R Z721 u80 80),(R u49 Z2524 49),Z4230,(R Z6600 u64 64)⟩,⟨Z1394,Z3011,(R (R Z4838 u72 72) u96 96),(R (R Z7078 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7691 u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1838,Z3575,(R (R (R Z5726 u39 39) u96 96) u103 103)⟩,⟨(R Z510 u90 90),(R Z2266 u60 60),Z3882,(R (R Z6312 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2586 49),(R (R Z4519 u96 96) u102 102),(R (R Z6764 u16 16) u80 80)⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R u124 Z3091 124),(R Z4897 u72 72),(R Z7258 u108 108)⟩⟩,⟨⟨(R Z166 u20 20),Z2043,Z3647,Z5946⟩,⟨Z565,(R u109 Z2409 109),Z4051,Z6360⟩,⟨(R u88 (R u84 Z1032 84) 88),Z2731,(R (R (R Z4592 u39 39) u102 102) u103 103),(R (R Z6873 u64 64) u116 116)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z3260,(R (R Z5166 u39 39) u103 103),(R (R Z7409 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7415 u16 16) u80 80),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u124 (R u120 Z3307 120) 124),(R Z5284 u102 102)⟩,⟨(R Z189 u72 72),(R u45 Z2084 45),Z3710,Z5980⟩,⟨Z574,(R u109 Z2424 109),Z4083,Z6392⟩,⟨Z1102,(R u62 Z2754 62),(R (R Z4623 u39 39) u103 103),(R (R Z6933 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7451 u16 16) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1765,Z3430,(R (R Z5480 u86 86) u102 102)⟩,⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z2183 u108 108),Z3773,(R (R Z6176 u16 16) u80 80)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u113 Z2506 113),Z4167,Z6536⟩,⟨(R u26 Z1323 26),(R u49 Z2895 49),(R (R (R Z4760 u39 39) u72 72) u103 103),(R (R Z7021 u64 64) u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1824,Z3498,(R (R (R Z5672 u39 39) u102 102) u103 103)⟩,⟨Z459,Z2241,Z3866,(R Z6268 u108 108)⟩,⟨(R Z771 u80 80),(R u49 Z2530 49),(R Z4322 u86 86),(R Z6636 u108 108)⟩,⟨Z1410,(R Z3023 u60 60),(R (R Z4858 u72 72) u96 96),(R Z7131 u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7742 u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1868 u108 108) u116 116),Z3595,Z5782⟩,⟨Z531,(R u109 Z2315 109),(R Z3975 u72 72),(R (R (R Z6321 u16 16) u80 80) u108 108)⟩,⟨Z954,(R u113 Z2615 113),(R Z4531 u96 96),(R (R (R Z6786 u16 16) u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R u124 (R (R Z3104 u108 108) u116 116) 124),(R (R Z5065 u39 39) u103 103),(R (R (R Z7300 u16 16) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7420 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3328,(R (R Z5291 u39 39) u103 103)⟩,⟨(R u65 Z227 65),Z2150,Z3735,Z6000⟩,⟨Z581,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z4092 u39 39) u103 103),Z6416⟩,⟨(R (R Z1119 u24 24) u30 30),Z2802,(R (R Z4631 u39 39) u103 103),(R (R (R Z6939 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1799,Z3455,(R (R (R Z5524 u39 39) u87 87) u103 103)⟩,⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R Z2188 u108 108),Z3800,Z6200⟩,⟨Z671,(R u113 Z2512 113),Z4215,Z6564⟩,⟨Z1368,Z2946,(R (R (R Z4776 u39 39) u72 72) u103 103),(R (R Z7071 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7481 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1830,Z3506,(R (R Z5682 u39 39) u103 103)⟩,⟨(R u26 Z478 26),Z2247,Z3875,(R Z6292 u64 64)⟩,⟨Z776,(R u113 Z2557 113),(R Z4367 u86 86),(R Z6668 u116 116)⟩,⟨(R u26 Z1416 26),(R u124 Z3032 124),(R (R Z4871 u72 72) u102 102),(R (R Z7189 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7797 u108 108) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1894 u39 39),Z3616,(R (R (R Z5795 u39 39) u102 102) u103 103)⟩,⟨Z547,(R u109 Z2322 109),(R Z4011 u72 72),(R (R (R Z6328 u16 16) u80 80) u116 116)⟩,⟨(R Z988 u87 87),(R (R Z2649 u56 56) u60 60),(R (R Z4560 u39 39) u103 103),Z6840⟩,⟨(R u93 Z1499 93),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R (R Z5107 u39 39) u87 87) u103 103),(R (R Z7400 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1736,Z3339,(R Z5449 u86 86)⟩,⟨Z261,(R Z2157 u46 46),Z3758,Z6016⟩,⟨Z594,(R (R Z2484 u80 80) u108 108),Z4120,Z6440⟩,⟨(R (R Z1172 u24 24) u31 31),(R u120 Z2818 120),Z4651,(R (R (R Z6945 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1814 u103 103),Z3462,(R (R (R Z5543 u39 39) u87 87) u103 103)⟩,⟨Z357,Z2199,Z3823,Z6228⟩,⟨(R Z718 u80 80),(R u113 Z2521 113),(R (R Z4223 u39 39) u103 103),Z6584⟩,⟨Z1380,(R u124 Z2986 124),(R (R Z4812 u72 72) u86 86),(R (R (R Z7075 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7605 u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1835,Z3540,(R (R Z5718 u96 96) u102 102)⟩,⟨(R Z506 u90 90),Z2255,Z3879,(R (R Z6308 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2577 49),(R (R Z4482 u39 39) u103 103),(R (R Z6733 u16 16) u80 80)⟩,⟨(R u124 Z1449 124),Z3051,(R (R (R Z4878 u39 39) u72 72) u103 103),(R (R Z7200 u16 16) u80 80)⟩⟩,⟨⟨Z159,(R Z1946 u46 46),Z3620,(R (R Z5831 u39 39) u103 103)⟩,⟨Z557,(R u109 Z2356 109),(R Z4024 u72 72),(R (R Z6340 u16 16) u80 80)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z2653 u20 20) u56 56) u60 60),Z4587,(R Z6856 u108 108)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R Z5157 u39 39) u102 102) u103 103),(R (R (R Z7405 u16 16) u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7444 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1760 u102 102),Z3359,(R (R (R Z5465 u39 39) u86 86) u103 103)⟩,⟨(R (R Z294 u72 72) u86 86),Z2171,Z3764,(R Z6076 u108 108)⟩,⟨(R (R Z616 u80 80) u108 108),(R u49 Z2492 49),Z4151,(R Z6508 u108 108)⟩,⟨(R u26 Z1311 26),(R u120 (R u88 Z2876 88) 120),Z4691,(R Z7002 u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7466 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1820,Z3488,(R (R (R Z5560 u39 39) u87 87) u103 103)⟩,⟨(R (R Z378 u16 16) u24 24),(R Z2237 u108 108),Z3855,Z6244⟩,⟨Z724,(R u49 Z2525 49),Z4231,(R Z6604 u108 108)⟩,⟨Z1406,Z3012,(R (R Z4840 u72 72) u102 102),(R (R Z7079 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7698 u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1845,Z3577,(R (R (R Z5727 u39 39) u96 96) u103 103)⟩,⟨(R Z511 u90 90),(R Z2267 u60 60),Z3883,(R (R Z6313 u16 16) u80 80)⟩,⟨(R u26 Z901 26),(R u49 Z2590 49),(R (R (R Z4522 u39 39) u96 96) u103 103),Z6766⟩,⟨(R u93 Z1484 93),(R u124 (R (R Z3099 u108 108) u116 116) 124),(R (R (R Z4958 u39 39) u86 86) u103 103),(R (R Z7272 u108 108) u116 116)⟩⟩,⟨⟨(R Z167 u20 20),Z2045,Z3649,Z5956⟩,⟨Z567,(R u109 Z2411 109),Z4054,Z6366⟩,⟨(R (R u84 Z1039 84) u116 116),(R u62 Z2742 62),(R Z4594 u102 102),(R (R Z6886 u16 16) u80 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3261,(R (R (R Z5214 u39 39) u86 86) u103 103),(R (R (R Z7410 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u113 (R u65 Z1695 65) 113),Z3318,(R (R Z5285 u39 39) u103 103)⟩,⟨Z194,(R u109 Z2110 109),Z3729,Z5988⟩,⟨Z575,Z2435,Z4084,Z6396⟩,⟨Z1114,(R Z2757 u56 56),(R (R Z4627 u39 39) u103 103),(R (R Z6935 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1786 u39 39),Z3434,(R (R (R Z5481 u39 39) u86 86) u103 103)⟩,⟨Z300,(R Z2184 u108 108),Z3793,Z6180⟩,⟨(R u109 (R u93 Z654 93) 109),(R u113 Z2507 113),Z4188,Z6540⟩,⟨(R u26 Z1327 26),(R u113 Z2921 113),(R Z4761 u72 72),(R (R Z7053 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1826,Z3500,(R Z5675 u102 102)⟩,⟨(R u26 Z471 26),Z2243,Z3868,(R Z6272 u116 116)⟩,⟨(R Z772 u80 80),(R u49 Z2532 49),(R (R Z4327 u86 86) u96 96),(R Z6644 u108 108)⟩,⟨Z1411,(R u124 Z3026 124),(R (R (R Z4860 u39 39) u72 72) u103 103),(R Z7145 u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7753 u64 64) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1869 u108 108) u116 116),Z3613,(R (R (R Z5789 u39 39) u102 102) u103 103)⟩,⟨Z536,(R u109 Z2316 109),(R Z3976 u72 72),(R (R (R Z6324 u16 16) u80 80) u108 108)⟩,⟨(R Z957 u20 20),(R u113 Z2616 113),(R Z4551 u96 96),(R (R Z6791 u16 16) u80 80)⟩,⟨(R u93 Z1495 93),(R u109 (R u93 Z3147 93) 109),(R (R Z5091 u86 86) u96 96),(R (R Z7305 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7421 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1712,Z3331,(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103)⟩,⟨(R u65 Z233 65),Z2151,Z3739,(R Z6004 u108 108)⟩,⟨Z585,(R (R (R Z2461 u16 16) u46 46) u64 64),Z4095,(R Z6424 u108 108)⟩,⟨Z1161,Z2805,(R (R Z4632 u39 39) u103 103),(R (R (R Z6940 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7456 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1800,Z3456,(R Z5527 u87 87)⟩,⟨(R (R (R Z350 u72 72) u87 87) u103 103),Z2189,Z3810,(R Z6208 u108 108)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R u113 Z2514 113),(R Z4218 u102 102),(R Z6568 u64 64)⟩,⟨Z1369,(R u62 (R u26 Z2953 26) 62),(R (R (R Z4802 u72 72) u86 86) u96 96),(R (R Z7072 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7484 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1832,Z3527,(R (R (R Z5709 u39 39) u96 96) u103 103)⟩,⟨Z492,Z2249,Z3876,(R (R Z6293 u16 16) u80 80)⟩,⟨Z830,(R u113 Z2558 113),(R (R Z4386 u87 87) u102 102),Z6692⟩,⟨Z1419,(R u124 Z3033 124),(R (R Z4875 u72 72) u102 102),(R (R (R Z7195 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨Z141,(R Z7799 u108 108),Z141,Z141⟩,(R u109 Z1917 109),Z3617,(R Z5796 u102 102)⟩,⟨Z548,(R u109 Z2323 109),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z6332 u16 16) u80 80)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R (R Z2650 u20 20) u56 56) u60 60),Z4563,(R Z6842 u116 116)⟩,⟨(R u93 Z1591 93),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z5130 u39 39) u103 103),(R (R Z7401 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7441 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1752,Z3351,(R (R (R Z5455 u86 86) u96 96) u102 102)⟩,⟨Z262,(R Z2159 u46 46),Z3759,Z6020⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z2486 u80 80) u108 108),Z4122,Z6444⟩,⟨(R u29 (R u26 Z1255 26) 29),(R u120 (R u88 Z2870 88) 120),Z4656,Z6992⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1815,Z3464,(R (R (R (R Z5551 u39 39) u87 87) u102 102) u103 103)⟩,⟨Z360,Z2230,Z3830,(R (R Z6234 u16 16) u80 80)⟩,⟨(R Z719 u80 80),Z2522,(R (R Z4224 u39 39) u103 103),Z6592⟩,⟨(R Z1381 u31 31),(R (R Z2997 u90 90) u126 126),(R (R (R Z4815 u72 72) u87 87) u96 96),(R (R (R Z7076 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7688,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1836,Z3564,(R (R Z5724 u96 96) u102 102)⟩,⟨(R Z508 u90 90),Z2257,Z3880,(R (R Z6309 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 Z2578 49),(R Z4515 u96 96),(R Z6741 u108 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R u124 Z3079 124),(R (R (R Z4882 u39 39) u72 72) u103 103),(R (R (R Z7201 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1949 u46 46),Z3633,Z5938⟩,⟨Z559,(R u109 Z2359 109),(R Z4027 u72 72),(R (R Z6341 u16 16) u80 80)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z4589 u39 39) u102 102) u103 103),(R Z6857 u116 116)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z3258,(R Z5160 u102 102),(R (R Z7406 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7445 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1761 u102 102),Z3395,(R Z5472 u86 86)⟩,⟨(R (R Z295 u72 72) u102 102),Z2179,Z3765,(R (R Z6110 u16 16) u80 80)⟩,⟨(R (R Z617 u80 80) u108 108),(R u49 Z2497 49),Z4152,(R Z6512 u116 116)⟩,⟨(R u26 Z1316 26),(R u120 (R u88 Z2881 88) 120),(R Z4733 u72 72),(R Z7003 u116 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1821,Z3489,(R (R (R Z5561 u39 39) u87 87) u103 103)⟩,⟨(R (R Z379 u16 16) u24 24),(R Z2238 u108 108),Z3856,Z6252⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u49 Z2526 49),Z4234,(R Z6608 u116 116)⟩,⟨Z1407,Z3017,(R (R (R Z4841 u39 39) u72 72) u103 103),(R (R Z7080 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7699 u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1848,Z3589,(R (R (R Z5731 u39 39) u96 96) u103 103)⟩,⟨Z512,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z3885,(R (R Z6314 u16 16) u80 80)⟩,⟨(R Z906 u20 20),(R u49 Z2591 49),(R (R (R Z4523 u39 39) u96 96) u103 103),Z6770⟩,⟨(R u93 Z1485 93),(R u124 (R Z3101 u108 108) 124),Z4992,(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨(R u84 Z181 84),Z2048,Z3668,Z5960⟩,⟨Z568,(R u109 Z2412 109),Z4055,Z6368⟩,⟨(R u29 Z1044 29),(R u62 Z2743 62),(R Z4595 u102 102),(R (R Z6902 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3263,(R Z5249 u102 102),(R (R Z7412 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13264 ok13264)
