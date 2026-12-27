import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s22674 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783720904101576748) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 12885426230) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249052440094493458444) (lf 108863999754296) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1067481769849749676)) (node (node (lf 6198790635083801870468) (lf 1597518) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234853) (lf 6124994647185017716744) (lf 7315234853) (lf 7315234853)) (lf 9003002018649834406036) (lf 1711436585126035516)) (node (node (lf 114908697059465) (lf 7084360455804573614104) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 134149948997646) (lf 134702322458773) (lf 134702322458773)) (lf 761931) (lf 3522869)) (node (node (lf 48929945346057) (lf 95668786282536) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107757) (lf 118758396592166) (lf 8389107757) (lf 8389107757)) (lf 1990887) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 11678277678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1135030259721961526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197556239) (lf 129755660517446) (lf 61028197556239) (lf 61028197556239)) (lf 16309182643)) (node (node (lf 3020038157) (lf 684626313432203280) (lf 3020038157) (lf 3020038157)) (node (lf 61026049810471) (lf 9002749773083725561864) (lf 61026049810471) (lf 61026049810471)) (lf 103367511432038389123694614) (lf 3162371)) (node (node (lf 1677893651) (lf 112160387203096) (lf 1677893651) (lf 1677893651)) (node (lf 1515577) (lf 1212436) (lf 1515577) (lf 1515577)) (lf 6241820749) (lf 3342663)) (node (node (lf 119309428007063) (lf 9298113868637915480104) (lf 119309428007063) (lf 119309428007063)) (node (lf 516143) (lf 1900648) (lf 516143) (lf 516143)) (lf 16443613413) (lf 10939924496))) (node (node (node (lf 1543626759) (lf 123156241842230) (lf 1543626759) (lf 1543626759)) (node (lf 57727112224777) (lf 14362001480) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395921) (lf 8560226107782356140102) (lf 53331750395921) (lf 53331750395921)) (lf 1135041812513980628)) (node (node (lf 1171471) (lf 9664118800) (lf 1171471) (lf 1171471)) (node (lf 4362461225) (lf 8560181037701221892104) (lf 4362461225) (lf 4362461225)) (lf 9076798002144061571222) (lf 3277079)) (node (node (lf 117110136283269) (lf 94568603549726) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 101165136543766) (lf 4362543129) (lf 4362543129)) (lf 6510338079) (lf 3391835)) (node (node (lf 1302559) (lf 8264952088618760306734) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 134154915053656) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 963853888912908312))) (node (node (node (lf 7305658333200028598407) (lf 117653516124227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 138552693194836) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14430134419) (lf 16577773782)) (node (node (lf 6420178585566483398790) (lf 7895918115857467949080) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 134149814779916) (lf 1482805) (lf 1482805)) (lf 48933972287513) (lf 3522847)) (node (node (lf 118207768879251) (lf 954849988058873886) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414164371881738282) (lf 8560262110191096102934) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1585320401457315920) (lf 3375481)) (node (node (lf 417827) (lf 123156980039726) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 129753378816036) (lf 48933166964745) (lf 48933166964745)) (lf 15906726059) (lf 954852741804097566)))) (node (node (node (node (lf 1204357) (lf 107213927022636) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 112155421147190) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 130854232637496) (lf 130306155323595) (lf 130306155323595)) (lf 7449960527)) (node (node (lf 756688309946753158) (lf 15033172003) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 130303739076749) (lf 90169080578056) (lf 130303739076749) (lf 130303739076749)) (lf 1761367) (lf 1139544861982818492)) (node (node (lf 114358941237384) (lf 98966247473176) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002839869819446395028) (lf 7674593210272011567118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1558297154291384394) (lf 3359035)) (node (node (lf 48932092846101) (lf 9297969753449839362088) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123837) (lf 134151559610406) (lf 16980123837) (lf 16980123837)) (lf 1925315) (lf 13086818339))) (node (node (node (lf 2483134469) (lf 107214463893556) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 954868679756595264) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 118761215164496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389566549)) (node (node (lf 95117487743115) (lf 6198817656675055681552) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971431) (lf 7969741112153366380552) (lf 131403384971431) (lf 131403384971431)) (lf 135804653084887) (lf 3326211)) (node (node (lf 3556974613) (lf 1134990677303214104) (lf 3556974613) (lf 3556974613)) (node (lf 3825655861) (lf 6789149498030877360148) (lf 3825655861) (lf 3825655861)) (lf 761933) (lf 3457359)) (node (node (lf 119309428007049) (lf 95669054717996) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819226783) (lf 2015350) (lf 12819226783) (lf 12819226783)) (lf 7047274567) (lf 756694357796782104))) (node (node (node (lf 4764917767) (lf 1597494) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335525) (lf 116561923440716) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027423888) (lf 9076870049835984470086) (lf 14027423888) (lf 14027423888)) (lf 9298262528114529304756)) (node (node (lf 43432789794827) (lf 954842291477479440) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362444817) (lf 9076770936559321677832) (lf 4362444817) (lf 4362444817)) (lf 5973401685) (lf 3490073)) (node (node (lf 7822230218758660702340) (lf 8264925058224903012382) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973658265) (lf 118757322850326) (lf 101716973658265) (lf 101716973658265)) (lf 778319) (lf 3375457)) (node (node (lf 1288081174635470862) (lf 963865983540707374) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217785703672605851654) (lf 135255903092846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959) (lf 1134996726496591896))) (node (node (node (lf 40133852274697) (lf 589891) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251147) (lf 76974940848136) (lf 3020251147) (lf 3020251147)) (lf 64327403610133) (lf 7986815065)) (node (node (lf 783713206245908614) (lf 7822176175558769311768) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93089501971846011145191444) (lf 8707691942095406694412) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510288921) (lf 3309861)) (node (node (lf 118208171532435) (lf 8265060166213724373022) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 101166076067876) (lf 1564851) (lf 1564851)) (lf 15101321425) (lf 3187075)) (node (node (lf 1466531) (lf 12080037940) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 7969822193439333613606) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 1135019264605519926) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1062970472298815690) (lf 9076770962947600744504) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16040935598)) (node (node (lf 11476770955) (lf 16912449603) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 114358336749576) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 47834326425623) (lf 1720439936224313406)) (node (node (lf 10134659219) (lf 83568118644760) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 118756785979406) (lf 65424767508519) (lf 65424767508519)) (lf 1827027) (lf 3375425)) (node (node (lf 84628054252196339615170568) (lf 963862685005824040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 118759604551736) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 774708755769425936))) (node (node (node (lf 11074084997) (lf 12080021539) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 123158187999296) (lf 2751782921) (lf 2751782921)) (node (lf 44535523156041) (lf 135253889826896) (lf 44535523156041) (lf 44535523156041)) (lf 68727329169461)) (node (node (lf 112709673787525) (lf 6420223621556246741008) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780147877691534) (lf 108860778528776) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804250415255) (lf 3514795)) (node (node (lf 5704687637) (lf 9298122867041077215256) (lf 5704687637) (lf 5704687637)) (node (lf 31339772715033) (lf 108861583835156) (lf 31339772715033) (lf 31339772715033)) (lf 16980386013) (lf 3391829)) (node (node (lf 7969822186296669536392) (lf 105564659515436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575609) (lf 130855172161606) (lf 12953575609) (lf 12953575609)) (lf 7449927719) (lf 810737553325326360))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 14227767374) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 9076843038133824847960) (lf 1728595) (lf 1728595)) (lf 974935)) (node (node (lf 81605370723237347941498886) (lf 116557896908816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369129474180055056) (lf 78074720927756) (lf 1369129474180055056) (lf 1369129474180055056)) (lf 53332287348761) (lf 3473693)) (node (node (lf 17044108140563) (lf 86866250874910) (lf 17044108140563) (lf 17044108140563)) (node (lf 105565532881048) (lf 9076536757075279380502) (lf 105565532881048) (lf 105565532881048)) (lf 15101321375) (lf 3514795)) (node (node (lf 104464276177038) (lf 105564793733166) (lf 104464276177038) (lf 104464276177038)) (node (lf 117661100425350) (lf 8560036937906308562980) (lf 117661100425350) (lf 117661100425350)) (lf 15638249700) (lf 783715955963707422))) (node (node (node (lf 79791760605869319544422404) (lf 13691543628) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 8559928836122088685576) (lf 15772000427) (lf 15772000427)) (lf 134704738771155) (lf 7852597305)) (node (node (lf 1140973577) (lf 774702702415675416) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740181) (lf 129751768203276) (lf 101716973740181) (lf 101716973740181)) (lf 123709622509721) (lf 3326247)) (node (node (lf 963857191877664914) (lf 116558836432926) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548349) (lf 118758262374436) (lf 1548349) (lf 1548349)) (lf 1013431976714764496) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 112162266251316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 114360350015526) (lf 15772262603) (lf 15772262603)) (lf 68726792233005) (lf 92369915920424)))) (node (node (node (node (lf 1335435) (lf 864786790463569966) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 1008923970718318646) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062970472298815628) (lf 9076897063737167347768) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 7986896979)) (node (node (lf 909820592747806859) (lf 6420151563962208682000) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3154468903) (lf 130851011411976) (lf 3154468903) (lf 3154468903)) (lf 103366625961301253300994070) (lf 16913268928)) (node (node (lf 14161207443) (lf 7527136356769936703512) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8781587005880947834894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510321749) (lf 3522881)) (node (node (lf 101715094462613) (lf 1134999473396187176) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 135252279214136) (lf 4228309039) (lf 4228309039)) (lf 7852564517) (lf 79169669586960))) (node (node (node (lf 738671712145571973) (lf 10939383862) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 57727112241161) (lf 639048) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 134154915053656) (lf 44535523123217) (lf 44535523123217)) (lf 139104664461525)) (node (node (lf 918813498284261508) (lf 783705504831881232) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664227982) (lf 134149546344456) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804653068487) (lf 3244303)) (node (node (lf 117110136283283) (lf 756691603649003550) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 8560181044298291658772) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 3408215)) (node (node (lf 156136825323532) (lf 116559775957036) (lf 156136825323532) (lf 156136825323532)) (node (lf 581699) (lf 130855843250256) (lf 581699) (lf 581699)) (lf 16577798375) (lf 83567716098072))) (node (node (node (lf 13355835527) (lf 5235081283) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 1135030259721961550) (lf 128105521160329) (lf 128105521160329)) (lf 14430150867) (lf 135805928259798)) (node (node (lf 96216999387271) (lf 6420178589958019465240) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 108861046964236) (lf 12148170899) (lf 12148170899)) (lf 53332287332425) (lf 3408159)) (node (node (lf 30238650327047) (lf 10603642910) (lf 30238650327047) (lf 30238650327047)) (node (lf 516157) (lf 108861718052886) (lf 516157) (lf 516157)) (lf 12986944728738600517712) (lf 3342691)) (node (node (lf 999903581552427150) (lf 11677581358) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 48933703852103) (lf 8707691955289546227748) (lf 48933703852103) (lf 48933703852103)) (lf 15638249640) (lf 864777994370547742))) (node (node (node (lf 84122371432581) (lf 1135019269370642508) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 7674512142180183867400) (lf 1417261) (lf 1417261)) (lf 121510599237781) (lf 1693418338057388088)) (node (node (lf 5435957257) (lf 9297933715856727310360) (lf 5435957257) (lf 5435957257)) (node (lf 103916265447573) (lf 114358739402766) (lf 103916265447573) (lf 103916265447573)) (lf 123159866687640) (lf 3244337)) (node (node (lf 1253401) (lf 138549069316126) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 135250937036836) (lf 4094074925) (lf 4094074925)) (lf 1990885) (lf 3539325)) (node (node (lf 99517413499013) (lf 117659824472116) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 8560262118987189125158) (lf 1679437) (lf 1679437)) (lf 139104127590573) (lf 1008913530189774888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810742501865848876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1135012667535654966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688531386380) (lf 114361557975096) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1135037413930401964)) (node (node (lf 684626317392527492) (lf 14227767331) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234829) (lf 82472499068936) (lf 7315234829) (lf 7315234829)) (lf 1098997070630109332) (lf 14020088509751603462204)) (node (node (lf 114908697043081) (lf 810731500642664472) (lf 114908697043081) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 135249460641806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778323) (lf 3359031)) (node (node (lf 48932092846103) (lf 810740296735686696) (lf 48932092846103) (lf 48932092846103)) (node (lf 1024061) (lf 127554489745446) (lf 1024061) (lf 1024061)) (lf 1892547) (lf 3473791))) (node (node (node (lf 1409359877) (lf 11677491246) (lf 1409359877) (lf 1409359877)) (node (lf 1035920284480454790) (lf 16912449590) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028197523471) (lf 130855172161606) (lf 61028197523471) (lf 61028197523471)) (lf 1108019665060905138)) (node (node (lf 5167521805) (lf 7822104113566684741648) (lf 5167521805) (lf 5167521805)) (node (lf 61026049777679) (lf 9076536749378697986056) (lf 61026049777679) (lf 61026049777679)) (lf 119311441748167) (lf 3227907)) (node (node (lf 3556941843) (lf 9298077831044803428376) (lf 3556941843) (lf 3556941843)) (node (lf 35737953558581) (lf 118757188632596) (lf 35737953558581) (lf 35737953558581)) (lf 8389369941) (lf 3391821)) (node (node (lf 101715094446217) (lf 117659019165736) (lf 101715094446217) (lf 101715094446217)) (node (lf 516127) (lf 1933420) (lf 516127) (lf 516127)) (lf 15906676901) (lf 9664225296))) (node (node (node (lf 2617368583) (lf 442403) (lf 2617368583) (lf 2617368583)) (node (lf 7046897705) (lf 15033172040) (lf 7046897705) (lf 7046897705)) (node (lf 53331750363153) (lf 8560262136579375169606) (lf 53331750363153) (lf 53331750363153)) (lf 1135041812513980596)) (node (node (lf 25840603766799) (lf 1134986279256506384) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154452497) (lf 7969930263337716285448) (lf 3154452497) (lf 3154452497)) (lf 9076770979996205891734) (lf 3375385)) (node (node (lf 810731505810817156) (lf 783713200205316126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825541145) (lf 1228822) (lf 3825541145) (lf 3825541145)) (lf 6376054863) (lf 3490139)) (node (node (lf 1288063580368977934) (lf 98967723868206) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1728707) (lf 130857453863016) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 1008913529116033048))) (node (node (node (lf 1122313) (lf 117660831105096) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 123159664394326) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 8929188018558074372242) (lf 7986913385)) (node (node (lf 711647915559436422) (lf 86871619387416) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864357) (lf 6789140486433576091660) (lf 64325255864357) (lf 64325255864357)) (lf 5973385241) (lf 3178789)) (node (node (lf 87421443301511) (lf 963857187447832606) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 9076770944255903072278) (lf 1564861) (lf 1564861)) (lf 1585320401323098192) (lf 3408249)) (node (node (lf 1351843) (lf 138550143057966) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 8560262117887677497380) (lf 57729259986953) (lf 57729259986953)) (lf 16040943819) (lf 963859941058854942)))) (node (node (node (node (lf 1335429) (lf 1008900885470511148) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 963882476215304246) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 8560262128882793775160) (lf 114912724082829) (lf 114912724082829)) (lf 7449927759)) (node (node (lf 756688309946753156) (lf 15033172035) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 846771849111306380) (lf 91268592222216) (lf 846771849111306380) (lf 846771849111306380)) (lf 65426915254343) (lf 210014640652350)) (node (node (lf 114358941221000) (lf 864774695634255896) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857884217955877012) (lf 7969741115451901263886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 3391803)) (node (node (lf 48932092846089) (lf 864783491727278120) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 135251071254566) (lf 12685058221) (lf 12685058221)) (lf 1925283) (lf 123158389325859))) (node (node (node (lf 2483200005) (lf 918841538447507508) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 12885540928) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 127557308317776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566517)) (node (node (lf 112709673787531) (lf 711647910793822224) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971407) (lf 8560036922513145774088) (lf 131403384971407) (lf 131403384971407)) (lf 122610110881943) (lf 3416479)) (node (node (lf 5704458261) (lf 7896161310237346398232) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558569) (lf 101165002326036) (lf 35737953558569) (lf 35737953558569)) (lf 1024093) (lf 3277139)) (node (node (lf 828746454143238280) (lf 98967589650476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565935485086) (lf 114362497499206) (lf 105565935485086) (lf 105565935485086)) (lf 7047274535) (lf 774708756306296856))) (node (node (node (lf 4765048839) (lf 918839882200670272) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 117661435084876) (lf 92919941079177) (lf 92919941079177)) (node (lf 123159329734800) (lf 8560262142076933308496) (lf 123159329734800) (lf 123159329734800)) (lf 1135041811574325428)) (node (node (lf 25840603750407) (lf 9664266256) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362412049) (lf 9003056017858387312648) (lf 4362412049) (lf 4362412049)) (lf 48934106603545) (lf 3375389)) (node (node (lf 954862087049461892) (lf 95668115193886) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288604825) (lf 130851950936086) (lf 106115288604825) (lf 106115288604825)) (lf 6375989279) (lf 3408225)) (node (node (lf 10551960982613777367054) (lf 1008901980485500974) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217821735768159698950) (lf 135256305746036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870068535266164902) (lf 1135014318682636312))) (node (node (node (lf 40134926016521) (lf 1597512) (lf 40134926016521) (lf 40134926016521)) (node (lf 7181017131) (lf 78074452492296) (lf 7181017131) (lf 7181017131)) (lf 12544308438262711230546) (lf 7986815033)) (node (node (lf 783713206178758790) (lf 7895963151853741735960) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 108861046964236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5973286937) (lf 3162407)) (node (node (lf 118208171532423) (lf 112160789856286) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 1343524) (lf 1564843) (lf 1564843)) (lf 15101305049) (lf 3219847)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 8560118003799113007142) (lf 57730333745161) (lf 57730333745161)) (lf 68726792478797) (lf 774711505823563816)))) (node (node (node (node (lf 1335431) (lf 1135014320024813612) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 639030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990906280989769868) (lf 9003056044246666379320) (lf 990906280989769868) (lf 990906280989769868)) (lf 16040902830)) (node (node (lf 13624254603) (lf 16913031292) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 118756383326216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426781003799) (lf 16980385985)) (node (node (lf 12013707411) (lf 963853888912801816) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 127552879132686) (lf 65424767508503) (lf 65424767508503)) (lf 1827019) (lf 3408193)) (node (node (lf 10330573028832560988168) (lf 11274731560) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 127555697705016) (lf 4362592311) (lf 4362592311)) (lf 1876069) (lf 878297594512916496))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 138551351017536) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412365) (lf 127557845188696) (lf 53331750412365) (lf 53331750412365)) (lf 139104664576213)) (node (node (lf 112711552868493) (lf 756683907470262288) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 114358336749576) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804116164807) (lf 3547567)) (node (node (lf 83418980840614172431630340) (lf 123155503644696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655849) (lf 114359142055956) (lf 3825655849) (lf 3825655849)) (lf 14832804045) (lf 3424597)) (node (node (lf 972878684850667656) (lf 11543314476) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559225) (lf 135253218738246) (lf 12953559225) (lf 12953559225)) (lf 7986798631) (lf 878300893584719896))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 1008923970718318670) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 9076870059731589120088) (lf 5839167571) (lf 5839167571)) (lf 974903)) (node (node (lf 87420906365067) (lf 117657408552976) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 90169349013516) (lf 1466419) (lf 1466419)) (lf 5973401673) (lf 3490077)) (node (node (lf 30238650343447) (lf 918821190502891550) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716906541208) (lf 7305658333195195957270) (lf 101716906541208) (lf 101716906541208)) (lf 14967038111) (lf 3539297)) (node (node (lf 122056462221454) (lf 95662746697774) (lf 122056462221454) (lf 122056462221454)) (node (lf 126457193447558) (lf 9002758795676143108132) (lf 126457193447558) (lf 126457193447558)) (lf 128108541542568) (lf 878297595452440606))) (node (node (node (lf 84122371432583) (lf 13690830915) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 81372987424776) (lf 11745452171) (lf 11745452171)) (lf 119311307530389) (lf 7852466233)) (node (node (lf 5435957263) (lf 774702703623634968) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025331) (lf 91268994875406) (lf 134702591025331) (lf 134702591025331)) (lf 123709622493337) (lf 3457327)) (node (node (lf 963853893275631750) (lf 117658348077086) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575925) (lf 127554355527716) (lf 4362575925) (lf 4362575925)) (lf 106994141370981130044981282) (lf 3441021)) (node (node (lf 88255274414894044026257412) (lf 12080234548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758980235) (lf 118758396592166) (lf 13758980235) (lf 13758980235)) (lf 139104127639757) (lf 107213658439720)))) (node (node (node (node (lf 1597579) (lf 107214061240366) (lf 1597579) (lf 1597579)) (node (lf 127004935774343) (lf 14362001462) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806791) (lf 114362497499206) (lf 61028331806791) (lf 61028331806791)) (lf 16577896691)) (node (node (lf 1155085) (lf 6641512492847125954576) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 134149546344456) (lf 3154436111) (lf 3154436111)) (lf 103367511432038939215151126) (lf 16913268928)) (node (node (lf 14161436819) (lf 105563317338136) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 8781623034677966864398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321741) (lf 3547567)) (node (node (lf 119307280507029) (lf 112161460944936) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309023) (lf 1622086) (lf 4228309023) (lf 4228309023)) (lf 15906709733) (lf 107212047974416))) (node (node (node (lf 1543577607) (lf 5235040310) (lf 1543577607) (lf 1543577607)) (node (lf 3825541157) (lf 1008922871206674504) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412305) (lf 134155988795496) (lf 53331750412305) (lf 53331750412305)) (lf 139104664461493)) (node (node (lf 918828891648401546) (lf 95667175669776) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3154485289) (lf 135249057988616) (lf 3154485289) (lf 3154485289)) (lf 135804116066455) (lf 3457297)) (node (node (lf 99516071190661) (lf 756691604051656734) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 8560226080294565445652) (lf 3825639465) (lf 3825639465)) (lf 6510338135) (lf 3424599)) (node (node (lf 156136825651220) (lf 117659287601196) (lf 156136825651220) (lf 156136825651220)) (node (lf 614467) (lf 127557845188696) (lf 614467) (lf 614467)) (lf 15638257863) (lf 107212584845336))) (node (node (node (lf 11208417415) (lf 13086867528) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 16912449614) (lf 828755251310133384) (lf 828755251310133384)) (lf 16309199059) (lf 16577872102)) (node (node (lf 96217938927759) (lf 711652307632373784) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 114358605185036) (lf 16308936883) (lf 16308936883)) (lf 6510288981) (lf 3440927)) (node (node (lf 47832447049751) (lf 1134993975837900830) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 114359276273686) (lf 499763) (lf 499763)) (lf 12986944728738600517712) (lf 3285391)) (node (node (lf 303139) (lf 116559910174766) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 9076626836764408348708) (lf 57729796874311) (lf 57729796874311)) (lf 15638233256) (lf 86866250981406))) (node (node (node (lf 92918464454789) (lf 117653516173379) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251173) (lf 8559955857719852957704) (lf 3020251173) (lf 3020251173)) (lf 134704738771093) (lf 2072701)) (node (node (lf 10035389073414974177288) (lf 783709903281045528) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 118756785979406) (lf 101716973625493) (lf 101716973625493)) (lf 123159866671256) (lf 3375413)) (node (node (lf 13745439023113) (lf 6420241649148895789096) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 101166210285606) (lf 499765) (lf 499765)) (lf 1876163) (lf 3359103)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710733) (lf 8781623047872106397734) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965) (lf 11275624488))))) (node (node (node (node (node (lf 1106053) (lf 878300894926897196) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 117653516124214) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947084) (lf 118759604551736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135037413527748780)) (node (node (lf 756683911430455428) (lf 14227767363) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125925) (lf 7305586267904576503816) (lf 130303739125925) (lf 130303739125925)) (lf 1098999269653364884) (lf 16980549869)) (node (node (lf 79724123619464) (lf 7527082313574408159256) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 6125057700878335901710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778315) (lf 3408183)) (node (node (lf 31337759285257) (lf 7822230227550390878248) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 129753513033766) (lf 12953559221) (lf 12953559221)) (lf 1892515) (lf 3506559))) (node (node (node (lf 2483101701) (lf 13087653934) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 12885491776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929465414) (lf 134153707094086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007157)) (node (node (lf 3020005381) (lf 83572547584016) (lf 3020005381) (lf 3020005381)) (node (lf 91277957943849737030778894) (lf 91268592222216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 119311441748119) (lf 3260675)) (node (node (lf 5704425491) (lf 954846689524039704) (lf 5704425491) (lf 5704425491)) (node (lf 31339772813353) (lf 129752305074196) (lf 31339772813353) (lf 31339772813353)) (lf 761941) (lf 3457357)) (node (node (lf 119307280490633) (lf 123156577386536) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575599) (lf 1949806) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 13087408144))) (node (node (node (lf 4764852231) (lf 1335350) (lf 4764852231) (lf 4764852231)) (node (lf 7046766601) (lf 16912449608) (lf 7046766601) (lf 7046766601)) (node (lf 123709085556881) (lf 8781623065464292442182) (lf 123709085556881) (lf 123709085556881)) (lf 1135041812513849524)) (node (node (lf 43432789811215) (lf 105562780467216) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362461201) (lf 8560226073697495678984) (lf 4362461201) (lf 4362461201)) (lf 9076798002144061472918) (lf 3408153)) (node (node (lf 954846693886673028) (lf 7084333437505344225310) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703145) (lf 108861718052886) (lf 106115288703145) (lf 106115288703145)) (lf 778327) (lf 3539291)) (node (node (lf 1288081172555022350) (lf 864786790262161454) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630279) (lf 134155988795496) (lf 1630279) (lf 1630279)) (lf 16577781959) (lf 10201096216))) (node (node (node (lf 22541666164743) (lf 123158389325896) (lf 22541666164743) (lf 22541666164743)) (node (lf 1400875) (lf 9298167937122211463254) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 7986913369)) (node (node (lf 783705509597364358) (lf 756688303906160664) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864341) (lf 90169349013516) (lf 64325255864341) (lf 64325255864341)) (lf 6510288969) (lf 3195173)) (node (node (lf 118208171548823) (lf 10603790366) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 9076843001849941131286) (lf 1548467) (lf 1548467)) (lf 123710025179345) (lf 3424633)) (node (node (lf 1368227) (lf 864790088797044788) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 9003056033251550101540) (lf 57730333810761) (lf 57730333810761)) (lf 15772246187) (lf 1008895937332641822)))) (node (node (node (node (lf 1597573) (lf 1008913530458210348) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1008918473160097846) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 8781623057767711047736) (lf 130305886871693) (lf 130305886871693)) (lf 7449731119)) (node (node (lf 1006739467) (lf 15033983072) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 101164197019656) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 48934106488855) (lf 210014640521278)) (node (node (lf 1543675923) (lf 83567715991576) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 8560036925811680657422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810643) (lf 3522875)) (node (node (lf 10330428896601853558792) (lf 92363809013800) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091061) (lf 1507384) (lf 16980091061) (lf 16980091061)) (lf 1990851) (lf 734170311808974864))) (node (node (node (lf 9463472261) (lf 1008905283517022260) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 116561118134336) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 129756331606096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852564533)) (node (node (lf 112711552835723) (lf 7822131135164449013776) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 9002758780282980319240) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415303) (lf 3449251)) (node (node (lf 3556941829) (lf 116558433779736) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558553) (lf 7305739396888977145876) (lf 35737953558553) (lf 35737953558553)) (lf 15101305045) (lf 3293523)) (node (node (lf 972861642219094152) (lf 963864884029079596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 118760544075846) (lf 1581121) (lf 1581121)) (lf 7986864231) (lf 878296495538143256))) (node (node (node (lf 9597689991) (lf 105558351306816) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 123158993305676) (lf 101716168335497) (lf 101716168335497)) (node (lf 15034097808) (lf 9076770976141740277840) (lf 15034097808) (lf 15034097808)) (lf 2023543)) (node (node (lf 43432789794823) (lf 112159850332176) (lf 43432789794823) (lf 43432789794823)) (node (lf 11215908652483279650832) (lf 9076842994153359736840) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 53332287348809) (lf 3391773)) (node (node (lf 954862087250813060) (lf 8264952079822667284510) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845361676440) (lf 135249997512726) (lf 864792845361676440) (lf 864792845361676440)) (lf 778271) (lf 3440993)) (node (node (lf 105014031999119) (lf 11677384750) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023044231) (lf 6789149506826970382372) (lf 127008023044231) (lf 127008023044231)) (lf 1908841) (lf 756694358199435294))) (node (node (node (lf 40134926082057) (lf 1008918477656555596) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745468587) (lf 6051171642093026263048) (lf 11745468587) (lf 11745468587)) (lf 12544200349672429731860) (lf 7986683961)) (node (node (lf 1187857) (lf 8264898033328603856920) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 118756651761676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123709622509781) (lf 3227943)) (node (node (lf 711652314142883974) (lf 954849988058923038) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466539) (lf 108862657576996) (lf 1466539) (lf 1466539)) (lf 15101305041) (lf 3375485)) (node (node (lf 29140078370853) (lf 954862082686779444) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 9076626837863919976486) (lf 1663051) (lf 1663051)) (lf 68726792429645) (lf 783718705078321192)))) (node (node (node (node (lf 1597575) (lf 810743601377476654) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1008922871206674486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697804) (lf 9076843020541638803512) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 131407344877742)) (node (node (lf 13624270987) (lf 5829855753602429288464) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 127552476479496) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 65426780905495) (lf 2064608)) (node (node (lf 14161191059) (lf 10200989720) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 7969885230639977381902) (lf 30239992635415) (lf 30239992635415)) (lf 1728715) (lf 3440961)) (node (node (lf 10330573028832560971784) (lf 105564391079976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 129754720993336) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 810737552788455440))) (node (node (node (lf 11074117765) (lf 1135006073083625524) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 13690830920) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523155985) (lf 129756868477016) (lf 44535523155985) (lf 44535523155985)) (lf 139104664576181)) (node (node (lf 112711552835717) (lf 92368640737296) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071952929991475342) (lf 118756383326216) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 118211661586583) (lf 3383707)) (node (node (lf 99516071190675) (lf 138548666662936) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 127553281785876) (lf 3825655833) (lf 3825655833)) (lf 16980353237) (lf 3539285)) (node (node (lf 972878684850651272) (lf 112161729380396) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115624304824) (lf 118761215164496) (lf 106115624304824) (lf 106115624304824)) (lf 6912794663) (lf 89620398653464))) (node (node (node (lf 10134610055) (lf 112155286896707) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 14362001486) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839151123) (lf 9076897081329353392216) (lf 5839151123) (lf 5839151123)) (lf 7986667575)) (node (node (lf 96216999387275) (lf 123154966773776) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691421747) (lf 101164465455116) (lf 3691421747) (lf 3691421747)) (lf 48934106505241) (lf 3522845)) (node (node (lf 47830836387863) (lf 963857187447685150) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532782744) (lf 8560036930209727168534) (lf 105565532782744) (lf 105565532782744)) (lf 123160269340830) (lf 3260771)) (node (node (lf 122058542669974) (lf 11677532206) (lf 122058542669974) (lf 122058542669974)) (node (lf 1035945575395639430) (lf 9076545771971115532324) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 128108541542568) (lf 810737553727979550))) (node (node (node (lf 92918464454791) (lf 13691805772) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772016811) (lf 81372987424776) (lf 15772016811) (lf 15772016811)) (lf 134704470319253) (lf 7047159865)) (node (node (lf 1140957193) (lf 7822194189957278826520) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573477) (lf 101164599672846) (lf 134702322573477) (lf 134702322573477)) (lf 1008925627905638552) (lf 3178801)) (node (node (lf 963857191877664902) (lf 9298122870339612098590) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 532541) (lf 129753378816036) (lf 532541) (lf 532541)) (lf 1892581) (lf 3473789)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772246155) (lf 127554489745446) (lf 15772246155) (lf 15772246155)) (lf 139104127639725) (lf 107213658587176)))) (node (node (node (node (lf 1335443) (lf 1008901984982138926) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 1135024762163740726) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535523106831) (lf 118760544075846) (lf 44535523106831) (lf 44535523106831)) (lf 16443662547)) (node (node (lf 3020005387) (lf 684626311821590544) (lf 3020005387) (lf 3020005387)) (node (lf 7449468967) (lf 7969732104954111623176) (lf 7449468967) (lf 7449468967)) (lf 103367511405016791359471638) (lf 1835200)) (node (node (lf 945853788350218387) (lf 954846689523990552) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104703966975552176150) (lf 82473304375316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8389402717) (lf 3162439)) (node (node (lf 101715094462601) (lf 11274928168) (lf 101715094462601) (lf 101715094462601)) (node (lf 516151) (lf 1704016) (lf 516151) (lf 516151)) (lf 16443580645) (lf 79170072240144))) (node (node (node (lf 2617319431) (lf 117658683621430) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 14227767368) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395977) (lf 135255500439656) (lf 53331750395977) (lf 53331750395977)) (lf 139104664330421)) (node (node (lf 918828891447050372) (lf 7822230214356251344912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362461229) (lf 7674737322161552801800) (lf 4362461229) (lf 4362461229)) (lf 9076798002144061571270) (lf 3178773)) (node (node (lf 117108257235077) (lf 7822176178857304195102) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 90170020102166) (lf 3825639449) (lf 3825639449)) (lf 6510338127) (lf 3490135)) (node (node (lf 156136825651212) (lf 123156845821996) (lf 156136825651212) (lf 156136825651212)) (node (lf 680003) (lf 129756868477016) (lf 680003) (lf 680003)) (lf 15638257831) (lf 918841536568459288))) (node (node (node (lf 13355901063) (lf 116553870278723) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 117661971955796) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14295916691) (lf 16577872086)) (node (node (lf 96217938911371) (lf 7526983234382605828120) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 118756651761676) (lf 16308920467) (lf 16308920467)) (lf 53332287332377) (lf 3473695)) (node (node (lf 84023517546404981246148614) (lf 105563719991326) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516147) (lf 127553416003606) (lf 516147) (lf 516147)) (lf 1585320401457348696) (lf 3482023)) (node (node (lf 319523) (lf 9298113871936450363438) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 108862657576996) (lf 44535120453641) (lf 44535120453641)) (lf 16040960235) (lf 107212987498526))) (node (node (node (lf 92919001325701) (lf 1335374) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964941) (lf 9002677715489687502856) (lf 59926403964941) (lf 59926403964941)) (lf 1098999269854716114) (lf 1711436585663037532)) (node (node (lf 79724190736521) (lf 95667712540696) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 129751902421006) (lf 134702591025317) (lf 134702591025317)) (lf 778333) (lf 3391797)) (node (node (lf 31337759301653) (lf 94569274638376) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107765) (lf 1359910) (lf 8389107765) (lf 8389107765)) (lf 1876131) (lf 3383707)) (node (node (lf 125906229436549) (lf 138550545711156) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162573) (lf 9003056034351061729318) (lf 59928820162573) (lf 59928820162573)) (lf 1135037413930598604) (lf 13087604776))))) (node (node (node (node (node (lf 1138821) (lf 94568939175980) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 589878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124504285802504204) (lf 127555697705016) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1957999)) (node (node (lf 756688309476966532) (lf 14362001475) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125901) (lf 8559964864919107715080) (lf 130303739125901) (lf 130303739125901)) (lf 1098999269854716052) (lf 16980484317)) (node (node (lf 114358941237388) (lf 7896017195049270280216) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759956) (lf 8560027918612425900046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 680011) (lf 3424567)) (node (node (lf 48929945329673) (lf 98967321215016) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 130853024677926) (lf 12953559213) (lf 12953559213)) (lf 1990891) (lf 3539327))) (node (node (node (lf 1409392645) (lf 98966985687092) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 112163071557696) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 135253218738246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679221)) (node (node (lf 5167751181) (lf 9297843639466133225488) (lf 5167751181) (lf 5167751181)) (node (lf 96218744414351) (lf 7305658325498614562824) (lf 96218744414351) (lf 96218744414351)) (lf 122610110881991) (lf 3293443)) (node (node (lf 1677893637) (lf 10201186328) (lf 1677893637) (lf 1677893637)) (node (lf 31339772813337) (lf 134150351650836) (lf 31339772813337) (lf 31339772813337)) (lf 8389369933) (lf 3359055)) (node (node (lf 119309428007061) (lf 138549740404776) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 1998964) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 734173610880778264))) (node (node (node (lf 2617434119) (lf 548918) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999369) (lf 13690847308) (lf 57728185999369) (lf 57728185999369)) (node (lf 15034097868) (lf 9076843028238220197958) (lf 15034097868) (lf 15034097868)) (lf 1103514964915290292)) (node (node (lf 43433863553039) (lf 79170072281104) (lf 43433863553039) (lf 43433863553039)) (node (lf 3020234769) (lf 8560262102494514708488) (lf 3020234769) (lf 3020234769)) (lf 1777753) (lf 3424537)) (node (node (lf 954862087250813074) (lf 783713201413275678) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288703129) (lf 114359276273686) (lf 106115288703129) (lf 106115288703129)) (lf 6376054815) (lf 3318163)) (node (node (lf 1288081174635470870) (lf 954858784151748654) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 47834058006599) (lf 134156257230956) (lf 47834058006599) (lf 47834058006599)) (lf 16577781927) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 1335368) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154485291) (lf 138553498501216) (lf 3154485291) (lf 3154485291)) (lf 64327135158293) (lf 7986913337)) (node (node (lf 783713206245908618) (lf 7084306412609045069848) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987297813) (lf 9002749775282748817420) (lf 64324987297813) (lf 64324987297813)) (lf 53332287234073) (lf 3227941)) (node (node (lf 118207768879239) (lf 7896125284738862252062) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 91270471270436) (lf 1548459) (lf 1548459)) (lf 15101321433) (lf 3449251)) (node (node (lf 1400995) (lf 1008905279020384308) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 9076843009546522525732) (lf 48933703852041) (lf 48933703852041)) (lf 1071986469458493610) (lf 10603749406)))) (node (node (node (node (lf 1138823) (lf 11544059948) (lf 1138823) (lf 1138823)) (node (lf 56627600613383) (lf 13690830902) (lf 56627600613383) (lf 56627600613383)) (node (lf 130306155323533) (lf 9002983986652628320312) (lf 130306155323533) (lf 130306155323533)) (lf 16040935654)) (node (node (lf 9597722763) (lf 16912769148) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 1114120) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 65426915254295) (lf 210014103650366)) (node (node (lf 5570207763) (lf 918817891968008216) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 108861181181966) (lf 31339772796951) (lf 31339772796951)) (lf 1810635) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 954855485616865320) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16980091053) (lf 114361557975096) (lf 16980091053) (lf 16980091053)) (lf 1990819) (lf 878288798419763216))) (node (node (node (lf 10000343173) (lf 1008913530995081268) (lf 10000343173) (lf 10000343173)) (node (lf 3825541159) (lf 117660629778496) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 134154378182736) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 95117487743109) (lf 86871082516496) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458745999) (lf 101164197019656) (lf 131404458745999) (lf 131404458745999)) (lf 119311441649815) (lf 3482023)) (node (node (lf 5704425477) (lf 117657945423896) (lf 5704425477) (lf 5704425477)) (node (lf 4362543159) (lf 8781478922788425629716) (lf 4362543159) (lf 4362543159)) (lf 15101305037) (lf 3342675)) (node (node (lf 972878684850667668) (lf 11543167020) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187619047702584) (lf 127556637229126) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 783715955561054232))) (node (node (node (lf 10134560903) (lf 963875879145463872) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 138552156323916) (lf 128105521160359) (lf 128105521160359)) (node (lf 123159329734800) (lf 9003056061838852423768) (lf 123159329734800) (lf 123159329734800)) (lf 974963)) (node (node (lf 43433863667727) (lf 9664315408) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369119578441187344) (lf 9076870015751124008968) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 6510288983) (lf 3440925)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 105565532881064) (lf 8560027923010472411158) (lf 105565532881064) (lf 105565532881064)) (lf 15101321431) (lf 3490145)) (node (node (lf 122606218043535) (lf 1135002771930923054) (lf 122606218043535) (lf 122606218043535)) (node (lf 126458200121538) (lf 7969741127546529169444) (lf 126458200121538) (lf 126458200121538)) (lf 7047028777) (lf 774708756708950046))) (node (node (node (lf 79791760605864921497911300) (lf 1008918479804039244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 6124958618387998687240) (lf 11611234443) (lf 11611234443)) (lf 102762974726248130400632852) (lf 7852597337)) (node (node (lf 1140973581) (lf 92369177608216) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 127552744914956) (lf 101716973740197) (lf 101716973740197)) (lf 119311441764505) (lf 3309863)) (node (node (lf 7895918115861830975622) (lf 10603839518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466222563498) (lf 114360215797796) (lf 104466222563498) (lf 104466222563498)) (lf 15101272273) (lf 3391869)) (node (node (lf 88255274414894044227608610) (lf 12080185396) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302231115) (lf 108862791794726) (lf 5302231115) (lf 5302231115)) (lf 68726792429613) (lf 810740302842593320)))) (node (node (node (node (lf 1204363) (lf 95668450803758) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 14227767350) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970472097464460) (lf 9076870042139403075640) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852679251)) (node (node (lf 13624500363) (lf 6198790635077291409424) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 129751499767816) (lf 1433647) (lf 1433647)) (lf 103367511432038939215151174) (lf 2064576)) (node (node (lf 12013723795) (lf 1134990677303017496) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 7969930266636251168782) (lf 65424633159703) (lf 65424633159703)) (lf 122060556353738) (lf 3506497)) (node (node (lf 84122774184073) (lf 11274879016) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 134152767569976) (lf 532543) (lf 532543)) (lf 7315693605) (lf 89619861782544))) (node (node (node (lf 11074183301) (lf 4832387126) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 116553870327880) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 130856380121176) (lf 53331750412361) (lf 53331750412361)) (lf 134706483601589)) (node (node (lf 774698310208405636) (lf 94567664025616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260750) (lf 127552476479496) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 135804116164759) (lf 3178761)) (node (node (lf 117108257235091) (lf 6420223629252828135454) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542169) (lf 7674737328758622568468) (lf 35737953542169) (lf 35737953542169)) (lf 16980353229) (lf 3359063)) (node (node (lf 156134677839884) (lf 11543363628) (lf 156134677839884) (lf 156134677839884)) (node (lf 1597507) (lf 127557308317776) (lf 1597507) (lf 1597507)) (lf 16040927463) (lf 864774695835664408))) (node (node (node (lf 11208351879) (lf 112163272884296) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 15033172046) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438002440724053245970) (lf 9076897090125446414440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7986667575)) (node (node (lf 87420906365063) (lf 138548129792016) (lf 87420906365063) (lf 87420906365063)) (node (lf 7717953587) (lf 1146892) (lf 7717953587) (lf 7717953587)) (lf 5973401625) (lf 3359007)) (node (node (lf 47832447000599) (lf 1008893184392478750) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845361676440) (lf 9076545764274534137878) (lf 864792845361676440) (lf 864792845361676440)) (lf 1843297) (lf 3309923)) (node (node (lf 122058542669966) (lf 112161863598126) (lf 122058542669966) (lf 122058542669966)) (node (lf 1035945575395639430) (lf 8560118002699601379364) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 128108541542568) (lf 89620801306654))) (node (node (node (lf 92919001325703) (lf 1135019264605519939) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633859947400709554314) (lf 7305577260705321746440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 134705007239381) (lf 1693418338862694456)) (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 1163278) (lf 103916265447589) (lf 103916265447589)) (lf 119311374647448) (lf 3211569)) (node (node (lf 963857191810515078) (lf 123155906297886) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 134151425392676) (lf 8389140541) (lf 8389140541)) (lf 1925349) (lf 3506557)) (node (node (lf 95119098552453) (lf 8265105214304626065460) (lf 95119098552453) (lf 95119098552453)) (node (lf 1053954476615417994) (lf 8781587019075087368230) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104127590605) (lf 92364211773480)))) (node (node (node (node (lf 1597587) (lf 11677319203) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 15033172022) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 61028331806735) (lf 127556637229126) (lf 61028331806735) (lf 61028331806735)) (lf 16577880243)) (node (node (lf 5167489035) (lf 684626313029550096) (lf 5167489035) (lf 5167489035)) (node (lf 7449468943) (lf 8560027915313891016712) (lf 7449468943) (lf 7449468943)) (lf 103367511432038939215052822) (lf 16913268928)) (node (node (lf 1220629) (lf 10201137176) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 101165002326036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 794717) (lf 3293511)) (node (node (lf 119307280507017) (lf 116559507521576) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228243487) (lf 1769560) (lf 4228243487) (lf 4228243487)) (lf 15638241445) (lf 1008913528579162128))) (node (node (node (lf 4764803079) (lf 117653516083254) (lf 4764803079) (lf 4764803079)) (node (lf 7046766629) (lf 1008923970718318664) (lf 7046766629) (lf 7046766629)) (node (lf 44535388905489) (lf 7969930297422576746566) (lf 44535388905489) (lf 44535388905489)) (lf 134705544077493)) (node (node (lf 918828891648401540) (lf 98965710602256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154485265) (lf 7969885227341442498568) (lf 3154485265) (lf 3154485265)) (lf 8191327264458147414166) (lf 3277077)) (node (node (lf 117110136316053) (lf 92369580261406) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 91269531746326) (lf 4362543145) (lf 4362543145)) (lf 794719) (lf 3359067)) (node (node (lf 1279072875734794252) (lf 138550008840236) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1630403) (lf 130856380121176) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 954870333587488792))) (node (node (node (lf 13356032135) (lf 116561319460936) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 123159530176596) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16309215443) (lf 135805928259798)) (node (node (lf 96217938911367) (lf 711652309242986520) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089970077883973778) (lf 129751768203276) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 5973385289) (lf 3490079)) (node (node (lf 87421443301523) (lf 86866653675550) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 8560181045397803286550) (lf 417835) (lf 417835)) (lf 1585320401457348688) (lf 3252619)) (node (node (lf 352291) (lf 117659421818926) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 127554355527716) (lf 57730333745223) (lf 57730333745223)) (lf 15906726091) (lf 107212987547678))) (node (node (node (lf 92919001391241) (lf 639043) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020201997) (lf 82472499068936) (lf 3020201997) (lf 3020201997)) (lf 990910679573217428) (lf 1711436585662906428)) (node (node (lf 114908697059469) (lf 810731499434704920) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025301) (lf 130851414065166) (lf 134702591025301) (lf 134702591025301)) (lf 761939) (lf 3424565)) (node (node (lf 48929945346069) (lf 783718699374067752) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 114360350015526) (lf 499757) (lf 499757)) (lf 1925351) (lf 3408255)) (node (node (lf 6641602578041397330052) (lf 963875879145439286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124504285802504266) (lf 9076843010646034153510) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1135037413930598572) (lf 1134999476013858856))))))
set_option maxRecDepth 524288 in
private def p22674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a143204d5d8d9a1b626adc27506dd08560ee85b50429344e2de8d1282930014008847b05fe0522255c7470ddd129625584a50a2d356614e8212898b161c32044c3898614442624cfb80be33ea6abc4ef0ebf116426043d58b8a014c1ea46ed8dda1ae63af86b89aab0024002816c879f0efc1e746c18eb61b02186c05907a50c2618683650611354e29f83a30d1a354663781c699bb14b42a785708c97017c66e418b82ca154c260417582ea2c7c0c38b9082eb06140c58b2282e305d400881708307060c5918b9102fa2d220c1c64b163e060c58e464b831205fc5a046458222050a302c64b0af21912301c6050aee180a6a7c08f016d353630d86429a970d8c6a4c55103ad05be088816e8cc3186c369465d8cba16043304d478bf61a5264dcc9b0a2d08960f285c7044935161d28cea9a870dac146470d8f0e0d8438d870c9a830c6c3c087078ece1c1a69fc5510ae134f604780b89a77116c3114d39811e038a62ac1e704de0082037c03f00dd3066634834b028530461d283b48ceb004c2c843c98b6a0ee41e4466f8cea19c43378c108ceb306433a8c549a6f17043074c0b8cce19946054d3583ca170c2c846b78c261ada699c25305151be63af86f88e3b1da437a406f87720f24037871d0ed21ada698c011002e038a697c26d056134b623587730e671d9c3994d2b8b6e174a3b7c341066a2802355c76f0d561d2c2ae47658ee619dc356c6ad0ec92d9e5b38b8304522dca5b3c23f04662d9a0f8c1db03e134a602780829a4f16dc2e84d2583ca170c2c880150445348e46585cf1169348630e8516817f02fc07b80ef15f102fe56880f315b502ee05d8007017d347e1cd8153038d34761cf80cf039118ce31c86330b21346e1c085f10d01101e3a787510e2d100e2018501080d053639d86da828f051c004814c8117078c01885a505fa094c10240898116001404443d780ba0f5a68cc55f1a2f1a3c68acc6b0e911b1e3b386c687af0efc25d85c507ad344e0f2824f0445344600b816e9a1f04440b943d1877e0f42686c4590a2d1dae136828a8dcb1dac372465f8c36197a1e8c4af07a1342e2dd8d049a13044c1b74cd5812a038a36bccd50dad341e1df83d09a0b0efc1e94d038b8217241594cfb877e33ea680c01702ed33c667886d699ff181c15b4c81884e1abc36e472999021ca267ec5dd0c1d33ee2e483d299f3171c1114cf783ca089267ac11702d933ce088816c99e31df43a44cef826e04f40104ced8b0e190a675c26d056d33a6299847e99cf0efc1eb4ce5877e17241eb4ce383ca17241124ce188b21212393c77d0e4d1afe3ad86be99bf186c320470194ce17ec4de46b38d661c0266ec5c904451cde3be873699b71b343a546af8d5e1ca266ccc790e95335e39b8cd58efa1db239ec7510e791cee356873a8ef714dc20b46b5870e32ea0f5c6ff0ece1b3a074c445085e03a40f588cb14722754063854907421834347877b0f061ad4357876d0e5210a42808cd5058a289266ac693148a334c4f78c690586265a669c62b06fa19fa668c3210769333e13682b2999b16e42e84cb78b3a190c2c085d0996315d432d45db8bb619bc3388b908bb72e4c3398bba8bb317642ba85da993b2e5c5e08675178907ae658869301d211142b785690a5e07aa641c5810b0e183a486c5750aee183a433cc5f0eed1b7e0de8681013617a465d46d38b7e196a358c5b70bb107ae4658a39148a15240f58cb712ca0e8c0e486df0d621e1464141eb870614ac0ea81d701ba3274433876d0ee61ddc35a86ad0d621dec37f86d3037a06ec04d80a113660e1c136828b076a07ac1908ccd13de18ac09482eb121a0d743464ccd823e0bf46338487123e04ac51e4867870621ac4338c89194e189431489ef147a3334010811902221202666c141090d332e3468cc998d61db2663c77f198b31e46534cc3870e0ed2653c37b194d33061c38cbf86960ed2633c34718cd24363288653121a05945024cbd83ce07a41b74cb1944a11141ba8cb1197228e44cb8549072e32844f78339075e1c4435a877b190532ee13682909973232c16489b2996f232c51c80c512c932d63338665172132ce1f9851699630b2c4654caf871e17ec3444cad8cca198c5dd4cab809a021400380e299531ad4381831a994f14ac315867e994b231c1d74ca38e261b363b886cc99430e2c13681f5193e103c1464c9f83ea0e2c1454c9d81be075a64dc11903a91bf63b886fc99330f041e18516992f0b541764c958992114c2374c9388a6126a648c2ef1919323e0dd867f023e18942404c8d84da0e2c1b74c8b8a5606ea463cc790e2522ae46380cf11553226295867e990f04fc0da4c858b3a1742309c7690dd503a622288cb01d232141d482c513a91846308857f0c2532161c88a3912ca03142a581c90dbe1ac43c2839119071a343298a0681d3289451c83a7074a259450380e713aa1834062865315fe2c0c2df861281cf039c00780e88e331acc38c4c818eba1e0a379c75d0de531fe2a6868e98fb04440104c7b88b2120263cc7710edd31de0e48c758e2231ce3be86d698e30724637c78518db1d4436f4c6b8efa1dea634c34518cf0e141da4c6587160a32631c77b0efa1c42630c1bd18bf1ac43694c5d8a7a157a62dc51f06ea06ea62cc541072a071a2b1c3f1082115862b184fd0ac1) (ReplayFast.packedGroup 6 0x1a041fd8625037e047c2414d4386da0a323bac77507de152435d877f0db2350c2418549109221140a08139052a25641d1868f1a3a072430389cd0182351214ac3a703aa352402a82949a870e0c293862519121db43bb872d18be114423f811f03751dd61f78527070e15246e2877f18f21dd4312867d0bd21c2c228847f05fe0c046a183b48eeb374c23e46bb98f2149c6448ddf0e1514862228a0f146a291c290856f0a92194c6e2877f0f0231e439d86ba8a4311145238a0f1492194c3148549073a1a346648c8888071114217856f0d2615b42908403141e291c4da839d0702194c2a4868d0efe31e43ba8a491503148c314867e8eeb1524507839d0ca61a343c0873b0efe31e451a86bb9912189423e845108b2292c282c3c709a6125a201c527080637842f88d1b0eda1dd463587251502284c35d8dc50a0a1012540c5f10a4e0fbc5404de18a4e26dc1f783830a9237843bf8c790e1619fc6efc4510c4a11f2201cddf136e294435d85f10702100a6efcddf0eea1c943b68c6b0a4e0fbc2a48de10be22a026f0cdc5135d377e2938d1b137237663148c888a43296c5278a23137e0fbc2a4839d0ca61a343bf87231bbe29842908dd89bbf1b34294837f014e1c2c0df84511bbb047c23f44038a4e18a434187750e4a100a6edccc90cfd376605384009baf19dc6eac6ad0f01374e228870a9ba31cac3c24dcf947218344ea4dcd874a0ada238c4710a2d372e1e3849e9b93195c3464dc78a9237161ce8dc38ca61a326e0c51108f936d66da84009b7f04c40df4dbd81b635226ddc39d0ca6332c6694db981b60ada6dbc6ad0ee536d639286d09b6700c40434db180fe041239ec73d0f0936be2e283d29b5b16941004dab87ee145a6d4c6cd0d89369e22c847c9b4300dc6d04b538b42190c2c385fc954f18346064a85814e2502540c0a7080922662cf82008d7726dc0538a4680930174683403f8d761b7201dc03b007e012c0248a80807f00ec5538047150900ee01d803d007e2d4a0b7c19702dd22564508899019e22526d2c031040531f602a8c7c9b4716d4109411382260b7a4b1c05712c5368608a81429b3f01646bb4d93806e364a6cec55303ad366e019814a9b33016c6b04d97806e169418082048b2b249c2198932805316540144d958b0e15dc32344a7894e128c28b4d598b6235626c9c2550b3e364617d82049b1f16ec1864d8d844e1762694c051010d067e0cf8d28805300a413f81f09b1716941024d898a1613026c3c38b1975361605984149ad304fc63d4ce782c2047264ec04f033a021a605c3a518d12f5e288857097a30e1c1da8bcd86d60a422d5c03103fd10662d582390425008e01e82390045105620a850f0831281600b8172879316d4025829d08360f224b1c2ad0b8633da23cc4791ad1024614385e1012125462ae870b0e951df613a859084ef15fc2fe4091812209da3b8c4e9099e24ba3b4c51108fd1d9e2db875d8b36174a3adc52d08fd1d6601681068eaf04e408e47438e86258c0a98a048e87055c0aa89508d47094404340d18d460342376c29b0dd916e61d381d085f316e417c465f8b72197a35cc74317ae08cc5e646a38d721a8a3aac47f0ea3145420946e18dc214223a7c55103a51d1e0298d068e8b0fcc04c46f180860a6c2d5821287931bc41e44721921a349a2dfcc830b7d1bb606886ed04251bc639086f104251d0e121822f17a11afe35f80028e8316ec67345c78b8e196a2edc5db19391c6e3318c0a83df076c0f741f383b607ca109c1dd042508460ee821087970ee41e546e18e361b8236ac71b0da91cae3a8872a8e1f1d443a746c98ea21b220d3c70f034d1aa63a386a88d4f1d1c35347258eba1c9235dc75d0d751bfe3b386fe8e171dc438543618ee20d82391c7710e451cb63be872c8e071df438146a58eb61a92350c7690d4115ce3ac85728e7f1d5c2b9472f8eaa15ca284c7450a111cb639f85088e571d0c284470b8e82142222bc72f08ad1aa639684568d4b1cac22b43618e160d82001c6a500051a8e35180028d431a8400146a78d4e000a0d3c6a9000505260d3814899bb13b466e421580960852186c3bf06190f2602583c89a3b152c68e4d83874a330a1e8c05d07a109de0f3827687ef0f041fb420783c6081a102c1e3040908060f182008407078c101421f83ca087a16fc1e905bd118e1e1846283ff078c0ff4c898706322267cc05b19f1344e02d8d1299c7017c6714caf8a6e32ba110c0210b0608826c0c459097935fe0af8020852b034c010428f851e0d9c14a4d7d823e06ba6bdc5c51a0935e60298d778b8234121eac3bf095a0f526bac5dd0bf935ce1268d7180a2088e0f285c304451bc638786f08b7f16fc32c4d198a7e346267cc1e519f11cc63b8873099cb017c6724d6f822a145a6afc05b044901c62d08d5e8047008c0c380709ab307746ac4d6d80b2339a6b5c5df0a2d12e60d1871e896712e42594d6988e6145a6b3c0591a71359629984809ac716ec1e9c3bf00a60f4a375c6eb059d0b460ee82d08e3f00bc04347098efa1c241b045d78b72175c2bc865a8e3b069401780828c97186c32d448783ca192a241c4830a1a121a168c21305a21bae38e86ea85f3175c2bc865885e30be4178836e895712ac38f44b38966145a6b0c1e50445343e0cc8d0e898b13142fe4d5f8c36)) (q (ReplayFast.packedGroup 6 0xacc76e82b68efb32f43be836e9dbb015c6b04edb85b60dba76cc0c303913b5e149830a9dab0dbc65e82710b213b261c58ec89da707540eb805501c93b46028821e992309b41c58c9105153b3e062854b03913b3616489bc9d9707e41474ec9851a3b1e177836e9d8b0e2c1628ec113c23b0e0fa8eb89d830b2c4d24405886a101275fc39319493af638c83ae8bcf09c42f34ebb8a2a104271ec52b1c790a4e1b682929d7309b41464e458a7a3912676c2c519d938e606c8e38838b151c0e244038a9a100a2f2c37b0bc9379e1c58de680470fac01146a9877a1aa2352c3bd0d49115e1de84569cd30dfc7344eaf8a9a3aba6e4c39d1b913a5e1c18e969d1f014c7474da38096368a0b7c04f02dd1bc611986f0981f0e9c6a4466f8cde198c3358669181d3ad61d18c7318d63ad275bc3a71c9d3ad62a68eaf038e19340a784c09cd314a47344eb38a520ebc6518e689d63147c1bd84e90aba336c7314eaf87461a326f1c3830a561b3463c81bb1bc63222756c38d027e18f41834dc98a8a3722755c5251c790c4e2a68c7318d6071c189868c863f14a418f4ea98a7e1572753c7490ab93a9629d8ea38a3e1572750c36305191afe04680270d7d3a7e2a38155038d3a762ae8d150d193a6e0fa828c9b7b0acc15b808f1b79350e1c58d4306093a661bb8a809d2f14ac0de431f814606f218ec31f06ba0c7220cc03d08313a560278111032e05ca256c4ad0cb913162d084c49d27015407548b98696096a455c8ab117119d600a867480df106c037489b826204ac44d4e91805a021a747c103005a0212746c54d03913a2e00280ea9d13015c0754dd38a56374a743cc75075d3a1629586809d0715347008c6f1a3d39de73b82ce9d030a743758d588d7f1afc09946ed80861bb273fc5bb0ba139f645d88c519db0af445b45af99da17fa037c5af00dd00a611f80289cf7177469a4e7983f20a2a73bc6e50ded39d62a08e409ce704843534e6b8b0639aa738c5850b16183a737c395075d39b62c2857d0ba139ae2c4860e838b05540e24e69814e06f2733c5a108f939962f185169cc7147c2f24e6182d205ac0104e5f8a7e147c3854e5d84e60ada72dc3c10821396631a863b0b21395e29f8e0f1a2a157272ac5810aea191a729c51f1c7939462a9816503a5393e2a9816503a9393628f8e3d19b61572725c43b0a7a392628f8e3d1c8f336c2af4e45818a10ec0e48cf10ac1390e28a8513098139060e48e3f99e2157271ec37f014206f271dc3a70d3938e603a8108857301fc08542b585720dac15a4e098a8e382271bc0e908911ce639c8e3598f23762719c54f09e215c2718c51d19a538be230811c9c5b0e9465f4cd1874a3342710c54d0746195c7104e2b80ae087a63fc3a318fd38a62d182029bc7047c6f14e27874a319a386c65305aa1c343464e258c3e044a711c6771baa1a32710c15b1c3f1a4463781ca9bf7033c6fd4cff818233fa70ec5a30401386e10085a50b461a2268dc5271a3510161f784048937114c264849a9beb15146fa4e19872e1a3270bc7791bb1385639e849a9c2707d416c83029c2331ac707c53f1b89383632986769c17151c6358e09874637d2665c547074619446658dd89afb053c6be4e07888a14bc2b84e03815e380a702c5bd0ba1380e05480208e6b07d412d46b38d661cd2700c54d1b8936de29186771b6e19fa6ffc4450166042a3b9c2d50ee537f610483188ee70df43b94dfb8736151c0ad865503960c6c38386da9bf3117408e4df78daa1cd26fac6510d1937ce3b68cd29be3152c06781ca9bdf0a2c2d182048ee70bb437f87730cfd37b61a58077036537ae0fa8de71bd31a141464de783ea0c126f2c459097d378e31283069bc3082c18c4ddf85aa194c10583190e0e1e046e24dd387061a026dec05700410a6614c83189b7701340754db384a636ca3bac0b305211c9e2918cd28e47194c18d4425875236f2201c3a318e21a3214ac5c5079d025e14a80970d26288a04bc295088a025c3498529149d0ffe3948424812f100c1c3856d052a111421786930ad2296c52786530a920fbc1ce868d0efe1c8c385809707fd1aee2a483ef08d50a562b68403088a10bc14a856f0ad21aec29587751426283c4f489590a920fbc66983a70eda352439380c101b610a430689cc8eeb14ac1ce86530eea15244f9896f05aa334c19483a703aa1db40a78ca890fb183434746bb8a560e8c2a68dbb1ba621f4329868d0efe31e429586bb19a60fbc4f94dd393d2286c6698651199536ee29587751426283c4f483ef19a61db4635872d0d1e1a3422886070c1a19344e684c1097a0e9413682b300ba341410c84868eeb14ac43e87751b7627ca43ecdbb13e11dd61f786bb8a5637143bf8c7919a61aec644862913e9179609481ba8a43166c2fe857f0ba110063bf8c7919a50a5629084030ade15a414a8401140e285c26f8b9e88d71a3c394842888031484201856f0ad20a5423585491b8a10043bf40978bd2114404b440198f21c8c2a4852107de15a429383830e161a0422885e9085e111420183ef070e025e200809b0a2e0a4404b85e507ed11ae2938a3914a2137c3148c890eda1dcc63587331b8a140c23542958eea220443e8a131ba615142a68a5512de11641d381d502d20a540a0847e9ba70e0c2938dc50efe1b3463c86bb1912) (q (ReplayFast.packedGroup 6 0x20478840e18cea006c0704fb585be0dba6f9c5d104b9187e08b861f05bd10a62a480c7085136fe1bd85251b7d0df61be8df29bab375433c4fb382b635027d8c167009a06ca7d7c3250742377a775c5531dd53da61c383a51ed137f61bd8dfc9e7b0e7479e4ed987423b627d6c9a503da26f27d5c37305d93e9e1bb868086fb0df47c44ac98ca22b22760cec10db61c1c7d34fa984ce0de41b04fa78ca63b1616a83271d8910a630684288d070df43414e3d874638f46fa4f4594ce3d144de4fa584920a2a7cac1f71f293c367868ece9f470e3c1b74fa1851617742d185fc9f3f0dec0f58f609f3b006400980e09f37005c00880e49f3314cc2424f978bd20a3a7cac0b505153e4e310846105bd3e461c785fb1e6a32ba7c7cc631c013e36727865c99ff31cc6358cfe94a715142a48a529f170dcc7c04f3d8a8a3cf27c4c2d5054133161ba8cc49d7b3d84433872699170e0c6454337866e328c2f24c8b8efe1e1c6458ebc9f0f078c0f2825c88530fbc21a842883d704c40f54f139e2627827c2c14702562c7a65fc3a7197d3e0e0ab8d408543194c1504f81872e3dd27bfc7111efb31ac6fa4dfd8ca637f27bdc44b15b53de61b38f529bfb0e7419482d50a9a3abc201870d0f02030413287071bfa0ac2313c6270c5a15ca7bbc1310c5e0bb2437c86f0d9d33161cb8cc50e263dd619c83ae99170e0c6454f7388ba116c16f4f718066353a6a0c39d0cae35046e44f6f824604b40d345af8b4216ba7b6c26d19760a347b5c0350b3e08127b4c26d0dbe1dfc36c8cfe9ecf329c6648df49ecb167c1474f638bd21052645c6cd18f2322c1728c889ec30dec292813103753d7e1c983ae8dbf0e0c29586cd18f21b7a67fc3a319fd3d762ba8642880314ac2008e009eb7045c16f4f598d9a06ea7abc59d0c8507ae0f582ec81030024008808096f714ac1c18b7b1d2d3cd6148828d0e0700d46c542ef8a26104a0fdc2ef03f61c0c1a28f349eab0ea41da4a198ca628626d4cda90e2134d67358d349ea70adc15980571a710c4e1ce83130d953d462a683a3038d3d3e1c6863d0a6a1a22746c3a31d193d3629984170a2a1212795cf2b00620c0a7a5cd5501053d262ce86410b02174a381c7031e8f0e146084f458be229327a1c3970a920ebc6318dc49e83181c06082b49e7f079c0f282b298e331fc1d1854d18e13cae1818f2b04053cf632b86909e7715fc2ff45c78b8e0ad279cc22300b60ac279bc39b1d9d3cd64d282c71379088e15b8223056134362998d0c9e670014072461b8c3632c432044978e7a125a798c4610a2d21be363818e90db21b443780209e570c0c2d283069e471e143484efb84ba098c0288cf69da70e8c7674e3d8f0a31b474f4da998d63aba381c1fb1b522782033c34300ce0652150c39918d61c0c1508708918f231c6444e17874e075a208c533082137ae0958e169b530afc4de4d2b9da638f2692c3a718cd2dee36a8f22846b08d45468b7b04722e4a237c5030e6211ba651cca3075d32366d48194880b1494202446b8a9211aa36bc52506ea101609581ba85eb013402882b083f707ec177c40514610a161b682f5051907ee1c5869503f60d141da834507160da41b58dea83f7269434a8f311e560e941368ec90bea17e4646828505b607ec6958d2516cd07ee7988f2b074a09b4648834701da0acc6a281fb00ae1b5c77d806712650a161c582ef05093cc66c18f2a83f709b42de81fb1dbd3ba61c581f91dd107ee1c58d2b0ece07ec1464f2f801a007c0a24f2b9e562692796c0a303713cae16189e09e530e0c18f4f278ca2100a792c38319153bee54a8c8d047e0bbc5444edd9b323b740e84a198ca2286218ac3831df50a9618a82a49e471de43414285850a0dba790c1d500aa075a78fc76d18d6372236bc02d010119f636b867c9e3b013c0b64f1b86da0a2a78cc02d0105385e1c18c8b0daa385a78bc04d010a001c0704d51827e13bc0d7424788c6145a11bc547074637240ad8d50846b091c11b82351529091e5c1824715153c561d08df49e27183452b4f11809e05ca774c02d0515350e0fd8d429ae30adc6b882b09d9b01446b04c9387523232265c4cb19253b160a9831a9d83153468f47258a4e0ff434046d186da0c2a345c3770cfd10162028ecc8a0f193475744058a0e3ba47608ec504da17a42fd8375193e293404d831f0a521b44392840514ad0a86150868a94b305940d7429387160a4c1814a2183ea0a3a283c50706ea28841cb832f0ca60ebc3888c6b0d1a152452c4f0f871a37aa786cd5d063d3c2e1ba831e90fb152443e4f09809a01540d64f0783420752782c3951d9d3c0e75e87869e03121c2614eff8a1a145420b4efd83d23b8277bc3971ded33fe63f8cff1d193bee295868110ce3a5a77cc5e91b0d3b662a68ed89def1db43bc83131d7935fe0b18d7e8d33013404245078cf61a62250cef5078e141c2504ef588720f1c213435f836a06bc027808485430d7c15083189de70b646464ef18a560e0c76981ba9dcb037c7724eef83f204ec1844db78c52138c6db4ed390ce322263ac1d7011e3b4a0e1cc7503853bb61ca83411d0e3a7a775ce6103a93ba616289e08efb0db41b3877c9dcf0db41b383049dcb03740104ee383aa326c0b9462385b6188a406c80b101a1642364c6c90e2d3b8616c80209dbf) (ReplayFast.packedGroup 6 0x11b479445ed83be07841b045eb98d621f22f0c4e90f8d11b60518db488d32e742b4856d1931115608f8f2488231b3c399846c87f70e5c1d742218f3e07ec41741a187fa2e8a099c3830d9a31e43928e96813f2204219887480cb027c43280650a5604cc42f81a108d21d2c733855f085e104442b843310b5083e4338dd2834301945cf413380ca2e7c04f84db10c9027e032809f10be18a4032809f10be19ec2bd858d19121ddc62f8f250c8240ac5e0409f878614b404f847f0c4a047c778409f8786402a032c383098e178442b8065013e1e6c18f86cd0e963a94432810f8ad6159c64c409f80ca027c42f84890cf6160c2bd858d0c82196431486511795027e04f806509e614b43dd810f0efe38f478a87dd084a206a087c3c30d9a31e47928c89023e1894242409f80ca122426385e110ae3d343c4852b077e0edc00f8015001a006c432855d0e961b3463c8f251d2e39a46448dd3023e009c04d83fb013e202431285e90e16114c22a84f902f218ac41481331dae3f346c386bd044206a40d0803b0d41019626385e110ae3d343c4852b076e007c00a800d0036218c72d88650aba1d2c3668c791e4a3a5c7348c891ba6047c013809b07f6027c40486250bd217b42f5870b08ce185c08786a510be1cbc00184ef0f7617944148ed71b0e1fd4110808700ca083c5524f4d9ec6218c72d8f4c9ec7150c42d4e5b89e213b43dd8deb10bd178672d85e10ade3d322f0c5e10a5e3d364328e678a7a216a72dce5b0a56178429788651cce157272dce5b0ade219272dc42f0ac23d8c3a586250d9a31e47928e971ba6047c04d85e91e9a18a442f45e18782396c20985e901360c52208c3c1078614cc23e8411082618942f4809b16f511a663c86cd19123c94312811f08d2120c42f45dd8bba178415b50318aea15fc300421186220a74108502f80a212e25d7cbaf17762ed41ed8bac976740bc5a2848f176540be246848b169940b6590902b88d22e9a3b4c7690ae12ebe5d78bb707be2eaa5d7c3e507b22eba814c52d0ae1409e1da83890d2940964d285cf148532961c18ca51ba53a0601e82311d01408e0d480869b2300dc6c850218466010c740501f98ea2b6a80ec59f0ba1406e2dd8260939319444e450198b8a0c320f8c28103e11d46299875109093c8e2a683a11a3a18346368f2290df04ac43784049feb0e5c28e8ff4a02f136c28c8ea88b330cbc7af41f38aa20e9c0ea402b805616640f9470385fa1c0a80ac04b1d01404e0268082a0230b8c617500f86560cb4477500d8a66105a7d6cfad13f5402e296847ca01315042af8d151d5d401e2a78de4a007400c802c8cb087a2332801c443088228d226cc92d1266136448f50018a6611f27fecffd132d3ffe059828e9ffb23bc03488b49ff713a42b04eeb874e3baa7fcc15307362f3a63dc52d09da31ea76bc38b03ea3b5a7b1c52b0ab233646444e678e961b3463c8e971ba6026c7b14d6b9cce35ac2fe4d5d9aba071a7fbc2d51f053fd61bb8ea91d3a1d2c3a98c790e321a2c33383ae8ecb1d943454ff38b760f3a7f8c5f70c721a227bac3731ee93fbe2ab869c9fdb14ec267855c9fd70dec0dd41cb8746072a7f4c3a11d393cfe0ff8201000a15d46b04f2d8a523cb2529c53f14a521f61d0887c9cc70dec7314dbd9e7e36f2386c39d0e1927161ce89c49fc70dd47f14d43823212f268bc59d1a852fee29f8d170ab92c2e5fd8b0b053a2c6a7f3c37f03793f960078005017908860f282209fc7328c0de4ce7826a339a606c0c318193f864338d1a9d3f0e5474f4fcd8d9a3a5c04d838b05220db46f14ad187560dba534ca6914d603d456848c99f9a232267cccf9097934ee69d8a6b01f22be27efcbb7048a2a427eecfcf1569143e28a850f09013f6e1c686889fb314fc70c4fd786d20d8c1824fd5822a05127e8c1e31fa1227e272889e8eaf11743ab489f89d2227a31bc2db0c6d3ace1bf8eb29193232444f45b1853a16c27e9c37503793f3e7e78c329fa3079c1464fcf87c630727e6c4e709b2228a673c46119cd16c62d882d096c719545b1428587160a1272cc38d1cb21a2274ec53f1d39091e16c82db048d3f2e0a78bce98ef078c63b4fc3816200823abc2d90ead0f2611883c899cf0b646734ed585f63f0a69dc0f101e62a4231bc6371a7511de23f830108f911c623b84709d8f0e2c76a4e3f8d9a06f263bc1e504b530fe61f8c4b07c62b0a2d4cbbb0b522eb25fcc02f061529a607880ef14d124ae274892a97c7014c0188084979f150471f81c695530e5463b492b899e136c49548e780621a6217bc2f71d8d2396472832f11cd2a765f18a9d045a09045544a9d953a08e45e74be397c62b1c1158bf895b73f2c56d80f515213f2e07b80f914d13f261b6836706153f1e2c084629f8b0b6409a811c9f870bf42414ee1997a3b841b74fc180a604227dfc29f05362e1a5fdc29f05362fea7dec5810aea19027ddce9906ee32927dcc55f19e20722606c39f1ce92fa65f4829d18193ede1cc8de09c8315041ca8e40919313744644a05801e28127cbc011000a052a6efc3251bbd3a161c186cd18f23a5c742809b1f2d3e7e3178f9e9f3b3b1416a8fa90e093cce29485e48d6f1b2c2f2441985aa3ea2011c4190d6e008a788c34505bd03867ce80e10b2119d60038f3281c7001c00280e28103)))) (q (q (ReplayFast.packedGroup 6 0x183435d4c558aa2352400681d497931b3463c8c8e971701fc0da4b8386ea0d045a0cca308092c7e1188d589637023c019800c962b18f46704b0384da3a846674a9580b2341a545c5190ab91afe79286bf1d2d16b62a78d80842316b41178210947f177c04983f6801b003463e4a3b801a3baa449c00d1d8d22360068e5890f3003477e486b801a3b8242fc00d1afd21260068ee48efb00343be4825801a36f2409c00d1cf520460068e609013003467747fd801a380a3f4c00d18a918ce00686328b2300342c84021801a00823efcd050fbb15fc1fb441b88362c6c20e8c448837106c20f8b148fa7040434c479b80621e6a3e5ca8f07c22e6a340c51d0a7e1a023e3c10701051efe6d784be8be327f44d585f113e11ef62cd85fe8f7716f41288ecc8c8b065c32247b3849a408a3d6c7cd0fa20aec3e747a594aa18344ef478f805e013c0cb80828f1310ec62e473388b213b423e41b9825606e2397c36d06ce0c0a352c00d01563f0a32ccb41151a05ec58f4601801a168c73d45e1947e132451d458d887a10cc51c4589986a2bb41fe8c288b07160c54a82311705160e1228233151515ee43e8c6f1a39156e24a8bac87f70dd42cc43c381463dea04fc4e90682147c04f410f81b60ea467540e1875236e200fc55300c90036435800d003e2232006c557001a1a7204fcea90ea61c6400ac37507f5003600a800d021e2234070809f0fba1ccc44940e1821e223429f851f01c2157a00ac0150f490a8e1ac81bc802b043c44680150bc2147c72b884881c31d24635872e802b00543298848802b038400683871cd6160c00a83a504da38b476f40158b06005467b40e181c20f0c735800d01e60a8c41243c38b06163475b8658854739ac00680f305461e3c06187de8547100c3f440f3874a333a070c10f111a39ac2c485830af616341e183a5074e038428f8b8b17922c0c15180f320121f4a1e1c00d070e39ac1da8ccf0696209416187fc8783136c72b43bf8a7e1eb200dc79f1c1d0036408810f111a147c1df86a5085e003400d855b0e961b3429a83c306fe3f9c0dd809b023e121430086850781180600d851f06fe06ec08f87c7098e39a430087b30f79156e352842f021e22342b084c70f11006e28f85890af617fc00d88130f96156c366874b1ff5156e7348fe710f2026c1e043bf821e00343dd855b077e217a3ddc10f001a0efc3dd455b821e223428f86a5085e14fc00687bf0ab61d2c36683bf10122fae1bf84048fe70e9c81346b98d7208ec11f822917d50036006810f111a1a94217851f0f4a14fc2af874b0d9a394c408400d992a00341a5807f0b0615ec00a83891c5a33dc2e88260801b1a94217810f111a003429f8e0f0f0a1c3c28f855e801b160c00a8d610af6174c006820316ce1fca397ce0f10911a9643586a50e5d3266274855c992b043c34a4bcb87421834063846a8d031aac340410f821e1e223c9c3db07d22ac23c7c78f0f2603143e9478f819e031c3c74b7b9992346a555c23d045208fc5554b218a3e2fea510c53f1d611ece3d98e6291030e1c65f406581b601921e0c3c12019201671f874a8c0316242bd86011e9e201243ac5971ae6360a436c12b1e5921967238e688e5f1cbc5ce486387c62aca415c405025632321dfc4fb077d101e20383ae8f7f13a426d87be900b20ac734880490b714943178c9490af06ec366871307f520be8168b2290370e5c40d4829955e0f8c600481b86e63dfc7c0480d85aa0ca47d947f98ca60ccc1058bec8feb19446638eae8fbb0f042fd80b30ef51f1e1e187c38a6a11fa3d9ccdb0ac11eb6220855e8f3f34542ac479b84ae08123c5c54f09791e261df886a8e3b2ecc5a446f185aa3eca377c54f097d1ba61cd8ec08d4f0e9c6ce46718c1e0ad22cbc3a51a5d0efe5cf83bf07be160c2bd85d117410efe1df8b9a83e3165c0f8446984fe2dea1dbc3a91c9d08867e783e107d6307a0eec3df156d01961d481d68037019400f801a83b7159c2b58516805315b428b401f88d20efc5cd83d9021e2e7a00dc065077e1ccc3528b9b173a2e841f183df151e2e7c38e801b0ac21d2c3668c791e4a32246e98625003e06a43388b8c803f17a4013811f01360efc5cd83b7002a0034041808702022bdc1418045011a00a400f86a7024604843d98ed70f59007e0ee81db0f35006e38e83bf1736019439986a517420f7c5cf83e3151e2e741db8015001a1e2c00f822102022bdc022808d0f12021c3e1802900362c840138e728037003400a8065077e2e6c3528ba107c62a3c1ef8b9f003e08843c48087105e1c7404d8f2f08f6006a014c6ef0dd21bc4014879b96fa092c5b54789835201fc5c682430ff1007e1df8b9b00ca1a945d083df173e0f8c547867b05c2007c59081290f121f0c0d48b8c803f007c00681a502851e26170857b0b1a0b943218ba68e3b0efc5cd80650e661a945d083df173e0f8c5478b9d002a003474b8ad70d9a1b54081874b0ef21c74041856119122c840d4822105ca2e32399c0650d4a1cbe1df8b9b07b62e8235ec12b16451a962c1857b0ba1006e2c485830af6007c00a800d0b1a006c352886d0d7a1ddc62f8f251cd2047c40686d1871607d43688c9e8d7b16242c1857b0b1a374c68d85e914422032352c3c1078614cc2428417023e17a4107c20f1e491a867f08e688c2f) (q (ReplayFast.packedGroup 6 0xe4400987fb06ea1a741d784450e2231ac15e87a70e4633743da40138f9215f4009801910e20e441b181e503ce078c1ba87a11d660ebc04d8711051631cc63587ce803320543f840138b16161430781e5002600640758821100f3efc403457d803a214215ec5850afa07940f1807f057920561908b74901f03f414547cf8f221f3a405c8710f4314a47f1401d8b0a15f40f281e30f42089c2e9801d07621ae23d0c01d07622dd43fd401d9cb20072005c00b0f41200619182d51f55002e07688010015201e579829d15fd1f461bd831e8f6b1f4471e8e8310791e9e3d387b51d5d1fe617f83508fe30cbc3f8427b88c636aa005c00b0032201c3fc827a900713c452c48019002200a403c1e703c6200c13d838f0515200e0f381e307120a2c00e480181da002c00c80b70ff338fc05c47ef833a06a426047ed86ea14a40dd47eb899a3a923f2ce110e211f8e1d6869689bb189426e47e183ca079c0ac8e7105651f5e08f8f588fab15440ea47d19bea1f8a3dac6530f691d96114823f17f91326291862909921d923e6ccd91fd91ec6814852d1b811ebe3668e628f5b361c56f828305022b4a3d5c51d0d151ea646383ae8f2f13a472b479586ea2d02391c72303ca0eac1ba83af0e221c4c6398c6b0d9a1e443d386d70fc11e467468f4118fd1e3626d8a8a8e470e541c987d68c2b1504274858f8a3a157226ec11f18f511a60f281e707522ba21b8c53f0d1d0c1626e8a8a857b174412f427b90a236f43d041599042203c15e8850803b163c1b885850cb621140ac83a5074e0e440f28013003a09ec1a2834702da1eb42a683050fda1ea4329815316ae0a6c14e8e1e860b07940f18653060a1ebc0a98b5104522d5a182c1e50576082c3d5815316ad09ee1b8858f0b0a196c42283a503ca09ec23483050ff21faa234c1e503c61fb4329833317da08a45ed430585761fea13dc15915ce0dc41b181e903c611a4182415984f60dc41d283a7072205643e787d50fae1f4413382d506f20aec3e686150f4e0c9c38486fb0f6118561a58b7482b309ec1b883a502b2185439188008c2b056430a837107221e5c3c682bf1016200a3c6c7950f221e343298f9c82b318543f281590f2f201c15f879682b30dc42a686150fca0e441d687ef0f2a1e44329832905aa3ea43bf87050d220c6c6f0831902b216c23f7c7e5057e203a3f2c371074a200440a83a5102e16142be81e50b1e078c32d865316f207b43f6834b1be518562a6827b06e20e941c886151002205440b837905aa1c8c3f787ed03da0c9417586fb18d6370c40b4723874a205c40a82d507221ebc0a983270fca1c1439147e5874a205c19382d506f21bf43d8c12905d918561b886150fca1ec42bd88388f63007400983a702da163c2c2865b0722209c3d8865302a62d32413c2d51f52202e76087aa8fcb1fbc30a854d0fca202c41347ef80fe22e23f2c37107221f9440182bb0fdd1f962a687e48c2b0dc41c8854d0db207241d2858b0b0a079430a8fbe903b18340678e2090170dc41c883b118ee1f946dc87f08fcb0b547d48ddf0fd509ee1b883a5072216142be81e503c6391c349827b1006201c400880b0a7e377c3f583b11be509ee723858f06e2161432d83a7074a1a4c3f283b1108a14fc0f188330ca60de4194870d04f62f6a3f2c7e510822074416837915fb1534133870c95cf0d147c3488f8aba336c7f344698b0a32121b8c37103ce07a41c4836e86e30dc40f381e907660dba1b8c80f076a0dc40f181e50d72089c2c2857d0ba50dc6234857d0b1e078c1b88385111e2dd43f7852b0c8636746538afd15cd2dd67368f8695cf0a0c1408ae695fb026c630877695d3036c158446988d232f241acbe504662f4a3ffcbd904fe2ba2234c4690f93089c2c2857d03ca078c2e98b6688d30e142be858f03c61f2441a87ef0ffe1fac321862b08d120d61c283b30b16079400581e70b1e078c00c8f871cb63d5c3de80b701fa2e545ba8b85178e0ac457e82e305362052234c46916ed1f261c281e5001600740f187c910061fac12d88b9183239ac3d547c9870a0794005801d03c6399c12d88b91832398418a87c91cd620d2730c58b0afa078c7304e6b8b1615f409485ff1649399e1c283710fde1ffc2958e670daa1de431586829ccf1ffc295858b0afa078c0de8e618bfe361a45cc1e503c622e272dc58b0f7a163c0f18adf172a2dd46c38f5710060b8c5e34e5983ce07a41c3836e9c8f20cc315888e9c7f17ec1c78fd08f971f2c5cf4e03829e35026dec2c9101d36e62c2857d03ca078c2ea86b898ef01fc63b4db594ea2cc41ee8b32866f0dec19b4d9d8fde18ac3ff4d87850609fc5ba4d698c7a35a26c0c5bb1ad935fe4658d73888610dc4674d59887626da402c359100934be452843b124d16562ab85951241347615b881305613456678822299ef10ec4b741dd83ba2ac2678c00f000a02e2677ce87038d33ae1258ecc83a7003c00281d2973314a40518fe297272e645c886691725331e1d48d488857150c21c83c7085503be1ba877f0f0a1b3463681bd01de3a32651c15509a22f3a0e8c3a901b607420e9c55110be035c0e94c959da633c43c44c8f89a2157263ec4d11d4931be1cb83411bea318c00a4c5d83e62c6c607460184da0ac465d86010515215e1ba88568d93065436483ae8d77) (ReplayFast.packedGroup 6 0x197445c43138a520e8c3d083131fa50cae29986a50ea905363008d4481ef0ef41dd814d1cbe1dfc07b86d918fe14fc28f874b0abe3a3420f8e0f107503de19580f7029a147c1de83bb0a7e25443c48eb70a111e260a6853f0a3e0ef41dd8e5f0e9625447f684e510c1142627287da86570cac0a6851f077a0eec29f895109ca1ee2195c14d0a7e147c1de83bb09d2254207bc14d0a7e147c1de83bb12a203dc19584e90f6d03de07b832b029a14fc28f83bd0776397c3a5855f0db21dfc3ec8c7f1d1a107c426432b829a14fc28f83bd0776397c4a887130efe0dd41cb8fd90cda0eba07bc14d0a7e147c1de83bb1cbe1d2c2af832b01ee1e2421b879881ef0cac0a6853f0a3e0ef41dd8e5f0e96157c28486d5109a3f4c07b879c86570cac0a6853f0a3e0ef41dd8e5f0e96157c21b8837029a14fc28f83bd0776397c3a5855f086e2b9c5a687c51032007c42747c5829a147c5a6839d077a0eec29f8951098e142436a8e5f0e260dd41d78c5b0642047c5a081ae8657053429f851f077a0eec72f874b0abe10bc28486d50e26213441d8375072e0ebc7e9832b01360ae43fb4509829a147c1de83bb0a7e14220a6c14d11151f061ba815b0a8e33ba3d1c3951fc51b86332867e8c2f04a419e8c968afb0dcc2cc44d7811e06b4784802d0039101e357878310f90ee620387070771126606b80d30039125e28e87cd19a50ee63c08eae829b0ee4328814d16e910d62228d3e8773221c0a6c3b909da22141dc84c715e62244349814c882331fc20f8e8c87730ee40a6c14d10a50ee6208849707f20ee434984350f4622441dd8616886b104424b87a3087e10d442c44978a9e21cc434852f0ae221fc21784450f461c5c3e28eb70fce0e8c3e04411812e3374349888511222b7c57943b9829a0ee4349852910950ee6295852910ed05360a683b9072e125c44343b98a9e0ee4297814d082212642b886e10f4621fc2be87e68823153c2088499898e13b42788b5088230ee4297814d0ae21b843d1887f0e2e135c3e243b9877221ca0a6c3b910aa05343ed8551108e131c41f8b1f093210420a6c85b098e05343dc84f1163e218242dc3b910aa211c2a78861118e20da423c52f01d215c226ecc790d9a3c9426e8c889047153c42d472b8c6611fa394c63d195d1b861dc844510e515f621c8afe8823104442e44d790d210e41dd88471796208c1d48cc71c9e0304443857d0e523722236c52b16350ee643d8397077221a424b8a3a8773135c1dc846c89af1f9c2a684d7075a2b4c37087c488db21a423687a28e2f13ac5cf449789a6125a370c52907760ef428486d50e561c5c1cb80150dc21fb41908d7c95ff0e543e043ffa03212fa1dcc42f07720eec212882310fe21f4306854907fd2b9e1de83bb15fd104620887b890f721ec4428adf89be21a243dc4d7173d1f060628ae688db10fc23644d7898e20fc5ab84ed0f82135c1de83bb15be1c44294872d0a9221ea5bac65d175120fe26384f10cba2ea458f8653107d2d5e2638b518f8a104444247c1963e1f020a6c4c70822053442e849989da21820a6c5470932053474f4b4d877a0eec2a28dd11b912d060b2886095d3047c57444d789ae2c7e1cb849688230ef4292812b08221b5a463c65d118d125e1de83b90ca237d42a2849696370e5c1bb885709ba1ea257fc87d0a923742579c52b077a37643148d2c95d318f463d446d87763c2c294846c95cf0ee41dd854b1902072256fca590f812b4e2a683bd077614a4396871110a629661a080148dc30ef41dd86e0947f0ddc73746e18dc2071a51dccdd110d12661de83b902aa1262446c88d018e030c4b7488d93b203144a541d98fc6076201ac03500391406446850117950efe1df8cdb0fa124061978335065224024f6c3771d7e1a2a48ec5310d1106860d08ad692070e5c1bb8ff50a3a0ebc33686731bb63f62446c3a10876183468c43bf8a360efa11ec231047a2f5242fc0db05691fc63f88129026224723f8c903025627b2125c24b0fe116862d085df0041002e0058b1a83a7002c0e9485180163152424c00b18b91a9600586a4801b002c0064811801628ea404c00b11191ff6005885e8fc7002c42447e180162042319c00b1011164600587fc80df002c31940218016164200ec00b004100661ee802500dd002e00e88510fc6006400587e0918f19545d441a183422e7245cc653175121c63288ba890b7116427684c0908b0ea47d14841806e120a41ec48719f120e629b8688906719446fa84d71ba90346020808d01a120b601a8d3c904f33ec13044c58d0a1312410c2590bb1205e0f882811ced205612b85d890170bf46c547fb801200140b947f1806234a23e7c51f072a1504274855d179e1d2c36687cf06ea07923e7c17d18b51f262778d68837314940dc47b58262216a3d3c3271fed1e6e01e8b1e8b5b13b42d647338a5a1cca3bec24d205d0b9e29b8ff080570b9c01541cb8a9a072a3bac36b0ef91c8e2068a3e8b17167c3cd45859e423b8a250c543094115f62a18ef488d3166c68b440787363b1215ece0b0e9107a621d899c83cf13a472241e5880e15720f1c38f0bf61dd20acc329002500660f381e9071e002c1b7401385aa3502005c7c9003a002c00984690afa00641c8836303ce078c0ac8e3f0516026c4054013801600743e4857d0032))) (q (ReplayFast.packedGroup 6 0x3d4a05ccfef00ee0e941c3855701723d1c1a2844f17da09b417b828b0fce345205ccfef00ee155c45480b917da360a05cc8a91fde01dc1d2826d070e360c1b78bdb002e002416e8d3101720532454cfef00ee360c227cfef00ee0e941c3893b089d227672b889c909716ec25e44a58cde313a03bcfef10963adc25280771152039c2ab85d91afe113457c8bb70b9e22aa454c8b1116615ec454484b894a212c76884a500ee22d42ab85d91afe11347ef484b80ee129442588b484632e041188a92913713a4590484b8bb202242c144a590963fbc1c389d309b2212c7f780770aae0d2c1a2889f113614cc33a8d7f01ce11342528bb493a70ed41d380e6909701dc2ab8d7f089a184445d8bb9053e2be226cc077200a155c2258b9c895712ac6d143cb8fd20a2a156c5b5079506c67078910817f395c4c940778aae3fbc05f8c19109602b475b807701e6015c69c8d470d6901de2ab8fef017e306442580ad1c4e3adc13682ad0d2a351c7c886b5069634e403b84d8815b35142cb85c31c4e09b41c38695121a351c6418caf1f221ad414686471f2a0d2c10b80ad19d613bc31988730361212e7f780bf1832389c75b83a504da0e1c2ab8e2d18aa038c69881891ea6212c4e94c55870e38b46a285970b863b342258d3a9833113c7f780bf0aae351c35a80b51b06075c5f6cd470d6a09b41d28f53016a0e1c1468695121a3b2410282490b2e34c47d18bdb874a09b41c3835305be320c0798f531f4927fe00481f713fd20b6136838710592f6634385f51b55274e1d2826d1f461a5249dc26d03ae3e5405a866106a51f0e02a8cf4889f155c22790031739031e063893a8cc30bdc145422f88b21f0a0cfc59b1ec902fe2ab844d1fde02fc07383a70aa6067c330901e84530e9c75b8353076902fe2ab844d017d07a62bc8cb0817f3fbc0cf8bdb01123adc76880bf0876110c0f482c313a502fe05f8af916fe0a6c5ec822f045208cc5c78b6f176e0d1c7b54bd98a3e2f625edc557089a34ea5ecc97f192a24da330cf171d6e02220cfcfef070e067c1da83a701ce155c22688bd0cc12e4622c8bc71722020a5e5c26f01312f1e017847e9723013c0298de4970b357c25f4b7983ea1cba5a6cce316992dde67d8b4c8b470a442d185fc969b406c130c261203a096a26cc26104b6167c69340f181e22bda0cfc557089a067c45e80e70cc1067e26c8fef0762154c35381d518ea19d40cf8ada9603155c27d488d960203c454d44d98aae113426c4661911a2be226ccfef07620d2c26c867501ce154c7908c7501062b6a26cc4d908b23fbc1d8834b169a02fc69d80b504b2020c008804f00a630642618baf1aca22f43308dcf1771136626c87f18aae113226ccfef068a0d2c2ab87f109d213625a8c4e916a120b635a882d05192d5e5dd823317012d4e49689351d7a2422252c3a70aa6075440880950949062613683871bde1ad20bac17514e62a340c48a9296372c6c4a542778aea09da5a8c55709b10896671822509852d3669d80bf19e23c6246fc0c3018e237a5a0c3a5070e35142cb8b41190624346ad8d3496830e9413682231a8a004442545a38522168c1454b1f9f260dba58dc50112dd2ace1f58ab295ff033c51d45eb8aba17ac3a447c98a6a1f22579c50d1d75239e473830290570dd41a0882a95cf025428b475f88b212f402e875e928f13944a3495f858a0b2c4c049518b76130a404c53710110ffe272895e831705942a983ff031521161368844917b10ec6b98a389137155c27d889a8fe3051c5918bb508861fc244dc1471192226c59148a392a202b400e489b9136228c09488bc95bf0e547ba4ad386a223fc5c84a3b8a823ee24f2c5a504bd178e2f18901812a0fda47fc8ff1202279247fc90106820ce447f49e592160cf44f24a1d9dce0a2a4c5c335131527fe16f85811ac127262868d8892a3254400e49c589b6276a431cc2b10c6306a4d6c397074227124c8c7e9013107661d481d892a31fa43a2489199f6367c667488b802e11846d5487382ce21ca443c4e909b6249232dc3f70b0e15fc32d48859cae280a43fc36b1e421fa20ebc5530752075c0ea81690fc521ee1998fb690ef059c6f6487382c20072434ce0f0ca60ca46eb4407880e249a430c87d124d217602c801c90b736bc3af472f8e5e37a4184485983ea327c14786851dcd215639185168d8315347d7458f92562ed20aec58f0561000e0ae86c10005214e2fc85f50041213e6d483fa909b194c4ff484b99060b7a420c65d107f2ea441dc653143503be29580ef1d5d20de16a83291f3d20663298990803714fc00d47679eda1d743b385bd01e51fde1bd81bc8fcf33c469c47db96a63cd23eccc831f691f3627990288f8b332439347b98ca626b23dbc65313911cfe0fa8c6481ef047400e40d181ee034235fc0f70d7d189e07b86268d0703dc7b7400381ee000a0d3c0f7034d18c607b873e8ae703dc2b940fb8a4618c4341403f9d1a00fc07d47ab8ade2e7a3d0c52b0bc910a67798172880f101c214450f89f2143a280c43b0a010eee1dd8a1c8f3b13a4753479989d2393236fc6df0e951e263298954843f38ac10f805b0b71141e63585068b1f045c2c74755950233643c6458f80b605ca284c7110e921db41d7841f8b1e19cc3d541ff83fe36b442043bd86ee371463185988777) (q (ReplayFast.packedGroup 6 0xee452a89a51f5a0cec50f82d50e0a278402389771d6e07447018a62808f0b541ce865306760de4444854d1d5e1c343bf878104d609a437e870705d60ba418d83190c5a011c10682d68e0b0b54329870510f5295637d8a31077226f44fd8379071238b465f89e1143e2bf44bb470588321c121dcc9fb126626f41bc8a1f0ca60ee44f0826714ae152438643b98f4e298c00f83b912ed24863588d1310bd1d76818875c864f0c9c49049cb89a6372a4e0c9cb0dd22702490c33d13cd0d6e1ad8ca89013387420b46b38f6a1acc4904801824a000a2fbc5f710111bee1d6869c8d0714a419b418b83163942313c6fb100115ce32e8a1917510b5e34185730c4e0b5c17548fb84da23ea491c0a90b2221cc03981b28a0f141c63b492186f63dda0f5c37b1b7e18bc0f549199b7e37dc3da48fb83a20ea406d815f02c626d42c88db091bf01cc00e48018262200209ac13502760072400c62f10010e6e1b5836906923c3a149c3090d0a0a4a0f0c32f0735077e0ef81e10e110df6194837c91bb237c47d80c511b11ce60a7849b8a8a194424d8cd7150112462a286510e72126a216c4910859119e23381be8f3f2dec6fa416b9a92352c3a7836b02d605a43cf42998ca60ca41fd82d5053122ce2c8828e90eb0e0c5e440cb9e2a032a427c28904bd20b60719012880f101c1e746d39f1e3e2a236cf031c3104ce099893287f70dec386413382661a4c1fd410d88da238a065cf511d1a3abc08680cb0ca6000a1fdc6d311fa0fec3888c6b10c11b4e3698921123622941cb8b99065e2452409cc6b1d5e194c48a47ed8ca6213a369c42511c624547c783fa8cd32ea46568bc10cd22f122e3c4bf0986117c36985c68e7f1a142ed46bf871e1a247a78f34850b0a1479a46a1871e17e42ce86888d1734141868fc0880f2a5418941dd9fba08840ee43138b8233ec15a4133926624841898133126a1a8447b4315818a249a099c921026624d44528f2901461b2c18a8c730bd21a2c4718c0f105a101a345c8a51ed23b6447e4133924224d404b868b11fa1844493887d0c1a1dfc0998bb88d1710947b488e28b2f21d46a24527821a1afa203c40711f911b62bd89268647053c411431392420c4c48d88a5126a24541cb82c50592028c5cc88fd11ee0c54807832304da17a439f890886270c4c48d8935126624541cb84250d4223f447b846d125e37243bf8c8b0582242474281f511dd11b649a842511fa246c49385270a920fbc43e877f0d9a31e426e870b0fda1a2c233892c8627165c471831311c6245411b892e862711b448a89350a4e246c49383770d420c4c2bd8ef711ee026c47e8ef9192111b648a89351266246c4848b53064611b22cbc9231232243c46e854d077913fe0ab815512a51106268853f073a195c22084ff1d39027e28f858d013e292c2cb874918d6372450744419b92055c22047d984e60072265c1570cae132a2cbc53b191d0bde17b8e7c886715fc76f431f886622ca04fc09f063d110632b8e14863f165c1ac831f08821f6463e431f86b20c7c29f84d10a3615643ecc74918d63724460431f8a7e134428d85590e9231ac3a586cd063d0d662c68840863f0c7c1ac8df48b2f1f6462a859709a214ec28d855d0e9231ac6e48a008b2f134429d851b0aba1d246358dc90a3615743a586cd14262fb460c859713991f662c687d88b2f036c1d3838704da360c6a28597136a320c486881304923ae23ecc51b14aa1f6450d4c198a363062432cdc910c926d606d8f3903a1240e32e8870919b0e8c65148659e2a250a3f2c6511fd11b861bb83970a7e3fd448185090e2631ac63c86e11fb11e663f285988b1b163405d89208b1b163443280bb003e14fc03b88cd0f3226d2432c0bb12d63a0c50740bb9902400c4328c81017521966408c970a36219264bc077116d31d62f18c7507ed3206640855300ca1632640cc8118aa238a1fdc91b07f62452640cc811fdd324649a8fa71235320662a8c810e9216343a586cd074a33fc1368e6911ed32062a0851b078716542af40bb80ee155c05d83c298ef31ac6398f510f22053c7804c7584ea0aca632c0d501b2007262acfef18aa146c2748c639cae256262acc550b1931867798ec90bf2324476d859101b2347262ec5411d6131562a083a518aa1d243a58c7319fe1b3468f826d17d931562a0851b19311f6621987d8989f13942ac4c1988661a3a5fbc07b04bd10661d084188b1b16344eb851f0742291c3068d1911e21652408c0d3102123d627484db11e92c26306896e93ff155c34a429f93fe0a7c14e8b0896ff2ee414e8b7e97db39a44d74bdb8272050400e4b85970a12f22c6c5570b1a111c5ce4b198ca625624ffcbf705362c623e0cff91399113e00289fe87370e6c3e042f7889e03b417b48bd917a35fa30bc37b0c2d2c861c58e12918f122446347b380a21eca57fc077108119866c1826d074a0e1c33047a986ea1ea24e9c39519dd24ee057810a91570cb445545eb8a7a13a42f548f189d22fea45ac26f04e20fda459c39f15fd219629f886491570dd47af48a9805e04123cfc59105211a3e1d0860d0f3e1a3a3ecc4e90035136670788f0889f274415f89b085ef33b416489a8829b03d454640b98c7a1212056c2f71e8d01de05c80771fde155c26c8e271d6e351c0568d31074a09b41c386b50fb2) (ReplayFast.packedGroup 6 0x3420fcc30507860d1c1c283b90a3a07ac20f85410a121b0409f826918ce0da41c88303060e12a40fc862519ce13bc49181af17a2053c2f4867d038d09a61a3813f070a319c254836909de09a464346c18a820d1c1c28c6706d20e0c6f187550efe38044e3450983d60ee420f851d0a122bfc35fc2bd1fd914260f583b9083e150428489a88aab149c0e445098a1213944ea45099c9a22ea20fc51d1286251c72b43c383d60c141dc83c30a8214740bc881f13a20e541bb85090eaa31cc62c81c90a4e1b3436a87130e961de420f8a3e8a4f010429381ba87871474370894487730c140f583c3068e252c2a083b9139e12a470786530f0a354c387814f0f1a35444ee43b9877212a43e489c48773147c1dc4539868e0e140e381c9029e03040d5826b00e601e41b6874510f1113e1bf8fe7013a0fee0dd802710010f0e0f583c3129627444ef83950a710f0e4f183050f92271418287c913b614641dcce5713990c160f588fd129613a428f87c083d70fec1e181eb138634944e841eb87860fec1dc89c3089e27442ab869511fa0e9c634855703d6155427489a913b626041a183048aab155425443b987860ee2227c09f11f90ee647e86bf07721b043a48c6b089e2bfa360cc7d13bd1afe03b83b989d222ec1dc85610e961b3472989a88d6f16047ae43c3878627cc43e87850e1e147c2e189ee85bf188416f46ad857e26aa343c675202519e67268d5887870f0c6928fee8c5b183451545eb8ca221322f0c51f099115ce57f85398a3e0c9a285c3351c190f0e285851f07f614e44ff8573123614f443e87850e1e0f0c1d38c690aae07ac47782bb11ed07ae65785fb03d63ffa2e1c53d086e313a2b9c51f0bd514e6493851f0f2e284a182c37f17d621bc366814f0e96075429c83048aab111c353814102721262285c50b0a020e84306889b1149142e49384e90a7e147c2ae850b0a7e3934467450b8e9226dc63584cb9e2a2bfa221c4431c910e6e197839a8993133c3f244a98cba1edc5d4444f9b922732223c537162910ee32e82eb17510fee1d68fee85d7194441d413b85d604ec175816500f206b21dcc43b13b10e6e32a84c8866300b46a743279fda3df43a4431d806622a218dc39f1be10c3e299872a81ef01e40d180f6847308e4582421f843e2a845f2823917a50b6e10d8ab4850b00240028176843f087c11682411559087e5fe822b1595086e10d8ab31855086e1f283e7156d082e02a8d111d2507665918b1d030229ca0b4cac5187e0f7c55e408b800e3a2a023c047011617ec1c780b319763c4c3088ba481e7078c1b5838f0769022e023838f01e6086c045826d01c2036c1d488451db618041588ef3015e16442e1821700b6214c0ec82850a163f6a045c21b01e6022c0bc80470d3a05a410f8f130c22082c5c342d990221a9a105ca1f13c2082c4d242d785ae098e39e8f3c845302bc765421b8116287c741897682d30e3c0fa834510b21cbc057821b05b205a210dc3451e1e0dac6344169828a3d3c31e88591bce164416d807510a6086c39a40f3808e05a4079826d01c221140e88c831eb503ce04580f30452279a079c08b01e605a41d2804704da098c374897684c728344ab852919fe1ada0b4c16913f508a6741894c82d3011c079808b071e098c18783a70aa61a9c11481d51e42034c0b487e10b2201ec223810a861f0c9c18789c112910c3e50f837b1f121ba43658f3312d1098e0458a630f4e287a110c8b50a2d03ce518808b072e293434189fa81171a74079808b126507ae17e90268117011c0f1826f06d617ec059828f195e16941c78cbb17a23304045880b1b220414002877b1dfe17640758513204a3adc7838a190cba2a546748c51159a08842f040f3808e1a7409980f31c4e0d1c633839b0c22287c52b89e1134a18341998c0881e7011c1c7869d026603cc05781eb04c609b41d28e2d051a081414cc575121a3b7a131c1eb008e02bc054838f04c60c6c71d8eb70ffa294c0ea850b0d123cd4132831c84c7011c4408cc1072225dc52b89e1143e27ec2a6887d0f021c1c14c41eb808e02a404d838f050e17e414486870d0a098c47d83a51c5a30447d18b4106420b4c06c80fd0b22046c684811717b206b42aa84a919c22ea432989e703d62852131c26306363adc529830e84c70d2c03f825b1c0a098a15cc5350d7d03ce023838f0d3a04cc07982b8863b287c1fd89fa863725dc4f08a1f13f61b044d242b98d3a04cc15c8eb70ae50c3e4f08a1f13f63ebc4d242b992ee295c4f08a1f149a27ec2a683a307de18340678faf08d6269421782b881e709b41d28e2d03120a2c7d18009089e0b7c64180f285d73944673849885d30e5c5c142d78a8a132a135c1ab04d301fc79542339fca1caa106c3131a09072e3528414808f1bec5188047041a072c4d28e2713c20aec4de41cb943e26f4023820d06fe1bec5188e2713c20e841338347071201fc6348cbf06d225dc3298ead1d5e1dfc3c0878506c21ab46368233061e072c0678a568467297c5218b4d1052137c33c420d937a24cc10689a5143e0cc41ce865304d22784741897700ca007c0e8853914c6053c34688330f021c1c119831c84d30aec4d2420d808e1bec5188a1f18d2302c1d389e1066a194c4bb8eaf02a61e043c2870718da0c7414d81ca808f27ec4de86fb1462))))) (q (q (q (ReplayFast.packedGroup 6 0x104a1e0c2d506521aca0fcc2851fca340405e403d8a3e0b8401e80bb099207e201ec03d0aae389c34e435992b637244ba431f836a06ac2638fca85cf15042ae874b07061d542f6844e85530dd44e9408183a2058c0af80db075201e403f8080847f393c21d403d9fde00f415482e101e627fc7a383a5071609b46304217992a294201ec03d013e16340c7c0b70cba22e4489403d847e0b8407982a9007a155c10b823f0a66155c22c818f098e1a54122c63d08f902ae13980d507e602ac04c421d8212042c06c86a4842f05c43ab869d0d2a19741c283a518163d1c7a782e70c6e2ea42f98021048a05041788273003a085c10e85b70782092e05b8818848b18f427c8482831f0b840798557031e302c34e418f85c203cc2ab823f055200f434e8695070a0e947a38f4f05ce17641228757088e05041788273003a03640c7877d078214fc751874918e631ac3c8893e848b3d3c6aa8c9d088e33cc06c818e842f036410b423f96a210ec2ab869d0d2a0d6417080f3181600f42ab84fb0bb20c7c5dd83c1048a08fc549824b16e10f0e6b8810887832d9c6d28582863f14fc18f8a8b0e92141c49f43598aea15dc2fb431f931e23a4741893c862f158c30742a98aae1a7417080f31816113445e80890bb22a445db82451ff908c61d29026842f373415a821d0ee907f60a081fd1f91018603a821700c1073e7ac874a82bb340c6b6410f87ba310a06fc2c912f903760188bf8817310dc49340b78912240a040c7d90445016e1bf851f03750116672831f056900f62ab869d007a0b8460580f2807b155c34a85570d3a00f417080f3008a036c225809f0b2a0d64244865d00b62ea47a78081168e12542038baa81030b84079804501be037406d803d013e0d6424483a9085202dc04088ef0eba0a9c2c1405b8aae13d42c740458aae1a741c28695007a0d6424482e101e60ea42dc815d1ab6324c0228f4f2062366433840458aae0b8407983a906b2122434e85b902ba324c01e809f0b2a13d44958bb5008a112a01ec5570d3a0b840798c0b05c203cc2ab803d00b60ea408785330eae1f8c0a081d50a2202e434a410f86b21224495855709ea016c01e865d16922ea424a8bad19ca36045ab8b81062e264a02dc5b9007b0b84079805b01b6302c01e405b870a0d6424482e101e60ea42ab805b18d2043c34a87fb02ba011431e8f4f1c520c2c74a818f8212103c082404585c203cc1d4835909121fec63489b51e8e24841e0855709ea24ac5d685a917762bec022818f1dba0aa42ba8bbf0406108c5b8823f1339063e07683ad052e2e045ab82d0816f0e143fd886a807b0b84079805b01be073c1c2835909120ea42ab83b51a1e02040b9803d0d2a14cc31e850f193500f61ac84890ff60b8407980df01ba0e141d683a90aae13d44958a9310d610a415582a71a9e2efc5c0823115ba00f407a85b080b70b840798c0b070a0d6429d848905c203cc1d4855707f20f0c1908e170b72144434a865d029e1fec50280810c7a3d3c39482e7016e38a431187711a3a29a41b6851f0616157408f8d0f0e9a016c36382b5031e1ac42c1889687f30d64244855709ea24ac3f888bd17690f0e17080f3070a3d520aec36d02b90d6617080f306b2007c420435986b221042ab869505c203cc7f78aff0fe21a9c06e80df07f209a41e18bb505c203cc7f786a701ba037c58083f997b6111a1e1cd2f0a7e19e428f855d0e961b3445b8beb11a10f0606d83a919ca217c18fc2b1190624342e08774821f036c1d4826d0716043c0598edb0c0109ae136838b1cf109a646488f51c96221a0f2c15b16c5072646e889481e702ec2f083048177210418281c901e6155c34a851b063e0fe405d87c914a20f0450941c981e607ac2ab869507f202ec28d87c912e20f044ac41b18e96405a079cfef036209ac18281c913fe03cc2bd8a4681e70d1c07987c90a3e079426d839f0a8239d42ae80cf136e1d2c366874918e60dfc7f381bb013609a21dcc527038d07262ab869504d606c418287c90a3e0ee41e141b184d60c142c681b10a3a0724263857b110e116429984e910c221d43bf41c98a3a0e7c2a08e750aba033c3a48c6b14263fe443041b18b1a07240d8841f0e5214e20e4c1c9019e06c420f84c70b1a1b0429c877f08b218f428f86cd1aca047c0dd837f136d06c60e480cf0a3e15042ae874918d6284c7fc81b083930e7c2a081c918da1e143608508883f13a420f46c189d2218229cc57b110d14261cf851f1ce90f0e1cf8c0d078639d2135cfef060a07ac135853887ff01e446f426b8a1225ac2ab826b0cf61a52135c979068e03cc28f8347070a09ac1da839107fe183468c843712c909ae28f853f0aba1d2c36689411fce0dfc04d81bb023e0d1c1c283b506d209ac18386850ef60fcc4398e9300f20412284c077128214244574539860a07ac29c468f92de19f629e84370d1d14e647184e90742147c5848bfa8a1314fc67b8e488953338c5c2444f8706150473a8bcf0aba336c293441f8af624a2026c04d010d0fee0838dbb02150f0e06788ce8773136c0f2c57b14a104961ba851f072a150426d878d024a39040f28bcf0e960334064832f0d9a0fec0de430583f2270a181c6cd089d09a608f8538825f01fc39a41258a3e0e542a087490e9631cc3668c590392316c7e9812f024a) (q (ReplayFast.packedGroup 6 0x14fc28f855d0e9231ac45389171c9a372457f88f8800702742ab80030362147c75287490e9631ac36687f7013637240f380f30d6a230c6a3833a83cf06c424b81b11d4a1d246358dc90ea61c647c58a0281e7027457f83870dbe3a9206dc53f1fde01dc28f855d0e921d2c63586cd1cc61fdc04d889d1c9a0efc26c809d15fe1ad46e485fb121d01de00180770cba21c40d8409d8a7e027406d80f311fa06c6001802715fd03ce06d88fd01e63fba06dc0db0a7e027604e8eb103d5036e06d8501124e036c7f7800301da2bfc079c09d1d6e240a06dcfef01e606c40f3853f10c21dfc3c286cd0e1e147c04e801b03d6157c2ae842f098e3fac08f80db05b21dc20f3c3a10a3e22843068d2f1a3106c604e81eb036203ce1d08003004e15ca04ec09d004e079c079830514422362079c1e701e6253c1f883a103ce03441b887af0efd0fc60f3809d0783009c47141e783ce0c142a08eb103ce027401388fc83cf027407981e70af631744f941e78af6009c493409d813a2c6c457809d87820fc41d1809d15fe000c47e81e713b10fc61e08ed918da1e1428083f318e61d241f888bd0ac10fce265800287e313a449343c1917615ec467439f804e247a1c8c8d1059226e20d8c1b112590de600188f91c9624a219dc7d114210b9e36687f6857b1d1c68381e380b204120ddc5fb1b09069e05985fb071e32ea092c3a11ecd006e013851f013e0af4013858d013e1dc400d891481a32c244a540cd802e0de2065c9eb017f1fb44f4408d8c5a2742020c1650359009e0018027008223ec0468e27074a25945038dfd13dd02360138a2506ea1e6450340419fde009c4ea81bb0006281c29f8387017e32fc7d78996804f02342ab80270d2a000c13681e3074a23ec27280cb0a7e147c02040cb92b20cec4b54027811a139429f800311f6147c0bc8e570aba1d2c3a98c790e32009c1c880cb07460b9c51140cb92ba1b844bc40278a3e14fc00188fb0aba1d2c366874918d631cc72b829702f203b463183a31ea2382474688431402009c50d812513d21f2450b40bb8a6a11f2046cfef02f203b4272808d019614fc28f83a3179e39d472b855d064e1d243a580bb0d9a009c4f440cb89ca147c347894a811b139429f8003070e147c05f8cbf011a19f45098faf1339023627289cd003610dc4ec402798d63abc63f8c730a7e147c1bd81b10fee3fac0ef808d004e048c06580c981a2108406680c90e5a069c249861908ad0e462728ca70a3e3e2c4424379869204d4590433b887a146c272801a865735c4082431f8a86272a06dc00501b50c0e23b81fe80c30364030412f869204ba15ec595026507f631f81fc84d702bc13540f385c203ca05dc2e101750aee08d82de813f05e404f421787162de206dc009065502fe47d81ea813b147c35f4003817e26cc05f8003137e027406d4003842e036c7f7851f000602fc1c489b713760e7c2e184ef13521d247168506842f02fc4d980db057a1faa05fc0bf042e232c7258a38813b150428f81790852147c272809c842f036c05f85410886147c272855d0e9231ac70788c0817f02fc03f8fef0696036c2ab90270722147c1bf8379063e131c08f80a4817f02fc4ff41ed820235c205fcfef01b6000c01e83890a6a176470d821703da265c28f84e5017d07b60f6833b16e62da42e783b1140e0aec6fe89d4842f17644f7898709ca173c5dd84ef0895036e06d851f12ca13946314003800626e400181b1007a26aa0e7c37b0605000e06d8003039e0f041f8851f042d0fc600181cf11a10f064568e4b12d90c961408bbc8607146409880a48377108c4b24003839e0c0c0dd8fef00060d2c2a08a17133e3ebc4ed83a51bf9000e18181cf0376000c263803d07460de403f832486f3147c2a0831f0366047c0a78d5d00b50c9650b899f03da0c945b48f3f0b56226411a43038006036c0e784e512c1073e26d80028377107c00140a58a82073c2ae409d87460b9a020ccff1d4d000e1f88541078212240bc830306f2147c2ae81b10e921d2c4418c730d9a395c7a88e8d037a06ec020809d014a048c001430387e20f042448179007a150428f883113ea0e8c2ae8e571cea2f3c3a5804106050f061e083f30a82146c053888e87e70f0406d803d129e25cc06d897101b62a1448c43c1807a0f0428f80db07f20fcc2a0855d03621d2c63c8ca714c10fe628f894f0a820dfc2ae874b18f227f454089f48783113c1e085410a3e15740d8874918d6382452e43c1889e147c06d89711fde036c317853f078221a44aa43c18c5e0e241e084530f6a254c39885370ca20fe43b1867719a22192227c0db007a253c01e844b8a3e15042ae874918d638244fc444786c63de2214ce3109ca1aaa211ca390af627521cfc39f019e10dc51d44118d961b346398c6b0e9610442af441f807a136c4fa43f3836225c21f8c0db07e2036c28f83f30aba14f40d8896c87e71d2c3668f6112e10fc601e894e861f35bc0a5419b9dfe33a20b1c5330a2e0fcc18740db9fde02dc75b884080df13bc22c855302ca12fc6ab85c51a1a0fc40379000810313bc21140658a6601940e880db010202ac20f851302c6057c3fe819b0d4a00e46d88808884711640c5441f80ca0744055851102c60c3a0d8cf610d9a06c21fcc77f0f0a1b3472f870f1b7e0fb42ac809b085e) (ReplayFast.packedGroup 6 0x2a5c0c28b248247011c34f41138a560df201cc5910072007207bc3651e3503860ce80f681970f3c672901a817f044c07089fd017e1a4c4f540bf8226032c4a780bf121227a41c980e113fa14c416c89f9076e38cc72889c3085e030409188bf088a27cc35d89f08247032c4a780bf12120b641cc40bf868202fc1d6817906a227d40bc8f84817f0eb408980cb129e154405f89090682048c45f8397043627e4276812709d6211c5cc89f0843702fc10d412789da2b4a091c3ad0245038607089eb0226032c4a789ef03e6053c09389f913d219544f9831f0e761e046e440e181c2242409382a2839711140e5412781c2242433d80cb129e044c4f4839d024e27ac0f986531bd62ea40f48d4d13ea12c425b900a824f03844848113065a22ac3ca82690e250386065894f01c222fc18289eb024e0e664fc83b7058a270a093c305024e27aa182c1130196253c1c180bf13ea3adc0f9873913f1049e05f89f5073627a2070c0e1017e27d2070c52301c227ac1bb81130196253c4f4842513860e6401e8e5109e203044f981270a9218344f8887d07de1dfc23586cd18f21c2c392846719110386065894f0226154475b81f3012e27e40a787cd092227d2065c0e101950a8e63789f881c3038445f830513f20a8c71e89088007000c78940478006011a099c003026510460018f448807000c38043f9800623521f9c00314cd0fc60018a628783000c4bb43bf800628c21dcc00312650e8e00189bc873f000c4764379800626921b8c00314ad0cee00189e0864f000c52643238006297a18dc003143d0b9e0018a4281c30b9c48480bf13ea0c1407089f885cf0e8c4f98ecf0db21b3418d811f025627d419182e7000627ec276822e86470e8c4f98ecf0db61cec36e86af018a27e40aa8651094227ba18dc00313f63c9434989fc860b000c4fd869305cf000c4fe89fb05b627d43028deb0c5224242788bc109be27ba16dc3a30a9a13743bf86d91d5e071c3268322854702fc4fa89f90546038600189fb0d26332c4fe40bf88ca05e4070894f017e210406580030a8e27ec418869313fa0e0c29583a30ca237d4201877f0f0a1b3463683b8817f000c070894f13f613cc296846502f220c42a78459017e27ac34989fd070614ac2a683a310ea3ad436c86cb0aaa071a05fc0e1017e253a070c08101c10b6646389e8854700f44f5426989ba27d2091c1230196253a091c00313d627ec21289c3024627e4276808111fe0d4448489ef13e618442758aa68247000c4fd84890246086e637890883f707a466641eb9f7a32120f3c13f0c7a12020efc71314b1073e1368fa1197506f6003800504d603aa0a6c14d15a906c61b18bcc834f000c0fd41518ffe0a041418ae2825b012468387471f2e06b2093c52f086903ce632810481b70fbc43e877f0f061e1438586af18da03ca05cc52b014e346c3bb8c5f1bba06fa01ec003120600f402389f7198a299201ec90301b610944fc80b909e600f205cc42513f20ce40e986110f4a341c05c40db9206036a091c42503a613cc4f789f31a0e18444e184d3078e183462241219766156c5d44113800627ea079c54506361834067842c81c3240c4fc40db92e61fb450d40c98b22042a01ec3731436277c52e803d0c4d02e632e883b1482314c6248c1707c20d3c03f8ace80472a6c5e28bc100462e22052c0a3094a19bc609866d18ad028e312871b0cde31443398c14813f0b6c10d8c3307d230a204ec09d134218ac4c2409d8c5218bc4c440778f8a3aba02dcf1f0cfd00f61948f88804f044c568401b85aa0ca46fd4003807a027400d80770006009c00f89f9088227a200dc003129e009c051851f00060274466801b1ed220c44d5809f13e5006e013853f0a3e01dc00d80ed0006027414b89fd034e26ac1bf89f30822016c20281bd024e0484064879c8147000c013894f00061f3c4f54027800601dc0138908813f0e041d1853f09d2185447887551d3a2f3c73a86810e92182c304864f02a210842f786310d521cb203bc0030a7e029403b89ab088627ba03bc09f00ee028c57f80e101e5028e04f851d00061b844f5409f800627f403b8003013e13a4484409f814a027c29f80031c9a26aa04fc0a51fde0e2429f80770a3e027457f809f0bf6133c3288cbb0aba3a7404d8804813f147c001809f1fda24143a580a30d9a0a8c19340a5917e000e06d80a50036000c26380b909a2139c0948ef10c4a048c2998da71481048e06d80b90006029428f8ebd1cc6048c29f809d003e25c42088a508247134475e8a5c8173036c28f80a50036009c00184c7024614cc096845910ea1d2c1cf853f0172157a096c027073e1334497412381b63af405280271259036e05280db000613a4013893481c31334268891e814b036c00180a509d2133c2728aff01c218ac44f8d2b11e503861bc88a681b7000c27480db004e000c272891e81b7029400184cf15fe09a4274853f0ee2147c2638d2f0abe1d2c3668feb023e08ba052c003099e06c2001c51f0a7e15743a586cd1cc61d241bd80a50006009c04e80db073a0b545fd87090c0e099407083c081b7236c00f818e814b000c0768541013a0a5c28f837b039e02942ae812d02461d243a582e7019331ac63983a31d1a3d4463f8eaf03be0322001c0db000614fc28f855d0e961b3463c8e6319a6))) (q (ReplayFast.packedGroup 6 0x1d5c22e8df9017a0d9416e810b076a0d4c12682b3121a190c24240ad99ba10940b880ab00160e94349852d015a302c05883b3087a0574632807b03f232dc1b782df090902c621281710266180c05881270cb20cf42f840b1884a05c4099865d00f63194158825119ca114c20f80b1086a04e60c2883a816305f460140ad874a0a6405880ad040102c666e842502e202ac09983a50d261974058810702ba1764229841f089e180c3d640b199ba10940b880ab074a3f94111815d01fa17640fc40ab99ba197400583a50d2610940558e270c6e05c43ab813901621a9463282f5021104e6296810b05ea072c209875104d21682055c0ab001613cc1cd8ce88157002c1d286930156087417a86a5039616bc3a840ab99ba10940b8800b074a1a4c6fc845d06ca0ed41a9843d02ba02ac66e841501fa05c47cc8cb703f102ae2d78f9880171a4c08f8153088a337432e800b015617a45d4820f0ca20eea055c0ab074a0bd40178633088a14b4043801901fa0ac415b82190435006622284148017054c2228cdd01560e94212810902160364005815d00661a9431981390032081c2cf81f888a319443c4401982a6111466e810b0212036435283a51a120ecc09c803301da1094005815d015618cc0fc85d908a2089c0c7865d175220ec0c28a7f168e2d1459e80191695112e328891311c2241c200893083f3092c229818e82a70e940fc815301b20bd4082415383f20e94212844b026633cc0a984670e3e042a233c4250ade15a40f684430bb23794232c1dd08a5054e0fc83a50896109467986930c06054c03d8037021615bc2b484431bca19745d484578f5a113e32887b882a7302c29681f9074a112c22780d50d26319408a8153021615bc2b4851707ee161c2bb864308f9054e29681f9074a112c227842519e604cc3498603020233740d081531685114e3a18b4288a3258c4868d27040e0972227c3a505620adc1118107020a0864605856900f6183c0a181151cc9112e09b813d18ca36c411141f9874a1a4c21280331fca02f400b80d51cba088c6058143069613cc03f81b3121a320c0fc86430e65110e6818d0488832dbc54483dd16d910f6158824d021110de04b810a886b2d741ed8b5882a7054c27f8a0a885b051c0ba4077927e267c03b89a6885318ac3178a60884714c40234421825202fa20fcc27187a0f6c618417d966605f45ad429389da16b430f8de48483239c0d5423986aa0a4a086c10d11f908b61168a71161a08ac583422d847229bc1168a6c8473090411c43f987ea0f6c56343f582d2043c1f283d91581043e1f483e7021d05a60b48c3f07d60f8462043ef97862a646b18bb083032efc54c818116950e6e2868bd687330d044c5437d891612345b2424b86fa1e4c43141d99bd628ca0c3c65d04962ea20a9c4ff02a6259a0bfc1d902fe05ec0c38b4882ff2a4c0bf8a7e86fb218c55b83dd183d02de05b8a4081b72574515854b05822744515895d145e14a406d435b89321d3a19bc9c91c650bbe29782ef1c0d026613780a901320fd42d142d984da040c0808cbb0516073c16c432780e601e4081810113220ffa160c2a11496231c50742a1854204cc19382c1149e283c1c183350ca636dc52484dd0efe371c52342c183be289c349832683bf077c527832705820a840998341072e29643ca8711149231ac1ad8e1909fa0cdc42b8ae9017d0d6e3298a0e83bf0b041508133064e37ac52484dd03bd0b061608a4a86531164679847e85430a845078327118e292c75b869312d6293c1ad82db14910a861508a4b144e0b061ba85450ca205cc1978a0e85430a8405f8a27065225ac1db8a0f13ae0cbc160899b06922e32194c7ed141d0a8617082a1064e289c1948693149e3adc4b58401141d0ca65138a0f14960b54406896b06520c9c70181f2854302fc1d68f8b0e261b347b08a49144e283c1be80bf05aa0cbc1ba857d0e22206c36982a1149625ac1db89d686fb283c5238a27146a0cbc19384f307260dd47af87110e2631ac39b837d149e1f246fa8a4a86fb0c9c296852b10ea13742288a4b0caa150c282435b8a560e0c6ec86290eda016c6358a4b1c023adc4b542d9856a09dc67541c786ea0e544e981c706421b643eb81b4844b011c1f9414187f2050446b8693118a089416c88c10ca605cc2a488ce85b30fe40a088d70d260dd44624225865e23020b9c39708d905060a0867b0d2d05060a080bf0c560d6c452833d025214ac3b988c0828305044688225115e0d6c45283f903e6053c27182d91181050646083f9070614ac0b988d3028231ec312867f0eda31ac6e388ce82830fe411288af02e6234c22c852d181e0e9c2a8814115ce21420b9c35b114a0fe411288af066a0e741c283830a5607cc60780550912016c7c1883302e618941698111060e0d14691435b844a22bc1d3835b18ce02fa1adc225115e230475b88d3063f0e0c295862b00b508961fc831f118a089434988d6863f1fb4460422587f2089446882db11a608dc460422587062a043b68c6b1c0223020c5c0470d2904ee2788041884a074c72881650276062c069822508c200741ff8041036600dc1a78bf71b1e0c5e0fd84c2860b12dc32d851685b30cd4329839d0c52142c6db835b0ec10a8e0b081371c5d09a62ba8f3a843733f418b418582aa055c4ac4127972a) (q (ReplayFast.packedGroup 6 0x824159860708560b9a037c06f1d6e0f04001834b06f20d1c05f83b1063615347d78dfd067501be032814100060c8418d83bf07261a6c0d380bf06e60ebc3888713173231cc36682c11ec20c8c1b8806f1e0a0f02032c31b023602fc16a80650676046c07080be8237011c00183470d3d044e1d6803c80cb000c190831b00ca0fc46a0831b029e056c0e883c081c30894089831a80cb0894001831b076e0f040328347080202fa032c3bf044a0edc1e0854d077a0c6a001c31b00060fc403281411b921e1c38c80e106360efc0d3857d017d038600183f1019e038419d83a9204d038600183f100ca033c0a087f3058a0efa067c31b046e0f02032c123044a011c00183f106360e746e4877f0d9a31e4067833b1c4e360c05f838307460b54393852b1ba6322419183610822019413e83c1037e0b9437840cf8246000c1f8831b019e0e8c6618371074e20741e040cf8636000c1f88dc90efe31e43668123044a0e7413383810a56374c64483610832189416980bf070a0c1c08f8283037d000e001833b019e0efc1db83c10fda0c6a067c00304620cea001c003018239441e080cf06e1000e14b800301c2011c63883c11d6e1a6a070c141058a0efc75b83c118e20a5c0014045867a02fa010c437004201cc1d280e108860112070c073074a0db41b38273076a0ffc23080e0808b13c42a7807900fe0cac0f680d5073621cc25f40218012008427b856f00890086010865d17520bac010c437084a153c022856d020202ac2e38f1d009e005c01040ab86260f4a022c00b0d26180c0d082a0804305c40b683051a850066216813280170e94349838704da360c00580190516094c1248dff039e0aca00cc3a50d260e1c0058c0b1b060d2c0048147016600640108579026609b41b782bb1e22004408b812702fe159c2b588548033360c005834b016604cc05780091816051c1368387084a0e94146825304920acc15885e301b231941b78cf502360062010c133084a17f42ee85df1ab61f0c07e82bb0033076c0bf400b84da0e940058e27003200846b840198016389c1d2826d0532360c1c38009084a006406c889106de0aec02280ab035a045c30f878b02ed02ae6848d911b360a2a022c0d504da15bc2b3856b0216145c05985e308660fda00cc26d04463ce40848f970ade06b2005c3a504da0a646c1869306a63bcc1358661016620946ba8ec880130e94004826d1b060064279856f00160d4c779826b18ca0f0a005c01909da159c2b784f3001600246c1826d070e14b41d28c0b1c7210f409380d502ba0dbc6ff8f730a2e092c1278c74803300246c1826d070e14b434984250032153c22c8e0708fe11f417f86b70c961f6c411875f069633ca00cc52d001600241368387074a1a4c2128019008a05c40558c0b00c20dbc7b9812703ba32dc23e41279b0609b41c385971b66203a055c045001600246c1826d074a0d4c2ec8ef30cc2164417a81dc808b002c0048387074a1a4c66085d9008a111416c81dc808b002c1d280091982176471380ad0b2e008603c80fd0311002e1d2800904da002c6608693070e389c21d84f30a9e381c3ed87328017002c04b8cdc80330574022400b884a0062004c4250016337405580090033063c5038e8312c900260058cdd024e1d1c1d2800906ce0ed405e81271042159c0058cdd084a02ac0b8865d0d260064083802d0f660ad4486841f0042302c22581391685008632e841f1b4a19445b388188033208415580fd054e03040318cdd0cba0c84139827506da10942e5801918ca01ec1a9863703fa008200cc4c719ba05c432e852d0eae11746fc8517023e0fdc20f8019089617a40ca820f0d860eec6398c6b038a0d62093c00b084a02ac66e840702e2063c32e8ba9027203ca087cbb917620f7454c40f394fe2d1c1ee8b44817b02ac0058cdd074a00241b383b504ea1a4c21280bd02120a9c1558407021e02b407985d8821f05c40c781810e8629fc59f8b4707922d12079ccdd080e02b412a87bd031e110432e8ba909d60c9422740bd80160e6c2968cdd084a02ac1d2800906ce0ed4139829701da0eb405e8227049a09642038baf02e219740c78ba90e862cfc5a285b300960b4205ecbc702e20d4c181875718ca007402280510bb22ebc0c78b6712723a0c4c640ab801633741d2800906ce0ed4139836d0d26109471384f31c5a0e6c055807301c102ae0ff8109054e101c2ec80ab015b05a41fa810f07f22afa055c65d17522d9c40c898313321fd449c400b801209cc13a852d084a11142b7856907ee145c22e845900160ffc0558285027a06b2055c0bd01e5002e29680090ad209d4139844507ee145c22c84070cba0e9434986030ade0d9c1da8425026605c400585d906a63b545d4846502061eb45cf8bb30f71002e29680090ad209d4139844507ee145c22c842502e204cc203865d08ba1a4c301856f1816018400e807b175205fc6d0803308ad002629683a50d2610940058009088a15bc2b480ab026602b4605812702fe0404158824d0305049e296817118f60ca435b80b18c961d7a056c13303da05fc0b88f3901b20ca2055c5690ade10941d28e27015607b40d681b51e720ecc06c836f0886045c149817681570d2c5c54009801614b400484f30ed100260558cdd001614b41d28693084a05c405680170012) (ReplayFast.packedGroup 6 0x11c66e865f1ac604cc0318423071e34fc1cd847f0d0a047c0b7828d019209b45d986110f4a2e92068c00d0846011c3e684f300fe01e403985110176079c23f86390d0a081409b88b2819b011c66e800d08460e3c09982c10d26034434480d3003e1d1c06b848508ba03340238423071e1a24349800d01b21b440268031047103661448591061201d41aa404d820e1b4402640d7808e159c239847917b21c8c04a810681a7108c023800d02660b0434980d1073611f2068c04719ba14a403184230c4a18f405f8421008a0dec0688d3f1fd61b3c36386ff031a0bb40e7835d0d05034623d801f0e8e04a2066c4210251032616080bf008a14a46468fea8077074427186bc801b0034211809f0d4239fc006802b8f96007a006c1090376011c21180ed071e09e406882970016035406c80c901a6003449d801d01ae38cc085865d003e2a540ae816d0d4217442ec85a70b0215fc2de8227019a191c1fb803d0d12060428b85eb0512046401d82cd0dee1bd437286130056084c5ea40d7801a0344023800b01f606ec06b835111fe06ac0b884af02ee007a06bc0d101b2035400e80d301920e3c13681bb084621ac43c82af01ae222c27b40d781a2032406a826d01f606ec023838f0aee15fc2fa891d051a179c0ff81f502e2174c0e2400d81a6032406880d901aa09b407d81bb008e108c1c780d7028e06f443c801d001a3f5428b83f70bbe24740ff828c81af034c06480d101b203540dd8047084638cc09a810b152a02bc0b6830f0d421f742e840d38ace011a064c0d101b2035402381bb084613b4203816d0d4217442bf83f70ace108c2388479034e0322068c1bb008e108c08b84f309da2a540b686a10ba215fc06880550416154406981cd02160fdc64d859081a3108c0b686a1008e045c2e8857f0376035c068855101a6075408583f706d2164423c8df881a3007c279813309da034206bc047022e007c0dd84f3026613b406b80d18c22043c07980d102aa1e9208bc1bb008e108c1c78117011604c410782191d2603ac02c812f0d1217d42b383f70216145c1438fa30c42118c7198133028a05ec00f412f8846045c10c80eb00b205b43508e891d2606ec0fe816d003e176439a812f029204cc0bdcdb501e606140bd8a90843302a4085420f822e011c34983aa840304ac0e841fd9caa1742098c017002203aa08bc1bb008e108c1c786930aa2034c06b810b0b2207f408b8369039a080434485f505122f644458115061606ac1a8803d02ba02fc0988a2c835706ac09988ff0cb10806211838f0d0a0a342d281ff0a2e348408a864703ea0bf40d5813302fa19620ffc51507ee04741808d94822f011c7d181170fa907f61b588b5193507e6349804683bf02bc0ef41ed83ee077e3b5808a83b7005c5ec409f813e007a0e8ca2d18de29720e7c95d02aa28ba0e5c34307310716257816c836f05c403041a788ba12120aec01f02ba1d046da418f884614c407041118a2a11845e5801c813300c40298daf0e8e358c2a7818f02220e2c0fa8085010e041c7038ce7003a0c9c3f480990a2a0a443f786850149063e2b784f10f8d04461e985750062081412985810e8e014c6b18daf031e04442ba85810c9202920c7c52d08b2208c322847e82230e3c0188205031e1a143238291104608bc08887e8831f094c0524189878e007a0c2ca8f07ba2e6a0c1c65111a506066128ab907ba30ba0bec17d06860cfc199890a82fb0e64472417798062abc1ee8c0080db01b400f40ad815a007a0b6c24b003d05a60ee801e82bf127c281849c81d3025442e40b789d6007a02dc39d02d9007e00f8a2500061a4c074800300b602dc66e8a451bd628f2074c003012e38da02dc91f00b6028e349800280b729140b48eb71482281c1c1852b000615440f9814f073a3d9c02d80e9136627bc1a383850c4a07cc0af83a71f1a303c2a88eb711023bbc2ec87fd10fe028c04a836f0ad613cc12340e989221e7c51a8a3d01d21f320b4ca45140e02dc34a89651c020b6c3bf8e351479007e00f8169148905ce1a68a8c82d3281c2958377072e000c19783bd0f52215c7dd8f430a8a189408f884118f628da00fc37502d2007c0b983971196077c5cc832f140d007e1cb800302ee28e40be8a3d1706007c48f417d8e5227bc19c8f43140d05de65c817382e605a60b4896482e702dc51c8a0702e6247c19683751e8505ce00183ad027505b619a86530a16388c3b184fd08dd05a63f68a0682bb29d459983e91669056e683800f002209ea0a9c17f026504e60c1813282532ccc59a83db1661049e2a28651068205ca00fc551003e02da08dc39b000503ee212800281c3069c0a040cf870e1d9a037cf6110ce03ea032c429017d007e27888468007000c18d83b9003e3a0c1e0401f8636019400183b906e2007c19d887d0efe1b3437e84190c2e0e8c312806500060ee43d085e507e614a4037401f80ca000c1dc831b0f4e0fc41b88549073a1a741bd8129003e0504067864d0d1a1dfc36686fd0f421f440db861707e60b0405086250712100c41c40cf91720c6a037ccaf0581019605f81a703160502001c0650282000c0d380be80071a7418d806f07e2019432a837b05aa0504001832106960ec41bc839d0a8a37246a080cf1f5e1c343c08783029e16e419d82650e0e1abc060831906e2)))) (q (q (ReplayFast.packedGroup 6 0x11e2ec804702b62e82023c5d9008e06a43a38176808f06a40ce800302ea058c2ec854f02ee014c7478daf1aee33ec1e98e430aea3cc4023807902ba0404193820d100e40c4101817e81572d9c4bd4047835217640bb8cfb00a635dc0e08cab17c62bdc055804682ef05dc5d04181973e03745ce4047900e2d9c02388b082ff2d9c3d6897a82f704a40c48bac82ef2e7c08b8b9a82eb14344e48daf0ddd05c63a38bac82df3094617810f187101a63a3806882c7153c1cd87bf01b1057600181a900e60674703851101ae1a947e2834e82b702ec49f4019932a00640a04155834606a40ce800302a615440ea83a90cea1d3a0a9c55103aa0da43a78079020212641cd811c82931d9441a406b9b5e1fba00fc06b003d051e21f801e828b10e400f41438862007a09cc4df003d04c61f3801e825f135400f412989a6007a090c3e3003d04661f0801e822f0f7c00f411587ba007a088c3db003d043e1ec801e81ff0fac00f40f787d2007a06ec3e5003d02ee2e7801e815f13bc05d4069815e01a206dc32f1e850366278833681af111417740d3837a038a065c0fd066103260c78fda818f1d1c7f9809e8187138400f40bb88b21d7c0b140af86fa2d8424a8c508153048438e409184da0e1c1d2836e80d32d7c621848f188d011e02380c7126d011e06180c512fd0116034801e804f102c686401985960b0c4e8400d871e011c211800d088a011400c81030202009c3a3805307a6153c2bf888b0192026414780f705161a1413782210fd201841ff84b5005e03741ab8138804f011c006856f004d018603d80750039009e023800d088a009c09980418e2e007a013c047001a0064211843b0a9e0e3c2228101020601fc03c80730bb2044411084bf0522067439f40198032009c06c80cb19f63fcc11a81868073319415a4019808e00342b780470a9e009c006844508460e3c00c84590176088408b863d00722ddc3428f348073007c25e8ccd03b900662118047001a11142a7801f0032005c008888b1e6215dc2bf87df0ba2077200cc0470a9e108c0138045071e006402081b5036600e4030887312462b9c0824019804e011c0068445071e04cc00c8175028a02bc01b82290d0a287201cc047071e009c022801f008206d40d98061096a052c49181dd10b21762013c045008e003400f844508460e3c01c86890bea17e42b4856f009a145c013803d0122117c42980a90082034c0d684b502ce07742c885d9020a09540f683ca81a7007c030814b06920bec2ec81dd079a034a054c56f088a00f40488569003e04cc06d8145015202bc030828b06d6035c0ea40db803e035c0bf40919f8e04a201ec115023203ca013c047001a0e3c21180390ad21a2422285f5009a145c2b780450e66117422d88530122120c01380a9051603fc2c8803d01f60d5418981b681530bec6d0403d803e02bc0a182f1007a01243e5403d86b60eaa013c0a9027e00f409e81990c660d6c013409188460e3c01c8689008e0034399826d01220af4058c56f005500e6023800d0ad200e2030c03703be0c72013c027080e036a013c199003e07742ec8061004d02a600f800f0152341c1458d9303b900e634280390846032408b810f008e0034222838f0442007c15c8291051a095405480af03ba02c41e7857f1b5502c6058857f079a222c00e40b18162341208bc047001a1114211838f0bf2169414685690441043e023800d088a032408b854f0252395417f810f005504a600f85d1079e077208bc423008e003422280390442145c023800d088a0e3c3428291051a02a417e8d9507ed00e601c80d9819200aa01cc039001a011c30e80c9008a111467d81170c8e03641a7411788b211d4087c04901e706b40a940d988461a844f24039801a011c211838f0d0a187428880c9003e111431e82f305fe0bf431d828d051e0dac137827101fe224c6a480d90bb207740ad83cd111600e206cc349026605fc0b880d7896a1f2a068c611011a17ac62940c9808e15bc006404d8e460fdc04a8104808b011c04b800c80772ebc00f400d808e00340dd80c9007601340fc80450582108c1c784f70a9e1a140d080d100ea164444582711d363652068c133039603361aa8b8c809b011c006807f0bb2007c21180d0807700340dd80c9008e018c2118d3f0ae2153c349804d0076035a022c0c90376011c00684230d2601142b8854f01b2033409981d1040220ba066c07f003e1d1c2ec80cc81b3011c21180450ae2153c69f80c9001a06ec3498063009b05bc02680d7826601fc00f87470bb22eba026c1d109c62d2441581ce808b108c1c78689019206ec00680470ace011401781a5028a3f540ed4045808a011c1c784230ace032400681bb0d1217d4349801f009a03467198747019b1974175841e809b033409984f71116034406c804d00623f2477440d1839610841ab8b2a819b007c03d807500fe04cc27b888b0b22007408386d1012a10842538128808b108c1c786890bf206ec00680ed04f2358c41085d91a4e089c03f821704a2011409940c9837600340238423071e034406680c90d121ec406b85d9102a069c03d807501a716441e540c9801a06ec06880cd1ac6108c350813301da09e431e80c908f620842ec85d1044e09442db8045884201145948b2f202a2cb2064c1bb01a20334006863d0b16) (q (ReplayFast.packedGroup 6 0x10542cf85751ffe03bc3458b6b17360a0408a89b7151e10740658af681df166c5d140e3888a0fea070c0690ade05da06fcb9d151e03dc5d040db94f6044453b40bd969e2a1c1158b54816b02d4617401b945e25745158a0113a2006c05f40b5984a045455c40ad9402023451682d7145d0276308808d14560624624406b8ada06045d04069973a2e840888b9a802b2aa400a4057831204bc0af4055825e01140c9403589c6016a004c915124e002401a891a8013000c02a856f00ae0024471405780ae24bc0018651175207cc1eb80550ade249c2df818902b22ec40a0860d01f623f202ac057125e000c349893500d20154496406980060e0c665849b00d6238a02ac057125e000c493805511c6303c54a817a80ab000c349893500ae24bc0e08f27021a01547b480bc8013249c02b892f000613dc3288ba91e4612b447e81590012050202bc00300ae238c0f989150ca62ea40fd84b107ae05da02bc0030d2624d41c182db125a2a04409876c80ab238c18a8140805b167c5724019805a0d5402a8057005a006409980451519006602b8055005a03b400c806901c205ca00cc05700aa00b41aa8019171e03e45464019805a0d5402b8055029a037c0568565005a0d542ec80190a5e015c02a80b5081602741d481d70b090276076809d15ea359c0b140ad805a0d542ec80190a5e015c02a814d081605dc5c984b3080d015e016817c80ab03b40168088806b0dd406d402d806a05d4011802d00aa037c0ba819f0baa16ec0928a8f01ea04645754055824a015455b80f515dd015607f8a8e806b004c01180ed1956027457b402d802603b401a87e701da00d400980e3005900fe2ec8176805b00d400980ed005a34e402c803f0d62058a01fc023002602b4207842f006a03b46a781751a72004402c80e704da015402b80c10136111c4128b0306d200fc0778caf1f22365c381824081df05fc42084c30c9a26544d380ef127d00fe165801f007e25720bfc993046e24fa056c035002603b40ba802d1a7201642ec80ac805b00b434c4035804605d4009803501da00b4042805300a2006404e82b50d622c445878117162500d601a80230026027604e8a2b018a257204ec2cb133a031449f403582ea29ac58880ff0bb22c4a011c03502ea008c1a5809d019e2ea204ec1fb0cba21dc6bd81768047000c349817500462ea432e81e90c3635342968459027e11fa011c003006a008c0ba80ed0c9a0bac04e834b10ee153c349818f1f7a3bec2d2864108be341425e409d8d2621dc0f58d0b0b5900d6011800302ea02745d48693006a05fc0488f49019d05fe0018693002603b41a380470c0a01940bf403580460614001852d070e02740ba80ed0876153c411845902c2061c1da836b0a2e02bc01a41878006027421d8459104614b40ba819908fd0276011800302ea03b40c281e90bae1a4c04e8cdf030e0ec42ed4187830a0e1c00980ed18ce0ed4032804702ff039c446409d8cba116466e852d0d26153c28b809d06d20dac1d882a3006a009c20481b0806b0e1c6b58bd1051a024c6788034813b197434981e918ce35343994023804605d404e85db019e03a60fd8ba8819f32d45cb866d178102760018023074a1a4c63381750d6e192c65b809197522e4c336866b1775008e00183a50d26319c14b81750696011c0bf838704da033c21d854f163e03a43028091035a20f42c1809d00462c9a048c38704da0e9458f81990982389404840e982fe0e1c1368003074a319c21d8b1f02ea1d6c0c380e882ff000c1d2869318ce03b40c5817f031a1adc325843b031f153c66e80af0891063663d843a82ff062c1a5804700060e943498c670c0a05fc0ba801301da2a6c44680f51e1234e4570418b8696011c00183a50d26319c076818701d2181454d888d01ea3dc457040e983320d2c0238003074a1a4c6338175026e04f421d854f104607a46a680e91119061e00183a50c4a05fc399843a82ff000c3498c6700c905d600184f10875056e049815a82c7058c5474159828a06245d540e58692011a009c00302fe03b400982f70032039421d4125952603d456e40e58aa213c472781651ca219d47cd836306d603941a480e9029606b426b8d3281d314b422c8de501d2145a072ce4f06d639440b284f10aa23ec440181b3003a039404a8c9f02ea0204187401981da257c00c4013800605fc75b8d250d2607cc420814f0026056415f86ad024a26fa0acc0bf02b227320c2c18513520b1c4c04185857e0b0c4be4013800607cc0a786931d6e21041d38d2502fe22041c383b50642004c05f89e3063e2732009c2c3017e004c4c9417f875208fa06fc0df05960b1c4d840df81be26520b1cba102422e6a0aeca2d0596267a0adc40b07ed03960478d3903ae03920aac54f1a19054e03f85d88293062c22640778e8e2a54084406b829e07ca034c01f008a0e7a023c19d0006011c349834703e602fc034893f132610044d34069835206740018047068e01a403b854f00d6011c0d4819d00060d1c0348077090e1a4c2ec839b08b2025c302806517c6052203bc0bf0d26153c2ec81f31bca130c30280650c9a01dc05d8bc480d306a400180470cba06740f980690176054c4d140698bb206740d48069107d054e094815b017607944c94047800606740d481a3008e1d3c0a981550d31) (ReplayFast.packedGroup 6 0x312a02fc05b0131013e09d80ad172100960a380c6803b007409d80f5004a050a023cc07078a017a00ec13b01ea009403888210f7600740fd80370132176402781610a1a046c2db807d089221cc5d48047011e1a5c34280ce80e303d400083c502ed011e45182b505ed00be09d8873096e00e2000c001005e36bc07a804707a6024433480e51ca9011e07a813b08b206040cb885a805f0204000c02f04b2000407a85d103f616ec6138c010cda3072017c02f01ea013c029831702ed00be07a804700e200bc0d78b9b0976358c048408181ea05da038c13b01ea0094042406b814226c202fcc05022e300201ec145028100e601f8cb2806f04ec04c81fb109500ce22c8180804330bc61d80dd1871007604c81fb12a1006e0a4807f007e14840a3801b01ea027c0d1819701b201c407a85da8037052401f807f0a42008407a81470036007403880908043006c00e80f5035e052401f807f0a4200840a981870ce605ba010c4bb014900760a480f5008e0964035401b81ea052401f807f0a42027a008c0f502ce3e5c040400f81ea04ec012809f01ea063409d80251a0a15fc0078165096a006c008810502b6000a008c0111d25006e10680d50fbe000a007c01d031a001403980810366006c68285c5001e00cc18e834f02ae0084045401d82ce02047cb801b80e6001404081b3003604fc04b834e803701cc04f400580360014040401b80e6027c039818d104e01741a48cfb1a0a012412f85750276058425a801b040e001c3ef806b0a2d006e0fb8591003a0414008c095000500160c6807303660d241a580050b0215d42e085c50b92097c01b8207001a190c007813702b205fc01c81130035003e096814b027600f42604005831a341403981b3069206340078011000a046402f825f079e052c09d80ad08b208cc0ac8d57001a02d20c6c07302d1054e6028c03021e300203cc079173d01ce0a9802500e604ec68381768317016c3454187985230740888c32805308ec1218bde800700a400140b18162000a071c0e300050386070800280d701ac0014185a00e000a0c0c75b000505560aa80028017002c00140218042000a06cc0d9000505fe1ad800281af035c001417385b6000a0b5c5ad0005057e424800282b31ccc001415783e6000a0a6cc0f000505267198002828f3374001413b8a9e000a068c5670005030e2768002817313cc00140ad8a5a000a055c4450005029e2b88002813b15ac001408d8ad2000a03fc531000500fe2978002804b009403f803e80f32e740878b9a804b358c0018e0700f201fc039802500d615c2012c0030fa6040c6bc8cfb07a6083402d8025100e1eb414780aa810306bc0d6807f008d016e818800d04ed01362ef804c80af000c07d89d10aa2016c2968057010202e42768459001228045198245095202dc19a861106a22fa202bc05b145e04a4046800901f6015c500408d800603ec279865d01a1016e001805b001228040e980fb011a28bc68386570cba0272046c00300b604ec004405b800602b45178a011456152407d808d02f228b44e883a10186016c519800d13620dfc1338653066a149409586910efe1e043c186cd06c21b1c37981bf0136029c16084450216041c03180c1054a0642056c0fb091202b202bc65702ae28ac046826300ad016e00480b9145a030c500812b0c52016a05cc00301f627441d0867b0aa214b466e84ed08b210bc2228029145602341608d6b07da0e0c23580b9018205ac4d8414380460502097c5c10247341408cc05303c503e62dd868a80b3016466a40138026050207ac4f1000503c6682810501df1a5c0068fe48193030404d8a688163013c05840b58b4a3532058c52d01061fec2768b908133176400085d0804b0f4c2ba810301323692009c1470581000601280010b3e166c2ce80b116de004c1288cfb016a300c17180bf01923f5c634869680270004058859b185a167c00080b116de00942ce85750b26096c1e980f101da24340778297053e039c009868681df089c14080ef0dc6184c07a8bf081e3089c2c9859d00020094058859f16de0a0407786e70df224345bf82ce81df07bc8088c02816303bc0a080b1012f07e404b8694816302c403f8123088a04cc05b87aa8163000c0788cfb016103c6012857504c1023e04a808f082d03be01280ed089a16742b780cf03d22ea2012c0251b1e03bc07880ef004a093c2cf859b0aee2e8c5b58b7d05023a0469b8ba481df0964547402582320964558859b0b3e03bc07c8c21044e2f7401281f10dc6184c3cd87211845046607780030ade096408c859d157207a455a86651575046608c80ef021b1eac00140f9849e2fbc12c8aa5023201545f9404b80960ab207acda3183503be0008b9c80ab15bc0a4402d81921a5a000c0ef00020964065400181de000412880ca8003015416081470b3e166c07781430002067c2cf859b01ea0ff40168281136d03d65f08af104fe26da000cba316fa050412d80fd044e2e6c5b58af70b6a0a6c3768001102d03be2ba80550582051c0a0842f0d15032e5478115173501560658141028a166c2cf8ba300aa26dc1408b6a80ab032c0a0859b085e000c0a2841501362bcc2cf859d195e296c1c18e971d0a1b5436287791502329c52880bf0e663e6409f8469108200241908a1302ae0152065c59b085e))) (q (ReplayFast.packedGroup 6 0xc00280210d1615fc03b83d1013a01a400b888b005a003434b80b302ae002c071402d800a00cc001802100ee1a2c00b85750946001c03a8cfb07a2342c03d802d04ba081c43c811d06022e340198021000a0f545d48667174d00b60028033013a000c010807700d21a2c2bf888b000e01d403d84a30a2e0c8401c834501160f4400b8879023a1fe408f802d081a018c2638009007603ec4d6805706ea1b2201dc003002e0fec0458009000a00cc0108cfb07aa018c2638ba9032a1b0c6398c6b0f222c6201cc0050006008403b868b0186022c72a8351014601945d340218072008404c85bd0e4207ec0038227000603b40858b7d1752208412b8b8d0622010c10a8b6b15ae2e9413f803a8087008401c8003021620845c6800704ae018c0fd8ba9013216f45be87210b9a089c0768b6d07de2b6413f821100770a74375403980420264003800300be022c2de8b7d01fa2bdc0218721100e20842d38009044e03b45c6834105a100960498106800f1764002806d013a000c028805b004a01a404580e10076014c251803901fa0214682851719f6001c2ba857f0fbe2d9c20a85e900fa028c038806e80fb022c0be80cc80e3028c0ab80d30bfd01b600180de80d30344002403180460022014ce6f072a070a000cd8d00520024018800100da02ec05b8ac6800300c40008d8d00aa05b2018c2270bb200a41138031000201a2023c38306ea28ca018c003011100a60008029011605d411385d902d200c4048808d06bd00a611385d9000201c404881750052011a038c17502d101662108008800333ec02682270002160c01cc05300620212000c04d012e0004113817519f60d5435c4001809a01c404b84a307a212b4113802502ea04ec67d81570002000c35c83b10766028c345803b00120f347de803900da03ac221836d06a60c2c25c807d043e2aac3318a9e8003025c1e88157009a01c40ba8cfb078a00fc1138001094e01641168aab0106072405d808681070e940414097809a01c41e28227000a000402e408399f60c4c15a82b1121a1dd2000c00101110176026805c80e333ec1138747052a012402d80711081016e0ba805a80e301c454e8083091e03fc55d408780da2a7a042c08701160212048c19d00fd02360cb807e80df02fc4d3806f133d022e0ba80048067000c02f402f806604f409d802e81072a7405e848f159a2ffc1158be680ff01fc1e280010e8d01fe070801d108205d40fd80a880bf017c02680de8047008c21d403381ea00ca011c0f5004600140a0402f805e02ba027c003089100de061804e8023116401b801080f313f43d14073803e02ec5634071953a2a0c07f80bc80bf032c5ce401181860172007c011001e2ce408a8b3a80b7009427b400f8022003c07b8b3680a30f440344025804a02e4061805100b62ea40c18045003e1944475405b8172009404480c305f212b40b14051817200940448a8e804b000c0618077004900ee0018109020e014c7484025800617640344021800601a2009c60500ca29f2008c0db14f1003e090811114f1001600980050006009404f40058006027c0028b1101fa035c008805e800b016c001803b00a201dc00282090182000c02d803b0b820ad414d800f028e01fc7de802113b618a44f140518006016c02883d30075017e2c482c080b7026402f805b000a082406085bb0b6e0ad4585841b13b1017e001805b18510146060805080b703040018109004b01cc02f40058182000c002802500b601c406e810f17ea358c5f7407180062fc202dcbf102622a92012c00300a2009467d803a804b01cc0018759004901460018108800b001467d8bf2800b000c01d800517e5009602886a28027000c07c8078801f000c053813b00ed00162de80988007015400180050e4205da002c003002604ba001c003001e0154002400f8026048a001c055000633ec002c02502ed000e0128003000a0024007810100e1003e012805c800b01cc02e40038156009402d8073000a000c2c18980800702ac2bf801300e60414480818d057a0f34007813b01aa04d407984b50005016e012805b0202017202dc05f0156016c012801301da2c446198c3517e630dc57682832041017e05b8008804b02ac04c805b0b7a025c0098025020201540398009056a2054410805f00e302dc585405f851e27444d4834102a101765478ba101fe2e7a026c5bb0131004e0098103004b02642dd80550055004e08180828023004c02f8025002201540344025802201540c580138022004c02a8b9c8023009405182770132017400883d3013d0046224805d004a028c13b80990c061a2c1e9804d0021017601280a304ee026401d8097004a028c13b809901210096012809900ba16ec03c4025804a1314050808d0116004c052809f00a636bc03840a581161122012c0a10116112401240a181160246224803a811b022c224803b0036031a045c05b00be022c1e980e08117017c02d8169061a03c2040c055010219440948c5081030204547405d80be1122023c047180101361868cfb109e0412008c055011a176404580910892016c0c6804d1a0a0f3c001805d0232116400881b3068e03ba048c133011f02dc086408b8bb20154224805b07a605da041ca8f1742020607f810c80fb08f45558aa280e30224041802100fa04cc05b8c4d0cc6) (q (ReplayFast.packedGroup 5 0x1b1c00ac76f001702dc0054011802a0dd40bc80170186004200bc127108100560bc80b7008a008c00a8a2b00aa21040c4803d002e1d1c5d54017807a0114548401582f202dc02280231082011405b8a2b031205c44208a2b03122afc14a8ac8800b00540028017007a02dc0228028802f00540bc80050096070401e80b700de00ca00ac005002e019c6398711072a0dd40318031058200ec2cc8adf017e00541c6801b0bf627347618018803700140338c730e220dd42cc8051135d005600b80050096152c00a8321001205d4010801b108201240bd401b800a012c2a58015064200840a7806718e61c441ba859902ea0074511852b038d005e0048031002e210411b8a00802f001401e81750096152c500805b0dba1abc00d804f007e005c5168459005e06141e2842707da010a00bc0050036013c00e8a0100b61b64366803d02ea012c0e08139106e015c05f89b1003e328400b8032803f26542ec807280370014500805b0db21b3401e81750096070400d8147145a007409c883700ae2b0c58b80bf1362007c00b838b1d862652019cafb00aa2be2014ca9100aa2a4a011c0ad018601a4549400b808a0652002c005001604cc7418a128017002c1ca80050046017c1978a1280471fb4504400b804628aa002c037000a002c42080c3004e28ac1ca8b8314a1009e0ba8008801700140ba803714560dd40f08eed1221001601b800514560e5400580e1108200fc01c82950e8e0202005ca2b001629445c18009003a00aa005c03f0072009c0aa8409033600ac0468010800b00dc0e085d90e4207ec0268099175216f400280b7025204e4336884102d6130c5148925029e059c0198375001601dc01440059752089c01b8bbf175a2e0403c862d0ca2001203cc2270ca200ec00240378146008c0048a5b1c7a37ac420817314a10036436800c8007000c01b406b80d6003201ec003007901ce039800c80ef03240064025800600940584075824a0032038c15d0019006600c800c804f0094013401f803e0032022c045001901be001882c80db000c1c84069800600945c840679e0a0032032c0030f1d018e786800c80c3019c006405f9732003202ecadb0019016e79b800c80af3aac006405380060222028c2c90019012e062800c8087009428b403b858a003201cc025014d00ae02e802a8023000c0084033800600747a5402d93da32947f187130c4a17a404d86cd08aa3b5a008c037002100860ba8020804b04ec21d402180fe06ca00bc00301cd00360018140801701e4154400780ca2c9a002c4ab0095000e0198005013a001c0108069000601dc25185170016018404a80248017) (ReplayFast.packedGroup 4 0x600ac0008009003a10ea001c02700030004002814d00062a54070800305d603a2001c045000200140ab80a30082001c00180c3095e002c0098055001a003a005c421001600360008005074e31a42ec400b800200140ab8041095e000c0b140058006023c02280051521001e02280b7000e000c0028028800f000400380b70006057c03a40078002057c001805500b90016002803d12dd000e0bc80070016000c5ba800508a1002e00080a3000a001c4b88005000e37ac4bc40078002028c0ab800b05c201940038179000200940ab40078c0a1084003400b801600041d38c69017d002e0bc805280030044000800d001601b436b86d50ef23a6402889be801b000400881d91459002e00681790682005402c800a802b00340008011002a01c436b84e302561b5403087791d32269a00ac34100020044174804714c214ac50b8393005a3d7a006c001008e004436286c70d9a1c542028a59145900060088017000228b409580150d8a1b3400682c1195e189401a8a00802b00040088a2d02560052000c00102f201641a08a590e2a1b1c0054001802e00441748341071e29641cb871100be31ac1608caf0bf618d4000899f03ea3ae44ed887d14a1005e008801705d201b200bc011145a01ac09581b90d9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22674 : (runProg 6 (evenMask 217) (s22674,get4 s22674 0) p22674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h34 h56 h60 h63 h64 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6309 u16 16) u34 34) u80 80) u98 98)
  have u77 := (R (R (R (R Z6310 u16 16) u34 34) u80 80) u98 98)
  have u125 := (R (R (R (R Z6312 u16 16) u34 34) u80 80) u98 98)
  have u24 := (R (R (R (R (R Z7424 u16 16) u34 34) u80 80) u88 88) u98 98)
  have u128 := (R (R (R (R (R Z7452 u16 16) u34 34) u64 64) u80 80) u98 98)
  have good : Claims4 f s22674 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4314,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,(R (R (R Z5659 u56 56) u91 91) u120 120),Z931,Z931⟩,⟨(R Z1946 u34 34),(R (R Z7688 u34 34) u98 98),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R Z2783 u120 120)⟩,⟨⟨Z188,(R (R (R Z4636 u56 56) u103 103) u120 120),Z188,Z188⟩,⟨(R u24 Z1108 24),Z6766,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2185,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z386,Z4980,Z386,Z386⟩,⟨Z1353,(R (R Z7079 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2299 45),Z3570⟩,⟨⟨Z574,(R (R Z5336 u56 56) u120 120),Z574,Z574⟩,⟨(R u29 Z1509 29),(R (R Z7416 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2512 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4406 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R Z5700 u91 91),Z985,Z985⟩,⟨Z1993,(R (R Z7736 u34 34) u98 98),Z1993,Z1993⟩,(R u113 Z2939 113)⟩,⟨⟨(R u14 Z261 14),(R Z4743 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1161,Z6803,Z1161,Z1161⟩,Z2215,Z3317⟩,⟨⟨(R u14 Z460 14),(R (R Z5025 u56 56) u120 120),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1413,(R (R (R (R Z7192 u16 16) u34 34) u80 80) u98 98),Z1413,Z1413⟩,(R u45 Z2334 45),Z3651⟩,⟨⟨Z601,Z5401,Z601,Z601⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R (R Z7447 u16 16) u34 34) u80 80) u98 98),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2553 113),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4494 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1005,(R (R (R Z5775 u56 56) u100 100) u120 120),Z1005,Z1005⟩,⟨Z2045,Z7770,Z2045,Z2045⟩,(R Z2993 u124 124)⟩,⟨⟨Z300,(R (R (R Z4845 u56 56) u91 91) u120 120),Z300,Z300⟩,⟨(R u24 Z1206 24),Z6850,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2238,Z3427⟩,⟨⟨Z505,(R (R Z5218 u56 56) u120 120),Z505,Z505⟩,⟨(R u60 Z1432 60),(R (R Z7296 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2386 45),Z3735⟩,⟨⟨Z724,Z5516,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7471 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113),Z4099⟩⟩,⟨⟨⟨Z139,(R Z4567 u100 100),Z139,Z139⟩,⟨(R Z1040 u88 88),(R (R Z5848 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2122 109),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨Z347,Z4931,Z347,Z347⟩,⟨Z1307,(R (R Z6943 u16 16) u80 80),Z1307,Z1307⟩,Z2257,Z3467⟩,⟨⟨Z542,(R Z5270 u100 100),Z542,Z542⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7377,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R (R Z2460 u16 16) u64 64),Z3858⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5577 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,(R (R Z7526 u34 34) u98 98),Z1827,Z1827⟩,(R u113 Z2714 113),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4332 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5672 u91 91) u103 103),Z936,Z936⟩,⟨Z1953,(R (R Z7693 u34 34) u98 98),Z1953,Z1953⟩,(R u63 Z2801 63)⟩,⟨⟨(R Z192 u100 100),(R (R Z4693 u56 56) u120 120),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1140,(R (R Z6779 u16 16) u80 80),Z1140,Z1140⟩,Z2189,(R Z3209 u125 125)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4987 u56 56) u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1357,Z7099,Z1357,Z1357⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3589⟩,⟨⟨Z581,Z5350,Z581,Z581⟩,⟨(R u93 Z1530 93),(R (R Z7420 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2516 113),(R Z3934 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4432 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z990 24),(R Z5725 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2001,(R (R Z7741 u34 34) u98 98),Z2001,Z2001⟩,(R u60 Z2958 60)⟩,⟨⟨Z276,Z4768,Z276,Z276⟩,⟨Z1187,Z6811,Z1187,Z1187⟩,Z2221,Z3327⟩,⟨⟨(R u14 Z471 14),(R Z5034 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1417 60),Z7216,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 (R u14 Z2338 14) 45),Z3684⟩,⟨⟨Z611,(R (R Z5427 u56 56) u120 120),Z611,Z611⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7451 u16 16) u34 34) u80 80) u98 98),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2578 49),Z4058⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4500 u56 56) u91 91) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1017,(R (R Z5798 u56 56) u120 120),Z1017,Z1017⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z7792,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z2997⟩,⟨⟨Z315,(R Z4861 u100 100),Z315,Z315⟩,⟨(R u24 Z1215 24),Z6867,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u60 Z2245 60),Z3437⟩,⟨⟨Z509,Z5230,Z509,Z509⟩,⟨Z1453,(R (R Z7300 u16 16) u80 80),Z1453,Z1453⟩,(R u63 (R u45 Z2396 45) 63),Z3758⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5526 u91 91),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1788,(R (R Z7484 u16 16) u80 80),Z1788,Z1788⟩,(R u113 Z2617 113),Z4114⟩⟩,⟨⟨⟨Z159,(R (R (R Z4575 u56 56) u100 100) u120 120),Z159,Z159⟩,⟨(R u29 Z1050 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2152,(R u60 Z3060 60)⟩,⟨⟨(R Z351 u103 103),Z4945,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1328,Z6987,Z1328,Z1328⟩,(R u60 Z2261 60),Z3495⟩,⟨⟨Z551,Z5280,Z551,Z551⟩,⟨(R u93 Z1489 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u128 Z2469 128),Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5594 u56 56) u91 91) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z7581,Z1837,Z1837⟩,Z2734,(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4356 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5678 u91 91),Z958,Z958⟩,⟨(R Z1971 u98 98),Z7716,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z4715 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),(R (R Z6785 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2204,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z4994 u91 91) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z7130 u34 34) u98 98),Z1369,Z1369⟩,(R u109 Z2318 109),Z3614⟩,⟨⟨Z589,(R Z5357 u91 91),Z589,Z589⟩,⟨Z1553,(R (R Z7437 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2521 113),Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4453 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z995 24),(R (R Z5743 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2031,(R (R Z7746 u34 34) u98 98),Z2031,Z2031⟩,Z2965⟩,⟨⟨Z286,Z4785,Z286,Z286⟩,⟨(R Z1195 u88 88),(R (R Z6839 u34 34) u98 98),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2225,Z3337⟩,⟨⟨(R u14 Z478 14),Z5045,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1421,(R (R Z7248 u34 34) u98 98),Z1421,Z1421⟩,(R u109 Z2358 109),Z3708⟩,⟨⟨Z615,(R (R Z5460 u56 56) u120 120),Z615,Z615⟩,⟨(R u128 Z1639 128),(R (R Z7457 u16 16) u80 80),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u49 Z2588 49),Z4070⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4538 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1025,Z1025⟩,⟨Z2083,Z7821,Z2083,Z2083⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z323,(R (R Z4885 u56 56) u120 120),Z323,Z323⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z6886 u16 16) u80 80),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,Z2249,Z3455⟩,⟨⟨Z513,(R (R Z5248 u91 91) u100 100),Z513,Z513⟩,⟨(R (R Z1462 u91 91) u124 124),Z7318,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u109 Z2412 109),Z3763⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5538 u56 56) u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7495,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),Z4198⟩⟩,⟨⟨⟨Z165,(R (R Z4606 u56 56) u120 120),Z165,Z165⟩,⟨(R u93 Z1077 93),Z6742,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2165,(R u60 Z3067 60)⟩,⟨⟨(R u24 Z359 24),(R Z4954 u91 91),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1336,(R (R Z6996 u34 34) u98 98),Z1336,Z1336⟩,Z2275,Z3506⟩,⟨⟨(R Z561 u91 91),(R (R Z5294 u56 56) u120 120),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1500,(R (R Z7404 u16 16) u80 80),Z1500,Z1500⟩,(R Z2483 u80 80),Z3875⟩,⟨⟨Z906,(R (R Z5621 u56 56) u120 120),Z906,Z906⟩,⟨(R u109 Z1905 109),(R (R Z7589 u34 34) u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2754,(R Z4266 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4379,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5693 u91 91),Z969,Z969⟩,⟨(R Z1976 u98 98),Z7730,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z244 u77 77),Z4737,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1149 24),(R (R Z6789 u16 16) u80 80),(R u24 Z1149 24),(R u24 Z1149 24)⟩,Z2211,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z447 65),Z5003,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z7148,Z1382,Z1382⟩,(R u45 Z2330 45),Z3619⟩,⟨⟨Z594,(R Z5380 u100 100),Z594,Z594⟩,⟨(R u29 Z1564 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49),(R Z4011 u100 100)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4482 u91 91) u103 103),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z999,(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),Z999,Z999⟩,⟨Z2037,(R (R Z7751 u34 34) u98 98),Z2037,Z2037⟩,Z2989⟩,⟨⟨(R Z295 u78 78),(R Z4816 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1199 u88 88),(R (R Z6845 u34 34) u98 98),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2232,Z3385⟩,⟨⟨Z495,(R Z5198 u100 100),Z495,Z495⟩,⟨(R u60 Z1426 60),Z7259,(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2382,Z3718⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5490 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7464 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2603 113),(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4559 u100 100) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,(R Z5830 u103 103),Z1035,Z1035⟩,(R u109 Z2110 109),(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z332,Z4923,Z332,Z332⟩,⟨(R u93 Z1286 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2253,Z3462⟩,⟨⟨Z529,(R (R (R Z5254 u56 56) u91 91) u120 120),Z529,Z529⟩,⟨(R u29 Z1468 29),(R (R Z7353 u34 34) u98 98),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2456 u64 64),Z3774⟩,⟨⟨(R Z776 u77 77),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1823,Z7517,Z1823,Z1823⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),Z4211⟩⟩,⟨⟨⟨Z178,Z4616,Z178,Z178⟩,⟨Z1095,Z6756,Z1095,Z1095⟩,Z2175,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u24 Z372 24),Z4964,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1345,(R (R Z7074 u16 16) u80 80),Z1345,Z1345⟩,(R (R Z2293 u100 100) u124 124),Z3547⟩,⟨⟨Z565,(R (R Z5308 u56 56) u120 120),Z565,Z565⟩,⟨(R u29 Z1505 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2508 113),Z3879⟩,⟨⟨Z926,(R (R Z5639 u56 56) u120 120),Z926,Z926⟩,⟨Z1924,Z7612,Z1924,Z1924⟩,Z2778,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z5661 u91 91),Z932,Z932⟩,⟨(R Z1947 u34 34),(R (R Z7689 u34 34) u98 98),(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z189 u100 100),(R (R Z4657 u56 56) u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1111 24),(R (R Z6769 u34 34) u98 98),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z2186 u98 98),(R Z3183 u61 61)⟩,⟨⟨Z392,(R Z4981 u100 100),Z392,Z392⟩,⟨Z1354,(R (R Z7080 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2302 45),Z3572⟩,⟨⟨Z575,(R Z5342 u100 100),Z575,Z575⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7417 u16 16) u80 80),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2513 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4407 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u91 91),(R (R (R Z5703 u56 56) u91 91) u120 120),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1996,(R (R Z7737 u34 34) u98 98),Z1996,Z1996⟩,(R Z2942 u125 125)⟩,⟨⟨(R u14 Z262 14),Z4744,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1167,Z6804,Z1167,Z1167⟩,Z2217,Z3321⟩,⟨⟨(R u14 Z465 14),Z5027,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1414,(R (R Z7195 u16 16) u80 80),Z1414,Z1414⟩,(R u45 Z2335 45),Z3672⟩,⟨⟨Z605,(R (R Z5404 u56 56) u120 120),Z605,Z605⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R (R Z7448 u16 16) u34 34) u80 80) u98 98),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2555 113),(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4497 u56 56) u91 91) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1007 24),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2048,Z7776,Z2048,Z2048⟩,(R Z2994 u124 124)⟩,⟨⟨Z308,(R Z4847 u91 91),Z308,Z308⟩,⟨(R u24 Z1207 24),Z6856,(R u24 Z1207 24),(R u24 Z1207 24)⟩,Z2239,Z3432⟩,⟨⟨(R Z506 u78 78),(R Z5223 u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1433 60),(R (R (R (R Z7297 u16 16) u34 34) u80 80) u98 98),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2393 45),Z3739⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5517 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7475 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113),Z4104⟩⟩,⟨⟨⟨Z141,(R Z4568 u100 100),Z141,Z141⟩,⟨(R Z1041 u88 88),(R (R Z5853 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2133,(R u60 Z3054 60)⟩,⟨⟨(R Z348 u103 103),(R (R Z4933 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1322,Z6948,Z1322,Z1322⟩,(R u60 Z2258 60),Z3488⟩,⟨⟨Z543,(R Z5271 u100 100),Z543,Z543⟩,⟨(R u93 Z1484 93),Z7381,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2461 u16 16) u64 64),Z3859⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5582 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z7546,Z1828,Z1828⟩,(R u113 Z2719 113),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5674 u91 91),Z941,Z941⟩,⟨Z1954,Z7712,Z1954,Z1954⟩,(R u63 Z2804 63)⟩,⟨⟨(R Z193 u100 100),(R (R Z4695 u56 56) u120 120),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1142 u88 88),(R (R Z6780 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2197,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4991 u91 91),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1358,Z7100,Z1358,Z1358⟩,(R u109 Z2313 109),Z3591⟩,⟨⟨Z585,(R Z5352 u91 91),Z585,Z585⟩,⟨(R u93 Z1531 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2517 113),Z3954⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R (R Z5728 u56 56) u103 103) u120 120),Z992,Z992⟩,⟨Z2002,(R (R Z7742 u34 34) u98 98),Z2002,Z2002⟩,(R u60 Z2959 60)⟩,⟨⟨Z277,(R Z4774 u100 100),Z277,Z277⟩,⟨Z1190,Z6812,Z1190,Z1190⟩,Z2222,Z3331⟩,⟨⟨(R u14 Z472 14),Z5036,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1418,(R (R Z7238 u34 34) u98 98),Z1418,Z1418⟩,(R u45 (R u14 Z2339 14) 45),Z3703⟩,⟨⟨(R Z612 u80 80),(R (R Z5439 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z7453 u16 16) u80 80),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u49 Z2579 49),Z4062⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4519,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,(R (R Z5803 u56 56) u120 120),Z1018,Z1018⟩,⟨(R (R Z2080 u103 103) u120 120),Z7797,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R Z2998 u124 124)⟩,⟨⟨Z317,(R (R (R Z4864 u56 56) u100 100) u120 120),Z317,Z317⟩,⟨(R u24 Z1218 24),Z6871,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z2246,Z3451⟩,⟨⟨(R Z510 u78 78),(R (R Z5231 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1456,(R (R Z7303 u16 16) u80 80),Z1456,Z1456⟩,(R u45 Z2397 45),Z3759⟩,⟨⟨(R Z750 u13 13),(R Z5527 u91 91),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1791,(R (R Z7486 u16 16) u80 80),Z1791,Z1791⟩,Z2626,Z4116⟩⟩,⟨⟨⟨Z160,(R (R (R Z4576 u56 56) u100 100) u120 120),Z160,Z160⟩,⟨(R u29 Z1051 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R Z2157 u34 34),(R u60 Z3061 60)⟩,⟨⟨(R Z352 u103 103),Z4946,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1329,(R (R Z6992 u34 34) u98 98),Z1329,Z1329⟩,(R u60 Z2262 60),Z3498⟩,⟨⟨Z556,(R (R Z5281 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1490 93),(R (R (R (R Z7401 u16 16) u34 34) u80 80) u98 98),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u128 Z2473 128),Z3868⟩,⟨⟨Z883,(R (R Z5604 u56 56) u120 120),Z883,Z883⟩,⟨Z1838,Z7582,Z1838,Z1838⟩,Z2742,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,(R (R (R (R Z5683 u56 56) u91 91) u103 103) u120 120),Z959,Z959⟩,⟨(R Z1972 u98 98),Z7720,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z4716 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z6786 u16 16) u80 80),Z1146,Z1146⟩,Z2205,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z440 65),(R Z4996 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R (R Z7131 u34 34) u98 98),Z1370,Z1370⟩,(R u109 Z2319 109),Z3615⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5359 u56 56) u91 91) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2522,Z3996⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4454 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z996 24),(R (R Z5748 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2032,(R (R Z7748 u34 34) u98 98),Z2032,Z2032⟩,Z2978⟩,⟨⟨Z289,(R Z4791 u103 103),Z289,Z289⟩,⟨(R Z1196 u88 88),(R (R Z6840 u34 34) u98 98),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2229,Z3339⟩,⟨⟨Z483,(R (R Z5047 u56 56) u120 120),Z483,Z483⟩,⟨(R u60 Z1422 60),(R (R Z7249 u34 34) u98 98),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2360 109),Z3710⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5469 u56 56) u100 100) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u128 Z1645 128),(R (R Z7459 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u49 Z2590 49),Z4072⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4539 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R Z5823 u103 103),Z1029,Z1029⟩,⟨(R u45 Z2084 45),Z7828,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z328,(R (R Z4890 u56 56) u120 120),Z328,Z328⟩,⟨Z1254,(R (R Z6932 u16 16) u80 80),Z1254,Z1254⟩,(R u60 Z2250 60),Z3456⟩,⟨⟨Z518,(R Z5249 u91 91),Z518,Z518⟩,⟨(R (R Z1463 u91 91) u124 124),Z7323,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u109 Z2421 109),Z3764⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5543 u100 100) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7498,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R Z2676 u120 120) u124 124),Z4200⟩⟩,⟨⟨⟨Z172,(R (R Z4607 u56 56) u120 120),Z172,Z172⟩,⟨(R u93 Z1082 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2166,(R u60 Z3068 60)⟩,⟨⟨(R u24 Z363 24),(R Z4956 u100 100),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1337,(R (R Z7069 u16 16) u80 80),Z1337,Z1337⟩,Z2281,Z3540⟩,⟨⟨(R Z562 u91 91),(R (R Z5299 u56 56) u120 120),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1501 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2505 49),Z3876⟩,⟨⟨Z908,(R (R (R Z5628 u56 56) u103 103) u120 120),Z908,Z908⟩,⟨(R u109 Z1906 109),(R (R Z7590 u34 34) u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2768,(R Z4268 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4384 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,(R (R (R Z5694 u56 56) u91 91) u120 120),Z972,Z972⟩,⟨Z1983,(R (R Z7733 u34 34) u98 98),Z1983,Z1983⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z4738,Z247,Z247⟩,⟨(R u24 Z1154 24),(R (R Z6790 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2212,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R u65 Z452 65),(R (R Z5008 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,Z7154,Z1383,Z1383⟩,(R u45 Z2331 45),Z3620⟩,⟨⟨Z595,(R (R Z5386 u56 56) u120 120),Z595,Z595⟩,⟨(R u29 Z1565 29),(R (R (R (R Z7444 u16 16) u34 34) u80 80) u98 98),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2549 113),(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4483 u91 91) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1000 24),(R Z5769 u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2039,(R (R Z7756 u34 34) u98 98),Z2039,Z2039⟩,Z2990⟩,⟨⟨(R Z297 u78 78),(R (R Z4822 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1202 24),(R (R Z6846 u34 34) u98 98),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2235,Z3395⟩,⟨⟨Z499,(R Z5200 u103 103),Z499,Z499⟩,⟨(R u60 Z1428 60),Z7266,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2383 45),Z3719⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5495 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7468 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2604 113),(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4560 u100 100) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2115 109),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨Z334,(R Z4925 u91 91),Z334,Z334⟩,⟨(R u93 Z1287 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 Z2254 60),Z3463⟩,⟨⟨Z531,(R Z5256 u91 91),Z531,Z531⟩,⟨(R u29 Z1469 29),(R (R Z7354 u34 34) u98 98),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2457 u16 16),Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5568 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,Z7520,Z1824,Z1824⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z4215 u100 100)⟩⟩,⟨⟨⟨Z179,(R Z4627 u103 103),Z179,Z179⟩,⟨(R u24 Z1096 24),Z6758,(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2178,Z3158⟩,⟨⟨(R Z375 u16 16),(R Z4971 u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1347,(R (R Z7075 u16 16) u80 80),Z1347,Z1347⟩,(R (R Z2294 u100 100) u124 124),Z3563⟩,⟨⟨Z567,Z5313,Z567,Z567⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7412 u16 16) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2509 113),Z3880⟩,⟨⟨Z927,(R (R Z5643 u56 56) u120 120),Z927,Z927⟩,⟨Z1934,Z7614,Z1934,Z1934⟩,Z2780,(R (R Z4298 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R (R Z5666 u91 91) u100 100),Z933,Z933⟩,⟨Z1948,(R (R Z7690 u34 34) u98 98),Z1948,Z1948⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z190 u100 100),(R (R Z4659 u56 56) u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1128,Z6770,Z1128,Z1128⟩,(R Z2187 u98 98),(R u128 Z3195 128)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4982,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z7082,Z1355,Z1355⟩,(R u45 Z2303 45),Z3574⟩,⟨⟨Z579,Z5345,Z579,Z579⟩,⟨(R u93 Z1527 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2514 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4408 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u91 91),(R (R (R Z5713 u56 56) u100 100) u120 120),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1998,(R (R Z7738 u34 34) u98 98),Z1998,Z1998⟩,Z2946⟩,⟨⟨(R u14 Z264 14),(R (R Z4747 u56 56) u120 120),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1174,(R (R Z6808 u34 34) u98 98),Z1174,Z1174⟩,Z2219,Z3323⟩,⟨⟨(R u14 Z466 14),(R Z5029 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1415,(R (R Z7197 u16 16) u80 80),Z1415,Z1415⟩,(R u45 (R u14 Z2336 14) 45),Z3675⟩,⟨⟨Z606,(R (R Z5408 u56 56) u120 120),Z606,Z606⟩,⟨(R u93 Z1581 93),(R (R (R (R Z7449 u16 16) u34 34) u80 80) u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4498 u56 56) u91 91) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z5784 u56 56) u100 100) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2071,Z7778,Z2071,Z2071⟩,(R Z2995 u124 124)⟩,⟨⟨Z309,(R (R Z4855 u56 56) u120 120),Z309,Z309⟩,⟨(R u24 Z1209 24),Z6857,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2240,Z3433⟩,⟨⟨(R Z507 u78 78),Z5224,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1450,(R (R Z7298 u16 16) u80 80),Z1450,Z1450⟩,(R u63 (R u45 Z2394 45) 63),Z3741⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5521 u91 91),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1765,(R (R Z7476 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2615 113),(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨Z149,(R Z4572 u100 100),Z149,Z149⟩,⟨Z1042,Z5855,Z1042,Z1042⟩,Z2136,(R u60 Z3055 60)⟩,⟨⟨(R Z349 u103 103),(R Z4940 u91 91),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1323,(R (R Z6949 u34 34) u98 98),Z1323,Z1323⟩,(R u60 Z2259 60),Z3489⟩,⟨⟨Z545,(R (R (R Z5273 u56 56) u100 100) u120 120),Z545,Z545⟩,⟨(R u93 Z1485 93),Z7386,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2466,Z3860⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5587 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,Z7554,Z1835,Z1835⟩,(R u113 Z2726 113),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,(R Z5675 u91 91),Z945,Z945⟩,⟨Z1960,Z7714,Z1960,Z1960⟩,(R u63 Z2807 63)⟩,⟨⟨(R u1 Z195 1),(R (R Z4696 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2198,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R Z4992 u91 91) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z7101,Z1359,Z1359⟩,(R u109 Z2314 109),Z3596⟩,⟨⟨(R Z586 u16 16),(R (R Z5353 u91 91) u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1533 93),(R (R (R (R Z7434 u16 16) u34 34) u80 80) u98 98),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2518 113),Z3974⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4450,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,(R (R Z5734 u56 56) u120 120),Z993,Z993⟩,⟨Z2003,(R (R Z7743 u34 34) u98 98),Z2003,Z2003⟩,(R u60 Z2961 60)⟩,⟨⟨Z283,Z4777,Z283,Z283⟩,⟨Z1193,Z6815,Z1193,Z1193⟩,Z2223,Z3333⟩,⟨⟨(R u14 Z476 14),(R (R Z5038 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1419,Z7239,Z1419,Z1419⟩,(R u109 Z2356 109),Z3704⟩,⟨⟨(R Z613 u80 80),(R Z5448 u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1606,(R (R Z7454 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2586 49),Z4064⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4523 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z5807 u56 56) u120 120),Z1023,Z1023⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7801,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z2999⟩,⟨⟨Z318,(R (R Z4872 u56 56) u120 120),Z318,Z318⟩,⟨(R u24 Z1222 24),Z6872,(R u24 Z1222 24),(R u24 Z1222 24)⟩,Z2247,Z3452⟩,⟨⟨(R Z511 u78 78),Z5242,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1460 u91 91),(R (R Z7305 u16 16) u80 80),(R Z1460 u91 91),(R Z1460 u91 91)⟩,(R u63 (R u45 Z2398 45) 63),Z3760⟩,⟨⟨Z767,(R (R (R Z5528 u56 56) u91 91) u120 120),Z767,Z767⟩,⟨Z1811,Z7490,Z1811,Z1811⟩,Z2628,Z4190⟩⟩,⟨⟨⟨Z161,Z4602,Z161,Z161⟩,⟨(R u93 Z1070 93),Z6734,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2158 u34 34),(R u60 Z3062 60)⟩,⟨⟨Z353,Z4947,Z353,Z353⟩,⟨Z1330,(R (R Z6994 u34 34) u98 98),Z1330,Z1330⟩,Z2269,Z3501⟩,⟨⟨(R Z559 u91 91),(R Z5285 u103 103),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1493 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u128 Z2475 128),Z3873⟩,⟨⟨Z894,(R Z5610 u100 100),Z894,Z894⟩,⟨Z1871,Z7586,Z1871,Z1871⟩,Z2751,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4370,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z5688 u91 91),Z960,Z960⟩,⟨(R Z1973 u98 98),Z7721,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u65 Z233 65),Z4734,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R (R Z6787 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2209,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4998 u56 56) u91 91) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,Z7138,Z1374,Z1374⟩,(R u109 Z2322 109),Z3616⟩,⟨⟨(R Z591 u16 16),(R (R Z5369 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4462,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R (R (R Z5757 u56 56) u100 100) u120 120),Z997,Z997⟩,⟨Z2034,(R (R Z7749 u34 34) u98 98),Z2034,Z2034⟩,Z2979⟩,⟨⟨Z292,(R (R Z4795 u56 56) u120 120),Z292,Z292⟩,⟨(R Z1197 u88 88),(R (R Z6841 u34 34) u98 98),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2230,Z3341⟩,⟨⟨Z488,(R (R Z5052 u56 56) u120 120),Z488,Z488⟩,⟨(R u60 Z1423 60),(R (R Z7251 u34 34) u98 98),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2361 109),Z3715⟩,⟨⟨(R Z617 u80 80),(R (R Z5477 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7461 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2591 49),(R Z4074 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4555 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1030,Z1030⟩,⟨(R u45 Z2096 45),Z7830,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u60 Z3009 60)⟩,⟨⟨Z329,(R (R Z4894 u56 56) u120 120),Z329,Z329⟩,⟨(R u29 Z1255 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2251,Z3458⟩,⟨⟨Z519,(R Z5252 u91 91),Z519,Z519⟩,⟨(R (R Z1464 u91 91) u124 124),Z7326,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R (R Z2433 u103 103) u127 127),Z3771⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z5547 u56 56) u100 100) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1815 u100 100),Z7499,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2677 u100 100) u120 120),Z4202⟩⟩,⟨⟨⟨Z173,(R (R Z4608 u56 56) u120 120),Z173,Z173⟩,⟨(R u93 Z1083 93),(R (R Z6754 u34 34) u98 98),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2172,(R u60 Z3072 60)⟩,⟨⟨(R u24 Z365 24),Z4959,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1342,(R (R Z7071 u16 16) u80 80),Z1342,Z1342⟩,(R Z2291 u124 124),Z3545⟩,⟨⟨(R Z563 u91 91),Z5301,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7406 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2506 113),Z3877⟩,⟨⟨Z920,(R (R Z5634 u56 56) u120 120),Z920,Z920⟩,⟨(R u109 Z1917 109),(R (R Z7591 u34 34) u98 98),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2769,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4402,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,(R Z5696 u91 91),Z981,Z981⟩,⟨Z1984,(R (R Z7734 u34 34) u98 98),Z1984,Z1984⟩,(R u113 Z2927 113)⟩,⟨⟨(R u14 Z255 14),(R Z4739 u91 91),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u24 Z1155 24),Z6799,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2213,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R Z455 u77 77),(R Z5014 u100 100),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1384,(R (R Z7173 u16 16) u80 80),Z1384,Z1384⟩,(R u45 Z2332 45),Z3642⟩,⟨⟨Z599,(R (R (R Z5393 u56 56) u103 103) u120 120),Z599,Z599⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R (R Z7445 u16 16) u34 34) u80 80) u98 98),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2550 113),(R Z4019 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4490 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1001 24),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2041,(R (R Z7757 u34 34) u98 98),Z2041,Z2041⟩,Z2991⟩,⟨⟨(R Z298 u78 78),Z4831,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1203 24),Z6848,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2236,Z3412⟩,⟨⟨Z500,Z5201,Z500,Z500⟩,⟨(R u60 Z1429 60),(R (R Z7293 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2384 45),Z3722⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5499 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7469 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2605 113),Z4088⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4563 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),(R (R Z5839 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2116 109),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨Z340,Z4928,Z340,Z340⟩,⟨(R u93 Z1299 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2255,Z3464⟩,⟨⟨Z536,(R (R Z5264 u56 56) u120 120),Z536,Z536⟩,⟨(R u29 Z1473 29),(R (R Z7356 u34 34) u98 98),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2458 u16 16) u64 64),Z3830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5570,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,(R (R Z7522 u34 34) u98 98),Z1825,Z1825⟩,(R u113 Z2708 113),(R Z4216 u100 100)⟩⟩,⟨⟨⟨Z181,(R (R (R Z4634 u56 56) u103 103) u120 120),Z181,Z181⟩,⟨Z1105,Z6761,Z1105,Z1105⟩,(R Z2183 u98 98),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z380,(R (R Z4975 u56 56) u120 120),Z380,Z380⟩,⟨Z1348,(R (R Z7077 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2297 45),Z3564⟩,⟨⟨Z568,(R (R Z5323 u56 56) u120 120),Z568,Z568⟩,⟨(R u29 Z1507 29),(R (R (R (R Z7413 u16 16) u34 34) u80 80) u98 98),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2510 113),Z3881⟩,⟨⟨Z929,(R (R Z5648 u56 56) u120 120),Z929,Z929⟩,⟨Z1940,Z7620,Z1940,Z1940⟩,(R Z2781 u120 120),(R (R Z4300 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4322 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R (R (R Z5668 u56 56) u91 91) u100 100) u120 120),Z934,Z934⟩,⟨(R Z1950 u34 34),(R (R Z7691 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2787⟩,⟨⟨(R Z191 u100 100),(R (R Z4679 u56 56) u120 120),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1131,Z6773,Z1131,Z1131⟩,(R Z2188 u98 98),(R u128 Z3198 128)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4985,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1356,Z7089,Z1356,Z1356⟩,(R u45 Z2306 45),Z3575⟩,⟨⟨Z580,(R (R Z5348 u56 56) u120 120),Z580,Z580⟩,⟨(R u93 Z1528 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2515 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4422 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R Z5721 u56 56) u120 120),Z989,Z989⟩,⟨Z1999,(R (R Z7739 u34 34) u98 98),Z1999,Z1999⟩,(R u60 Z2950 60)⟩,⟨⟨(R u14 Z267 14),Z4749,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1186,Z6809,Z1186,Z1186⟩,Z2220,Z3325⟩,⟨⟨(R u14 Z470 14),(R (R (R Z5032 u56 56) u103 103) u120 120),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1416,(R (R Z7199 u16 16) u80 80),Z1416,Z1416⟩,(R u45 Z2337 45),Z3680⟩,⟨⟨Z607,(R (R Z5413 u56 56) u120 120),Z607,Z607⟩,⟨(R u93 Z1582 93),(R (R (R (R Z7450 u16 16) u34 34) u80 80) u98 98),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2575,Z4054⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4499 u56 56) u91 91) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1009,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1009,Z1009⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z7785,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R Z2996 u124 124)⟩,⟨⟨Z310,(R (R Z4860 u100 100) u103 103),Z310,Z310⟩,⟨(R u24 Z1213 24),Z6863,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2242,Z3434⟩,⟨⟨(R Z508 u78 78),(R Z5225 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1451,(R (R Z7299 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2395 45),Z3756⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5525 u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1770,(R (R Z7480 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2616 113),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4574 u56 56) u100 100) u120 120),Z158,Z158⟩,⟨(R u29 Z1044 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2146,(R u60 Z3056 60)⟩,⟨⟨(R Z350 u103 103),Z4941,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1327,Z6956,Z1327,Z1327⟩,Z2260,Z3491⟩,⟨⟨Z547,Z5279,Z547,Z547⟩,⟨(R u93 Z1486 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u128 Z2467 128),Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5593 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,Z7555,Z1836,Z1836⟩,(R Z2731 u125 125),(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4354 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z946,(R (R (R Z5676 u56 56) u91 91) u120 120),Z946,Z946⟩,⟨Z1966,Z7715,Z1966,Z1966⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4714 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R (R (R (R Z6783 u16 16) u34 34) u80 80) u98 98),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2199,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z415 1),(R Z4993 u91 91),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,(R (R Z7128 u34 34) u98 98),Z1363,Z1363⟩,(R u109 Z2315 109),Z3613⟩,⟨⟨(R Z588 u16 16),(R Z5356 u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2519 113),Z3984⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z994 24),(R (R Z5739 u56 56) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2030,(R (R Z7745 u34 34) u98 98),Z2030,Z2030⟩,(R u60 Z2962 60)⟩,⟨⟨Z285,(R (R Z4780 u56 56) u120 120),Z285,Z285⟩,⟨Z1194,(R (R Z6829 u34 34) u98 98),Z1194,Z1194⟩,Z2224,Z3335⟩,⟨⟨(R u14 Z477 14),(R (R Z5043 u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u60 Z1420 60),Z7244,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2357 109),Z3706⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5450 u56 56) u91 91) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2587 49),Z4066⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4531,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,(R (R Z5812 u56 56) u120 120),Z1024,Z1024⟩,⟨(R (R Z2082 u100 100) u120 120),Z7820,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z320,(R (R (R Z4879 u56 56) u103 103) u120 120),Z320,Z320⟩,⟨(R (R u24 Z1224 24) u56 56),Z6879,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u60 Z2248 60),Z3454⟩,⟨⟨Z512,(R (R Z5243 u56 56) u120 120),Z512,Z512⟩,⟨(R (R Z1461 u91 91) u124 124),Z7314,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u109 Z2409 109),Z3762⟩,⟨⟨Z768,(R Z5530 u91 91),Z768,Z768⟩,⟨(R (R Z1812 u100 100) u103 103),Z7494,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u60 Z2648 60),Z4194⟩⟩,⟨⟨⟨Z164,Z4604,Z164,Z164⟩,⟨(R u93 Z1076 93),Z6735,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2159,(R u60 Z3066 60)⟩,⟨⟨(R u24 Z356 24),(R (R Z4948 u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1335,(R (R Z6995 u34 34) u98 98),Z1335,Z1335⟩,Z2272,Z3505⟩,⟨⟨Z560,(R (R (R Z5288 u56 56) u103 103) u120 120),Z560,Z560⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7403 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u128 Z2478 128),Z3874⟩,⟨⟨Z905,(R (R (R Z5613 u56 56) u100 100) u120 120),Z905,Z905⟩,⟨(R u45 Z1873 45),(R (R Z7588 u34 34) u98 98),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2752,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4374 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,(R (R (R Z5689 u56 56) u91 91) u120 120),Z968,Z968⟩,⟨(R Z1975 u98 98),Z7728,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u65 Z239 65),Z4735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,(R (R Z6788 u16 16) u80 80),Z1148,Z1148⟩,Z2210,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z446 65),(R Z5000 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z7145,Z1380,Z1380⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3618⟩,⟨⟨Z593,(R (R (R Z5378 u56 56) u100 100) u120 120),Z593,Z593⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7441 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2529 49),(R Z4002 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4475 u91 91) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R (R Z5761 u100 100) u103 103),Z998,Z998⟩,⟨Z2035,(R (R Z7750 u34 34) u98 98),Z2035,Z2035⟩,Z2982⟩,⟨⟨(R Z294 u78 78),(R (R Z4809 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1198 u88 88),(R (R Z6842 u34 34) u98 98),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2231,Z3351⟩,⟨⟨Z489,Z5194,Z489,Z489⟩,⟨Z1425,Z7257,Z1425,Z1425⟩,(R u109 Z2363 109),Z3716⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1659,(R (R Z7462 u16 16) u80 80),Z1659,Z1659⟩,(R u113 Z2602 113),Z4079⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4556 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1031,Z1031⟩,⟨Z2107,Z7840,Z2107,Z2107⟩,(R u63 Z3018 63)⟩,⟨⟨Z331,(R (R Z4899 u56 56) u120 120),Z331,Z331⟩,⟨(R u29 Z1261 29),(R (R (R (R Z6936 u16 16) u34 34) u80 80) u98 98),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u60 Z2252 60),Z3460⟩,⟨⟨Z522,(R Z5253 u91 91),Z522,Z522⟩,⟨(R Z1465 u124 124),Z7330,(R Z1465 u124 124),(R Z1465 u124 124)⟩,Z2435,Z3773⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5555 u56 56) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1817 u103 103),Z7516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2678 u100 100) u124 124),(R Z4206 u91 91)⟩⟩,⟨⟨⟨Z175,Z4615,Z175,Z175⟩,⟨Z1091,Z6755,Z1091,Z1091⟩,Z2174,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u24 Z369 24),(R (R Z4962 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1344,(R (R (R (R Z7072 u16 16) u34 34) u80 80) u98 98),Z1344,Z1344⟩,(R (R Z2292 u100 100) u124 124),Z3546⟩,⟨⟨(R Z564 u91 91),(R (R Z5303 u56 56) u120 120),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1504 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2507 113),Z3878⟩,⟨⟨Z921,Z5638,Z921,Z921⟩,⟨(R Z1920 u103 103),Z7608,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2777,(R Z4283 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4405 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u91 91),(R (R (R Z5698 u56 56) u91 91) u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1987,(R (R Z7735 u34 34) u98 98),Z1987,Z1987⟩,(R u113 Z2934 113)⟩,⟨⟨(R u14 Z256 14),(R Z4741 u100 100),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u24 Z1158 24),Z6800,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2214,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z459,(R (R (R Z5017 u56 56) u100 100) u120 120),Z459,Z459⟩,⟨Z1385,(R (R Z7191 u16 16) u80 80),Z1385,Z1385⟩,(R u45 (R u14 Z2333 14) 45),Z3649⟩,⟨⟨Z600,(R (R Z5399 u56 56) u120 120),Z600,Z600⟩,⟨(R u29 Z1567 29),(R (R (R (R Z7446 u16 16) u34 34) u80 80) u98 98),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2552 113),Z4032⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4491 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1002 24),(R Z5774 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2043,Z7769,Z2043,Z2043⟩,Z2992⟩,⟨⟨(R Z299 u78 78),(R (R Z4834 u56 56) u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1204 24),Z6849,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2237,Z3417⟩,⟨⟨Z501,(R (R Z5204 u56 56) u120 120),Z501,Z501⟩,⟨(R u60 Z1431 60),(R (R Z7294 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u63 (R u45 Z2385 45) 63),Z3733⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5504 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7470 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113),Z4096⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4564 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),(R (R Z5843 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2121 109),(R (R Z3049 u91 91) u124 124)⟩,⟨⟨Z343,(R Z4929 u103 103),Z343,Z343⟩,⟨(R Z1304 u91 91),(R (R Z6941 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u60 Z2256 60),Z3465⟩,⟨⟨Z539,(R (R Z5269 u100 100) u103 103),Z539,Z539⟩,⟨(R u29 Z1477 29),Z7364,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2459 u16 16) u64 64),Z3854⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5573 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,(R (R Z7525 u34 34) u98 98),Z1826,Z1826⟩,(R u113 Z2713 113),(R Z4224 u103 103)⟩⟩,⟨⟨⟨Z184,(R (R (R Z4635 u56 56) u103 103) u120 120),Z184,Z184⟩,⟨(R u24 Z1107 24),(R (R Z6764 u16 16) u80 80),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R Z2184 u98 98),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z383,(R Z4979 u91 91),Z383,Z383⟩,⟨Z1349,(R (R Z7078 u16 16) u80 80),Z1349,Z1349⟩,(R u45 Z2298 45),Z3566⟩,⟨⟨Z569,(R Z5332 u103 103),Z569,Z569⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7415 u16 16) u80 80),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2511 113),Z3882⟩,⟨⟨Z930,(R Z5657 u91 91),Z930,Z930⟩,⟨(R Z1945 u34 34),Z7621,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R Z2782 u120 120),Z4306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22674 ok22674)
