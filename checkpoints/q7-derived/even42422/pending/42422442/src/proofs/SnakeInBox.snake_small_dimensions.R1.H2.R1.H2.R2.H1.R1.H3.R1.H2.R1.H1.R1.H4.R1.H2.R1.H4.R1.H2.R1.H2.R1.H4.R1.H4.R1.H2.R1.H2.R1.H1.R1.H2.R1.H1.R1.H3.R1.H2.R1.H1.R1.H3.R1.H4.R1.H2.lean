import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s20516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527046280379342618640) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 1008905279020531764) (lf 11745468587) (lf 11745468587)) (node (lf 119311307530437) (lf 15570616358) (lf 119311307530437) (lf 119311307530437)) (lf 3416479)) (node (node (lf 79791760605864921497911300) (lf 94563234840600) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93091568025198314593222676) (lf 698139315498287116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810635) (lf 1153055657374416952) (lf 1810635) (lf 1810635)) (lf 3424597)) (node (node (lf 1140973581) (lf 7822203200455068467230) (lf 1140973581) (lf 1140973581)) (node (lf 2056363) (lf 127555698122808) (lf 2056363) (lf 2056363)) (lf 1990891) (lf 116559171977240)) (node (node (lf 1288081174635470862) (lf 7527082324569524437036) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217785703672605851654) (lf 1153002877996924942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224480056519836713138) (lf 1135012670153392192))) (node (node (node (lf 7158066364012550996100) (lf 9297969740255699828752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 105558351347776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 134153572876356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211543)) (node (node (lf 11476787339) (lf 963869282075574296) (lf 11476787339) (lf 11476787339)) (node (lf 12416606359) (lf 882790748645785614) (lf 12416606359) (lf 12416606359)) (node (lf 6241820749) (lf 140753461887046) (lf 6241820749) (lf 6241820749)) (lf 3285391)) (node (node (lf 14161207443) (lf 86866653675550) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 17181925608) (lf 12685058221) (lf 12685058221)) (lf 15906676901) (lf 1134993975838007326)) (node (node (lf 88253503491431971867082756) (lf 1135001672419442732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15772262603) (lf 1071975468100157454) (lf 15772262603) (lf 15772262603)) (lf 1135041811574325428) (lf 954875276826345539))) (node (node (node (lf 10000375941) (lf 1008885487811280912) (lf 10000375941) (lf 10000375941)) (node (lf 3154485265) (lf 112155421147208) (lf 3154485265) (lf 3154485265)) (node (lf 135804116066455) (lf 1949928) (lf 135804116066455) (lf 135804116066455)) (lf 3195173)) (node (node (lf 112711552835717) (lf 1135019264605519896) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287171734) (lf 127553751924758) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 794719) (lf 3359103)) (node (node (lf 116560313360516) (lf 7084333443002902364200) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819226783) (lf 1153029265873731592) (lf 12819226783) (lf 12819226783)) (lf 16577781927) (lf 94568939372588)) (node (node (lf 10846892702916925472774) (lf 9297969756748374245422) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1062970472097415308) (lf 1153012774004375572) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056435) (lf 756683904919994384))) (node (node (node (lf 9597689991) (lf 1008893184392282136) (lf 9597689991) (lf 9597689991)) (node (lf 532497) (lf 8265105227498765598796) (lf 532497) (lf 532497)) (node (lf 48933972287513) (lf 7305793448880598712356) (lf 48933972287513) (lf 48933972287513)) (lf 3375425)) (node (node (lf 81605370723237347941498886) (lf 7822176178857304195102) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 516157) (lf 747687708499165220) (lf 516157) (lf 516157)) (lf 123709958095064) (lf 1008885487810928656)) (node (node (lf 48929945329673) (lf 963862685005971496) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 81373255860236) (lf 1630403) (lf 1630403)) (lf 139104127590573) (lf 1135002771931029550)) (node (node (lf 2751766537) (lf 9298077843139431333934) (lf 2751766537) (lf 2751766537)) (node (lf 598033) (lf 17181098006) (lf 598033) (lf 598033)) (lf 25636552798) (lf 7526983229984559317008)))) (node (node (node (node (lf 1204357) (lf 9297933711458680799248) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 8265060178308352278580) (lf 15772016811) (lf 15772016811)) (node (lf 117112149942421) (lf 108863999754296) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 92918464454791) (lf 864786790262095896) (lf 92918464454791) (lf 92918464454791)) (node (lf 134702859493557) (lf 738675560435449868) (lf 134702859493557) (lf 134702859493557)) (node (lf 2056415) (lf 1044953873959813188) (lf 2056415) (lf 2056415)) (lf 3424599)) (node (node (lf 139279) (lf 7527082316872943042590) (lf 139279) (lf 139279)) (node (lf 4362575917) (lf 138004280148036) (lf 4362575917) (lf 4362575917)) (lf 1990819) (lf 138546787147800)) (node (node (lf 999903581552459918) (lf 8264952087519248678956) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457193447558) (lf 15973072910) (lf 126457193447558) (lf 126457193447558)) (lf 7852433461) (lf 5235081283))) (node (node (node (lf 2483101701) (lf 7822284257551779889168) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1135012667535720512) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 15570878534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424537)) (node (node (lf 3020005387) (lf 918839882200645656) (lf 3020005387) (lf 3020005387)) (node (lf 12416508055) (lf 10403086356) (lf 12416508055) (lf 12416508055)) (node (lf 761933) (lf 140753462034520) (lf 761933) (lf 761933)) (lf 3424633)) (node (node (lf 3556974613) (lf 1134993975838048286) (lf 3556974613) (lf 3556974613)) (node (lf 1564735) (lf 78074452492296) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 810740302842593320)) (node (node (lf 99517413531813) (lf 963864884029276204) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167947789) (lf 90169885884436) (lf 5167947789) (lf 5167947789)) (lf 16577781975) (lf 116553870327875))) (node (node (node (lf 13221666949) (lf 9298122862643030704144) (lf 13221666949) (lf 13221666949)) (node (lf 385065) (lf 117653516173384) (lf 385065) (lf 385065)) (node (lf 1777753) (lf 1949932) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 918828891648401546) (lf 138546787237912) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362543157) (lf 16845832248) (lf 4362543157) (lf 4362543157)) (lf 6376054815) (lf 3506559)) (node (node (lf 10671546515) (lf 8264925063722461151272) (lf 10671546515) (lf 10671546515)) (node (lf 141300197728441) (lf 9002902895471056437256) (lf 141300197728441) (lf 141300197728441)) (lf 128108541542568) (lf 1008913530458210348)) (node (node (lf 11342766215) (lf 7822284274044454305838) (lf 11342766215) (lf 11342766215)) (node (lf 647245) (lf 1044943975133790228) (lf 647245) (lf 647245)) (lf 1711436585662906428) (lf 864770297587499024))) (node (node (node (lf 10134610055) (lf 810740295393411096) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 9298167936022699835476) (lf 12148170899) (lf 12148170899)) (node (lf 5973286937) (lf 1044943976207532068) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 87420906365063) (lf 6420241643651337650206) (lf 87420906365063) (lf 87420906365063)) (node (lf 1548467) (lf 1130512369127571492) (lf 1548467) (lf 1548467)) (lf 140752589652184) (lf 89620801110040)) (node (node (lf 10330573028832560971784) (lf 9298077839840896450600) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681079912863791333380) (lf 107761535320076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135037413930598572) (lf 954862082686738484)) (node (node (lf 128104447402149) (lf 8265105211006091182126) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 91270471270436) (lf 14430150867) (lf 14430150867)) (lf 17249042656) (lf 8264852992934283558928)))) (node (node (node (node (lf 1204359) (lf 7895990169053459496976) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 1008905279020580916) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 134152767569976) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 756683911430455428) (lf 954858784151683096) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 134702322458773) (lf 891797947766325260) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1108013064836268100) (lf 2056395) (lf 2056395)) (lf 3440987)) (node (node (lf 79724190736521) (lf 8264952079822667284510) (lf 79724190736521) (lf 79724190736521)) (node (lf 499765) (lf 138004280164422) (lf 499765) (lf 499765)) (lf 7852564517) (lf 864780749256523806)) (node (node (lf 352291) (lf 864785691690139692) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 7231862345302922264590) (lf 40136939708425) (lf 40136939708425)) (lf 139104664461493) (lf 117653516124227))) (node (node (node (lf 4630618117) (lf 79170072281104) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 9298077853035035983936) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 17181491270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440925)) (node (node (lf 5167489029) (lf 1135012667535654936) (lf 5167489029) (lf 5167489029)) (node (lf 16577355943) (lf 891797948303196180) (lf 16577355943) (lf 16577355943)) (node (lf 16980386013) (lf 17181819112) (lf 16980386013) (lf 16980386013)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 1008893184392675358) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243487) (lf 108860778528776) (lf 4228243487) (lf 4228243487)) (lf 16040927463) (lf 963862690173468712)) (node (node (lf 99517413499013) (lf 8265105209906579554348) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306960629957) (lf 15838904340) (lf 130306960629957) (lf 130306960629957)) (lf 7986683961) (lf 138546787237955))) (node (node (node (lf 1543577607) (lf 783713199668314136) (lf 1543577607) (lf 1543577607)) (node (lf 3020234769) (lf 1135023662652096584) (lf 3020234769) (lf 3020234769)) (node (lf 53332287348761) (lf 16376512628) (lf 53332287348761) (lf 53332287348761)) (lf 3326247)) (node (node (lf 25840603766799) (lf 1135024762163740696) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362543145) (lf 16846094424) (lf 4362543145) (lf 4362543145)) (lf 15101321431) (lf 774708755769425936)) (node (node (lf 118208171532423) (lf 7896017203845363302440) (lf 118208171532423) (lf 118208171532423)) (node (lf 140750441922748) (lf 1153040260990173192) (lf 140750441922748) (lf 140750441922748)) (lf 16040960235) (lf 95668450951214)) (node (node (lf 8486285992611741450374) (lf 918829986596061230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302198289) (lf 140753058824212) (lf 5302198289) (lf 5302198289)) (lf 141304224653533) (lf 954842291477086224))) (node (node (node (lf 13356032135) (lf 92364211552280) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 738675560167014408) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034163414) (lf 129757942693926) (lf 15034163414) (lf 15034163414)) (lf 3293509)) (node (node (lf 96217938911367) (lf 774706002561171486) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564851) (lf 828753601303609382) (lf 1564851) (lf 1564851)) (lf 1925349) (lf 95668450738200)) (node (node (lf 156134677839884) (lf 9298122875837170237480) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111747289221) (lf 134149814779916) (lf 117111747289221) (lf 117111747289221)) (lf 16040935654) (lf 1135006073083625524)) (node (node (lf 128105521160357) (lf 7527136372163099492404) (lf 128105521160357) (lf 128105521160357)) (node (lf 1744981) (lf 118758262374436) (lf 1744981) (lf 1744981)) (lf 17248813248) (lf 756683907470262288)))) (node (node (node (node (lf 1335435) (lf 810727102998806544) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 8265105214304626065460) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 118760409858116) (lf 134704470204565) (lf 134704470204565)) (lf 3244301)) (node (node (lf 1006739467) (lf 864790088797028376) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 10403037198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 1071975471858253894) (lf 6510321749) (lf 6510321749)) (lf 3408225)) (node (node (lf 9731948680) (lf 7822284265248361283614) (lf 9731948680) (lf 9731948680)) (node (lf 1024061) (lf 16846258408) (lf 1024061) (lf 1024061)) (lf 15638241477) (lf 954852741804097566)) (node (node (lf 1400995) (lf 94563235069996) (lf 1400995) (lf 1400995)) (node (lf 4899512329) (lf 9002749776382260445198) (lf 4899512329) (lf 4899512329)) (lf 1135041812513980596) (lf 138546787188803))) (node (node (node (lf 9463472261) (lf 7822338300747308433424) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 8265096213702441074752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610110881943) (lf 134154915053656) (lf 122610110881943) (lf 122610110881943)) (lf 3408159)) (node (node (lf 112709673787531) (lf 123151745351704) (lf 112709673787531) (lf 112709673787531)) (node (lf 855785096216887446) (lf 738675561106538518) (lf 855785096216887446) (lf 855785096216887446)) (lf 1135030266232471756) (lf 3416479)) (node (node (lf 116558232961156) (lf 774711499716657192) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575599) (lf 17180983304) (lf 12953575599) (lf 12953575599)) (lf 16577847527) (lf 810742501865848876)) (node (node (lf 8412526040113757855906) (lf 7527082325669036064814) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 990904631520952460) (lf 17181081620) (lf 990904631520952460) (lf 990904631520952460)) (lf 1693418338862694456) (lf 1135023662652096579))) (node (node (node (lf 2617368583) (lf 918821190502694936) (lf 2617368583) (lf 2617368583)) (node (lf 368657) (lf 954875276826361932) (lf 368657) (lf 368657)) (node (lf 53332287332425) (lf 17181868148) (lf 53332287332425) (lf 53332287332425)) (lf 3506485)) (node (node (lf 43432789794827) (lf 6641584558137745408030) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416622761) (lf 1949851) (lf 12416622761) (lf 12416622761)) (lf 1585320401457348696) (lf 918813493921603600)) (node (node (lf 13745439023113) (lf 7896071247040891846696) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 130857722511368) (lf 581699) (lf 581699)) (lf 139104127639757) (lf 95662746656814)) (node (node (lf 3825541159) (lf 1135002771931070510) (lf 3825541159) (lf 3825541159)) (node (lf 630857) (lf 1153056754470141972) (lf 630857) (lf 630857)) (lf 9445872513900345131196) (lf 6346391609265000529936))) (node (node (node (lf 40134926016521) (lf 810742494416699416) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 138004279656456) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 1099005864776204344) (lf 778323) (lf 778323)) (lf 3227975)) (node (node (lf 783713206245908618) (lf 7084333437505344225310) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466539) (lf 130853025046566) (lf 1466539) (lf 1466539)) (lf 1925351) (lf 4832387096)) (node (node (lf 1279072875734794252) (lf 783720898397323308) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1026937276495052932) (lf 129757942480908) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040902830) (lf 963875884313002048)) (node (node (lf 1044936279962468516) (lf 918833285130944564) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327135043605) (lf 134151425392676) (lf 64327135043605) (lf 64327135043605)) (lf 3219847) (lf 6420241635954756255760))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774698305979777040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1135006070465953844) (lf 11611234443) (lf 11611234443)) (node (lf 134704738771155) (lf 15973269542) (lf 134704738771155) (lf 134704738771155)) (lf 3449251)) (node (node (lf 79791760605869319544422404) (lf 963864884028997656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716973740197) (lf 698140415009931276) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810587) (lf 1062958376864497732) (lf 1810587) (lf 1810587)) (lf 3539285)) (node (node (lf 1140973581) (lf 7895990176750040891422) (lf 1140973581) (lf 1140973581)) (node (lf 9224227824150015983770) (lf 130854233006136) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925315) (lf 116553870237720)) (node (node (lf 10551960982613777367054) (lf 810742496161595436) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217821732469624815622) (lf 6051207674188580175886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007157) (lf 112155286896675))) (node (node (node (lf 1089541) (lf 864770298124697616) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 954868679756546112) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 135253084520516) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 13624270987) (lf 1008905279020367896) (lf 13624270987) (lf 13624270987)) (node (lf 16577405107) (lf 127553751859214) (lf 16577405107) (lf 16577405107)) (node (lf 8389369941) (lf 129757943103576) (lf 8389369941) (lf 8389369941)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 954849988058873886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 16846274796) (lf 16980091061) (lf 16980091061)) (lf 16443547845) (lf 774711505823563816)) (node (node (lf 88255274378863047984037892) (lf 918828887218683948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1153040261392826382) (lf 13758980235) (lf 13758980235)) (lf 2023543) (lf 1008918477656555596))) (node (node (node (lf 11074117765) (lf 1134986279256702992) (lf 11074117765) (lf 11074117765)) (node (lf 385069) (lf 954875276826345544) (lf 385069) (lf 385069)) (node (lf 9076798002144061571270) (lf 16376463476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 774698310208405636) (lf 116553870327832) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989973884518550) (lf 11007123492) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 6510338079) (lf 3383707)) (node (node (lf 1237015) (lf 783718698971414568) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1044943974328483848) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 954857689941966892)) (node (node (lf 88859811084653856798556166) (lf 864786790799114286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302181903) (lf 1062950677061763092) (lf 5302181903) (lf 5302181903)) (lf 2056427) (lf 774698303697911824))) (node (node (node (lf 10134560903) (lf 1134993975837704216) (lf 10134560903) (lf 10134560903)) (node (lf 11215908652483279650832) (lf 9298167931624653324364) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 5973385241) (lf 7969876235535350530084) (lf 5973385241) (lf 5973385241)) (lf 3408193)) (node (node (lf 81605370723245044590043142) (lf 7895963155152276619294) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 516147) (lf 828752501791981604) (lf 516147) (lf 516147)) (lf 1153045214564942040) (lf 1008913528579162128)) (node (node (lf 48932092846101) (lf 1008898681950765096) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 90169349013516) (lf 1663171) (lf 1663171)) (lf 130307497500845) (lf 864790095440904244)) (node (node (lf 31338833158153) (lf 963865983540903982) (lf 31338833158153) (lf 31338833158153)) (node (lf 794641) (lf 1044925283570057238) (lf 794641) (lf 794641)) (lf 210014640521278) (lf 711647911196475408)))) (node (node (node (node (lf 1335429) (lf 783705504831881232) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 9298077846437966217268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007239381) (lf 15570763832) (lf 134705007239381) (lf 134705007239381)) (lf 3178761)) (node (node (lf 92918464454789) (lf 95662343831576) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716973625493) (lf 747682759690207244) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 1071975471724036164) (lf 1826971) (lf 1826971)) (lf 3490135)) (node (node (lf 1140957193) (lf 810734799580200990) (lf 1140957193) (lf 1140957193)) (node (lf 532541) (lf 138004548583492) (lf 532541) (lf 532541)) (lf 8929278100447367282850) (lf 756694358199435294)) (node (node (lf 1335331) (lf 9297969755648862617644) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 135249460641806) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104664576213) (lf 13086867528))) (node (node (node (lf 4630585349) (lf 7896071233846752313360) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 918839882334961728) (lf 3154468903) (lf 3154468903)) (node (lf 103366625961301253300994070) (lf 15839313990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3490073)) (node (node (lf 3020038157) (lf 105558351282200) (lf 3020038157) (lf 3020038157)) (node (lf 16577405095) (lf 16845537300) (lf 16577405095) (lf 16577405095)) (node (lf 1024093) (lf 1153056759033544792) (lf 1024093) (lf 1024093)) (lf 3449251)) (node (node (lf 5704458261) (lf 918821190637289502) (lf 5704458261) (lf 5704458261)) (node (lf 4362592303) (lf 1044916486537379848) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 810740296400142376)) (node (node (lf 95119098552453) (lf 1008900880974069804) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886871749) (lf 101165002326036) (lf 130305886871749) (lf 130305886871749)) (lf 135805928259798) (lf 117653516173379))) (node (node (node (lf 13221798021) (lf 9298167898639304491024) (lf 13221798021) (lf 13221798021)) (node (lf 4362461201) (lf 123151745400904) (lf 4362461201) (lf 4362461201)) (node (lf 5973401685) (lf 16376496244) (lf 5973401685) (lf 5973401685)) (lf 3227943)) (node (node (lf 918828891447050372) (lf 963886874261880856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638497305) (lf 13154607172) (lf 31339638497305) (lf 31339638497305)) (lf 778319) (lf 3539327)) (node (node (lf 118208171532435) (lf 7084360464600666636328) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115624304824) (lf 1153030365385375752) (lf 106115624304824) (lf 106115624304824)) (lf 128108541542568) (lf 1135001675037114412)) (node (node (lf 15503532199) (lf 7896071250339426730030) (lf 15503532199) (lf 15503532199)) (node (lf 5302231057) (lf 1153030366190682132) (lf 5302231057) (lf 5302231057)) (lf 208915598639164) (lf 79169669234704))) (node (node (node (lf 11208351879) (lf 864783491727163416) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 9298167937122211463254) (lf 1466515) (lf 1466515)) (node (lf 123709622509781) (lf 129757942677540) (lf 123709622509781) (lf 123709622509781)) (lf 3178821)) (node (node (lf 96216999387271) (lf 6641602572536254922782) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548459) (lf 127554355945508) (lf 1548459) (lf 1548459)) (lf 843877) (lf 94560953065496)) (node (node (lf 1302683) (lf 1008898681950814248) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 108861046964236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1067481769849749676) (lf 963869287243235380)) (node (node (lf 128105521160359) (lf 9298122879135705120814) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295916691) (lf 101166076067876) (lf 14295916691) (lf 14295916691)) (lf 17249042624) (lf 9297870661063897497616)))) (node (node (node (node (lf 1335431) (lf 8264925050528321617936) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 1135006070466002996) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771093) (lf 135252279214136) (lf 134704738771093) (lf 134704738771093)) (lf 3326217)) (node (node (lf 92368171745412) (lf 963865983540641816) (lf 92368171745412) (lf 92368171745412)) (node (lf 6936804533563976614036) (lf 127553751842828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 140753059217476) (lf 1663131) (lf 1663131)) (lf 3490139)) (node (node (lf 79724123619464) (lf 9297969747952281223198) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107765) (lf 130855172530246) (lf 8389107765) (lf 8389107765)) (lf 6778560549) (lf 86866250981406)) (node (node (lf 417827) (lf 7896071249239915102252) (lf 417827) (lf 417827)) (node (lf 5973286983) (lf 7305649321597894688782) (lf 5973286983) (lf 5973286983)) (lf 139104664330421) (lf 117660831105096))) (node (node (node (lf 2483200005) (lf 954842291477479440) (lf 2483200005) (lf 2483200005)) (node (lf 855780147877691534) (lf 963875879145553984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038389123694614) (lf 15571026008) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490077)) (node (node (lf 5167751181) (lf 5235081240) (lf 5167751181) (lf 5167751181)) (node (lf 16577355927) (lf 127553751908372) (lf 16577355927) (lf 16577355927)) (node (lf 14832804045) (lf 140753864818804) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 117110136283283) (lf 9298113863140357341214) (lf 117110136283283) (lf 117110136283283)) (node (lf 516143) (lf 15570370568) (lf 516143) (lf 516143)) (lf 16577798375) (lf 1008913530189774888)) (node (node (lf 125906229502117) (lf 9298122878036193493036) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793800333) (lf 15973122068) (lf 121509793800333) (lf 121509793800333)) (lf 7852466233) (lf 138551552344142))) (node (node (node (lf 2617319431) (lf 810734797835190296) (lf 2617319431) (lf 2617319431)) (node (lf 368681) (lf 1008923970718318664) (lf 368681) (lf 368681)) (node (lf 5973401673) (lf 16510730358) (lf 5973401673) (lf 5973401673)) (lf 3244337)) (node (node (lf 43432789811215) (lf 1135030259721961496) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362543129) (lf 1900699) (lf 4362543129) (lf 4362543129)) (lf 15101321375) (lf 783715955024183312)) (node (node (lf 14429708439) (lf 8264952085320225423400) (lf 14429708439) (lf 14429708439)) (node (lf 140750441922744) (lf 129757942448136) (lf 140750441922744) (lf 140750441922744)) (lf 15906726091) (lf 107214061240366)) (node (node (lf 1384489) (lf 95662746697774) (lf 1384489) (lf 1384489)) (node (lf 794703) (lf 1099008061383540756) (lf 794703) (lf 794703)) (lf 141304224653501) (lf 963849490866044944))) (node (node (node (lf 1122313) (lf 1008898681950502936) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 747682759421771784) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034163412) (lf 140753058971686) (lf 15034163412) (lf 15034163412)) (lf 3342661)) (node (node (lf 6420178585566483398790) (lf 7822194193255813709854) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564843) (lf 882796796832153638) (lf 1564843) (lf 1564843)) (lf 1990885) (lf 98966985670680)) (node (node (lf 156136825323532) (lf 9298167911833444024360) (lf 156136825323532) (lf 156136825323532)) (node (lf 1026937276964839618) (lf 135249326424076) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407344877742) (lf 105557948653632)) (node (node (lf 128104447385737) (lf 864790089736650804) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158341) (lf 15570599972) (lf 64327135158341) (lf 64327135158341)) (lf 141304157438144) (lf 7822176171160722800656)))) (node (node (node (node (lf 1597579) (lf 7822230214356251344912) (lf 1597579) (lf 1597579)) (node (lf 130304812884109) (lf 9298122882434240004148) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406084) (lf 15570862148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162383)) (node (node (lf 9597722763) (lf 98960878764056) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 16845488142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 1153040265150922822) (lf 6510321741) (lf 6510321741)) (lf 3490145)) (node (node (lf 9731932296) (lf 7896071241543333707806) (lf 9731932296) (lf 9731932296)) (node (lf 12953559221) (lf 15973810331) (lf 12953559221) (lf 12953559221)) (lf 15638241445) (lf 954849988058832926)) (node (node (lf 1466531) (lf 954857684640268332) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 1044943974731137038) (lf 48933166948361) (lf 48933166948361)) (lf 1135041812513849524) (lf 138551552344136))) (node (node (node (lf 10000343173) (lf 9298077826646756917264) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 8265105220901695832128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 135254426697816) (lf 135804250415303) (lf 135804250415303)) (lf 3440927)) (node (node (lf 95117487743109) (lf 138546787188760) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974287270054) (lf 747682760361295894) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1826911) (lf 3441021)) (node (node (lf 116560313360530) (lf 7527046293573482151976) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575583) (lf 1044942874816839688) (lf 12953575583) (lf 12953575583)) (lf 16040911047) (lf 864785697394393132)) (node (node (lf 8412490009117514285188) (lf 810743595673223214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062962225558880396) (lf 1044925283435839508) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 206716105588792) (lf 1135024764781297750))) (node (node (node (lf 4764852231) (lf 86866653331480) (lf 4764852231) (lf 4764852231)) (node (lf 4362412049) (lf 963882476215320652) (lf 4362412049) (lf 4362412049)) (node (lf 6510288981) (lf 17181884534) (lf 6510288981) (lf 6510288981)) (lf 3359035)) (node (node (lf 43432789794823) (lf 7084306415907579953182) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953526441) (lf 2056430) (lf 12953526441) (lf 12953526441)) (lf 141302345490649) (lf 79170072240144)) (node (node (lf 31337759301653) (lf 8265006128515753967656) (lf 31337759301653) (lf 31337759301653)) (node (lf 614467) (lf 140753461379080) (lf 614467) (lf 614467)) (lf 139104127639725) (lf 1008901984982138926)) (node (node (lf 2751782921) (lf 918829986730311726) (lf 2751782921) (lf 2751782921)) (node (lf 794701) (lf 90170020102166) (lf 794701) (lf 794701)) (lf 9445872513900345000124) (lf 6641539514444890226704))) (node (node (node (lf 40134926082057) (lf 864785690750451736) (lf 40134926082057) (lf 40134926082057)) (node (lf 93089501971846011145191444) (lf 130852286693384) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1558297154291384394) (lf 140753059119160) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3293511)) (node (node (lf 783713206245908614) (lf 783713201413275678) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466523) (lf 1107976778201088038) (lf 1466523) (lf 1466523)) (lf 1990887) (lf 13086818328)) (node (node (lf 1302559) (lf 7895990184446622285868) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 140753058758668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407344877742) (lf 963875879145463872)) (node (node (lf 1044928033423917192) (lf 98961281581108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762974726248130400632900) (lf 135250937036836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227907) (lf 6641602564839673528336))))) (node (node (node (node (node (lf 1106053) (lf 7895981161854204739600) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 7822338320538517733428) (lf 15772000427) (lf 15772000427)) (node (lf 119311307530389) (lf 135251071254566) (lf 119311307530389) (lf 119311307530389)) (lf 3514795)) (node (node (lf 79791760605869320014209030) (lf 1008900880973791256) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103916265447589) (lf 10403020812) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 9002902928456405270596) (lf 1827027) (lf 1827027)) (lf 3359063)) (node (node (lf 1140973577) (lf 8264925058224903012382) (lf 1140973577) (lf 1140973577)) (node (lf 1548349) (lf 891820488761327684) (lf 1548349) (lf 1548349)) (lf 1925283) (lf 123158389325848)) (node (node (lf 855771350710796430) (lf 7822230229749414133804) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126458200121538) (lf 90169483231246) (lf 126458200121538) (lf 126458200121538)) (lf 8389566549) (lf 112155286896707))) (node (node (node (lf 872488965) (lf 7527136352371890192400) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 963875879145504832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 17181474884) (lf 48934106488855) (lf 48934106488855)) (lf 3375385)) (node (node (lf 7453250302387237781643) (lf 1135006070465789976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819308711) (lf 130852286742542) (lf 12819308711) (lf 12819308711)) (node (lf 761941) (lf 130857454731352) (lf 761941) (lf 761941)) (lf 3375481)) (node (node (lf 1220629) (lf 963857187447832606) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 134156391768180) (lf 16980091053) (lf 16980091053)) (lf 16443547813) (lf 783718705078321192)) (node (node (lf 88255274414891845003001860) (lf 7822338316140471222316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053954476615417994) (lf 129757942497294) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 974935) (lf 1008918479804039244))) (node (node (node (lf 13221601413) (lf 9298113855443775946768) (lf 13221601413) (lf 13221601413)) (node (lf 4362461225) (lf 1135019264605519944) (lf 4362461225) (lf 4362461225)) (node (lf 8191327264458147414166) (lf 16510681206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326245)) (node (node (lf 918813498284261508) (lf 117653516173336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 11141341222) (lf 1515577) (lf 1515577)) (lf 6376054863) (lf 3408255)) (node (node (lf 47830836387863) (lf 7527055300772736909352) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441187619047702584) (lf 1062958372837965832) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638249700) (lf 963864889196724268)) (node (node (lf 10847144904496058220550) (lf 7527136368864564609070) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231113) (lf 1071957876316504084) (lf 5302231113) (lf 5302231113)) (lf 2072701) (lf 783705503086870544))) (node (node (node (lf 11208302727) (lf 774711497837576216) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 1135030259721961550) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 1044942876695887908) (lf 6510288969) (lf 6510288969)) (lf 3506497)) (node (node (lf 87420906365067) (lf 8264898036627138740254) (lf 87420906365067) (lf 87420906365067)) (node (lf 1414164371881738282) (lf 882795697320525860) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 140752589668572) (lf 1134996725959720976)) (node (node (lf 48932092846089) (lf 1134999473396187176) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 91268860657676) (lf 1728707) (lf 1728707)) (lf 139104127393965) (lf 918841538447507508)) (node (node (lf 3825541129) (lf 1008901980485697582) (lf 3825541129) (lf 3825541129)) (node (lf 1728595) (lf 129757942562838) (lf 1728595) (lf 1728595)) (lf 25636356158) (lf 7822131135164449013776)))) (node (node (node (node (lf 1597573) (lf 7527055287578597376016) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 954862082686828596) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 15839199288) (lf 121510599237781) (lf 121510599237781)) (lf 3211529)) (node (node (lf 756683911430455428) (lf 918829986595848216) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 134702591025317) (lf 828747552983023628) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 1153040265016705092) (lf 1728715) (lf 1728715)) (lf 3359067)) (node (node (lf 139277) (lf 7822230222052832739358) (lf 139277) (lf 139277)) (node (lf 8389140541) (lf 130855038312516) (lf 8389140541) (lf 8389140541)) (lf 1876069) (lf 774708756708950046)) (node (node (lf 303139) (lf 864785691287486508) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 6125057700878335901710) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104664576181) (lf 116553870278723))) (node (node (node (lf 1409392645) (lf 8265006115321614434320) (lf 1409392645) (lf 1409392645)) (node (lf 3154436111) (lf 7896125303430559924288) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151126) (lf 15973531718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389)) (node (node (lf 5167521805) (lf 963875879145439256) (lf 5167521805) (lf 5167521805)) (node (lf 16577405079) (lf 747682760227078164) (lf 16577405079) (lf 16577405079)) (node (lf 15101305045) (lf 15973843176) (lf 15101305045) (lf 15101305045)) (lf 3506553)) (node (node (lf 3556941829) (lf 7896125284738862252062) (lf 3556941829) (lf 3556941829)) (node (lf 4362592287) (lf 101164197019656) (lf 4362592287) (lf 4362592287)) (lf 7986798631) (lf 864783498371137576)) (node (node (lf 125905692598437) (lf 1135001672419491884) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713566560397) (lf 118757188632596) (lf 112713566560397) (lf 112713566560397)) (lf 7986913369) (lf 123151745400899))) (node (node (node (lf 7231862348606289805445) (lf 756691601501437976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 532527) (lf 138546787237960) (lf 532527) (lf 532527)) (node (lf 48934106603545) (lf 16510713974) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 918828891648401540) (lf 1008922871206674456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639465) (lf 13288824902) (lf 3825639465) (lf 3825639465)) (lf 6375989279) (lf 98966985793588)) (node (node (lf 14429642899) (lf 810740296735686696) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151800) (lf 1044953869933281288) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638249640) (lf 810743601377476654)) (node (node (lf 11745419399) (lf 8265006131814288850990) (lf 11745419399) (lf 11745419399)) (node (lf 6510207049) (lf 129757942546452) (lf 6510207049) (lf 6510207049)) (lf 1711436585662906428) (lf 918813493921251344))) (node (node (node (lf 13355835527) (lf 92363808899096) (lf 13355835527) (lf 13355835527)) (node (lf 1990835) (lf 698134917183275016) (lf 1990835) (lf 1990835)) (node (lf 123159866687700) (lf 140753058955300) (lf 123159866687700) (lf 123159866687700)) (lf 3195205)) (node (node (lf 96217938927759) (lf 774706002158518302) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548443) (lf 130852890828836) (lf 1548443) (lf 1548443)) (lf 827427) (lf 94568939094040)) (node (node (lf 1269907) (lf 1134999473396236328) (lf 1269907) (lf 1269907)) (node (lf 97926681115943859833552900) (lf 118756651761676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1135037413930401964) (lf 1008905283517022260)) (node (node (lf 128104447402121) (lf 9298167915131978907694) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430134419) (lf 107763145932836) (lf 14430134419) (lf 14430134419)) (lf 141304157438144) (lf 756683907067609104)))) (node (node (node (node (lf 1597575) (lf 810727102596153360) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 8265096207105371308084) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206597) (lf 17181376568) (lf 134705007206597) (lf 134705007206597)) (lf 3178765)) (node (node (lf 92368641532038) (lf 1008901980485435416) (lf 92368641532038) (lf 92368641532038)) (node (lf 9002857885867424759972) (lf 130852286726156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 140753461870660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3318163)) (node (node (lf 79724123619464) (lf 864777994706092062) (lf 79724123619464) (lf 79724123619464)) (node (lf 499757) (lf 1098987171132375110) (lf 499757) (lf 499757)) (lf 15906709733) (lf 107212987498526)) (node (node (lf 1351843) (lf 8265006130714777223212) (lf 1351843) (lf 1351843)) (node (lf 4899528713) (lf 1044925283033186318) (lf 4899528713) (lf 4899528713)) (lf 134705544077493) (lf 123151745351747))) (node (node (node (lf 4630683653) (lf 1008885487811231760) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1008911876090347584) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 15839461464) (lf 119311441748167) (lf 119311441748167)) (lf 3522845)) (node (node (lf 81000834017446539126980612) (lf 116553870278680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577454247) (lf 130852286791700) (lf 16577454247) (lf 16577454247)) (lf 16980353237) (lf 3375485)) (node (node (lf 117110136283269) (lf 9298167906335885885470) (lf 117110136283269) (lf 117110136283269)) (node (lf 516127) (lf 15973023752) (lf 516127) (lf 516127)) (lf 15638257863) (lf 1134999476013858856)) (node (node (lf 125905692565637) (lf 9298167914032467279916) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 134150351650836) (lf 130305886822541) (lf 130305886822541)) (lf 206716105818200) (lf 1008922877850550356))) (node (node (node (lf 4764803079) (lf 864777994168942616) (lf 4764803079) (lf 4764803079)) (node (lf 4362444817) (lf 1135024762163740744) (lf 4362444817) (lf 4362444817)) (node (lf 48934106505241) (lf 2097390) (lf 48934106505241) (lf 48934106505241)) (lf 3391797)) (node (node (lf 43433863553039) (lf 6346436652957855711262) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 2056424) (lf 3825541145) (lf 3825541145)) (lf 14967038111) (lf 864780748316999696)) (node (node (lf 14429642887) (lf 9297969753449839362088) (lf 14429642887) (lf 14429642887)) (node (lf 140750441906360) (lf 1108013060809736200) (lf 140750441906360) (lf 140750441906360)) (lf 15906726059) (lf 918829992434565166)) (node (node (lf 2751782949) (lf 963865983540854830) (lf 2751782949) (lf 2751782949)) (node (lf 647185) (lf 1099009160895168532) (lf 647185) (lf 647185)) (lf 139104664527037) (lf 1008885487810838544))) (node (node (node (lf 22541666230281) (lf 1134999473395925016) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864357) (lf 882790748243132424) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 1153030368606601272) (lf 778333) (lf 778333)) (lf 3162439)) (node (node (lf 711647915559436422) (lf 8264916051025648255006) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564827) (lf 891803996086911014) (lf 1564827) (lf 1564827)) (lf 1876163) (lf 105564055535640)) (node (node (lf 156136825651220) (lf 7084333445201925619756) (lf 156136825651220) (lf 156136825651220)) (node (lf 954875284410613892) (lf 17181016076) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407344877742) (lf 918841539252813888)) (node (node (lf 128105521160329) (lf 7896071253637961613364) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933972254741) (lf 15839035428) (lf 48933972254741) (lf 48933972254741)) (lf 3162371) (lf 7895963147455695224848)))) (node (node (node (node (lf 1335443) (lf 7896017190651223769104) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 9298167918430513791028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117540287063797563540) (lf 15839297604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3244303)) (node (node (lf 11476770955) (lf 98961281417240) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 738675560569667598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 129757942956102) (lf 8389402717) (lf 8389402717)) (lf 3514795)) (node (node (lf 1543675923) (lf 8265006123018195828766) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 134155989114996) (lf 12953559213) (lf 12953559213)) (lf 16443613413) (lf 1008913529518686238)) (node (node (lf 1351717) (lf 963864884029227052) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 1153030365788028942) (lf 5973286921) (lf 5973286921)) (lf 1103514964915290292) (lf 112155421147203))) (node (node (node (lf 11074084997) (lf 954842291477528592) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 9298122889031309770816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 17181638744) (lf 119311441649815) (lf 119311441649815)) (lf 3490079)) (node (node (lf 112709673787525) (lf 112155421147160) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974287270038) (lf 828747553654112278) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 6510338135) (lf 3506557)) (node (node (lf 954862087049461892) (lf 8264916056523206393896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564847) (lf 1062957273326321672) (lf 1564847) (lf 1564847)) (lf 16040911015) (lf 94568939323436)) (node (node (lf 8412526037914533249156) (lf 7896017207143898185774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062970472097464460) (lf 1062939681945321492) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 206715971371064) (lf 1135030264486920288))) (node (node (node (lf 2617434119) (lf 954849988058529816) (lf 2617434119) (lf 2617434119)) (node (lf 532521) (lf 1008918473160114252) (lf 532521) (lf 532521)) (node (lf 53332287332377) (lf 7305658340891777351716) (lf 53332287332377) (lf 53332287332377)) (lf 3391803)) (node (node (lf 43433863667727) (lf 756691603649003550) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288703145) (lf 2097307) (lf 106115288703145) (lf 106115288703145)) (lf 141302345474265) (lf 107212048023568)) (node (node (lf 31337759301641) (lf 9298023796645367906344) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 78074720927756) (lf 680003) (lf 680003)) (lf 130307900154029) (lf 1008913530592428078)) (node (node (lf 31338833174537) (lf 7896125293534955274286) (lf 31338833174537) (lf 31338833174537)) (node (lf 630801) (lf 101165136543766) (lf 630801) (lf 630801)) (lf 9445872513899808129212) (lf 7084261372214724771856))) (node (node (node (lf 79790579942186610048679940) (lf 94562832187416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 93091568025198314593337380) (lf 140754333794312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827037) (lf 1099009163311087672) (lf 1827037) (lf 1827037)) (lf 3342663)) (node (node (lf 783713206178758790) (lf 7527055295275178770462) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056371) (lf 882806692436803640) (lf 2056371) (lf 2056371)) (lf 1892547) (lf 112155286855704)) (node (node (lf 1288081172555022350) (lf 8264925065921484406828) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 47834058006599) (lf 81373390077966) (lf 47834058006599) (lf 47834058006599)) (lf 16577896691) (lf 1008911880586788928)) (node (node (lf 1044936279962468488) (lf 954862082686779444) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102762089264516544363790356) (lf 17181212708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3260675) (lf 7084324422609508073488))))) (node (node (node (node (node (lf 1138821) (lf 8264916043329066860560) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 7896125296833490157620) (lf 11745452171) (lf 11745452171)) (node (lf 134704470319301) (lf 17181229094) (lf 134704470319301) (lf 134704470319301)) (lf 3547567)) (node (node (lf 79791760605869320014209028) (lf 1135001672419213336) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 103916265447573) (lf 16845471756) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827019) (lf 1153030369411907652) (lf 1827019) (lf 1827019)) (lf 3408215)) (node (node (lf 1140973577) (lf 810734799177547806) (lf 1140973577) (lf 1140973577)) (node (lf 4362575925) (lf 127556503429188) (lf 4362575925) (lf 4362575925)) (lf 1990851) (lf 138549404860440)) (node (node (lf 999903581552459926) (lf 7896017206044386557996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117661100425350) (lf 15570419726) (lf 117661100425350) (lf 117661100425350)) (lf 8389566517) (lf 112163272884296))) (node (node (node (lf 1409359877) (lf 864770298527350800) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763625100) (lf 1008911876090298432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426780905495) (lf 118760544075846) (lf 65426780905495) (lf 65426780905495)) (lf 3408153)) (node (node (lf 1155085) (lf 105557948629016) (lf 1155085) (lf 1155085)) (node (lf 16577454265) (lf 138004682358798) (lf 16577454265) (lf 16577454265)) (node (lf 8389369933) (lf 140753059381336) (lf 8389369933) (lf 8389369933)) (lf 3408249)) (node (node (lf 5704425491) (lf 1008893184392626206) (lf 5704425491) (lf 5704425491)) (node (lf 1135012671898681516) (lf 76974940848136) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15369543845) (lf 810740295393411107)) (node (node (lf 88255274414894044026257412) (lf 9298077842039919706156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 140753058775054) (lf 1679437) (lf 1679437)) (lf 16577880279) (lf 116559171977294))) (node (node (node (lf 11074183301) (lf 8265105194513416765456) (lf 11074183301) (lf 11074183301)) (node (lf 3154452497) (lf 116553870327880) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571222) (lf 2097384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 7527046280383705464964) (lf 123151745400856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737953542169) (lf 12349300792) (lf 35737953542169) (lf 35737953542169)) (lf 778327) (lf 3441023)) (node (node (lf 10256777027746147745798) (lf 783718699374067752) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 141300197744825) (lf 1071965572092706824) (lf 141300197744825) (lf 141300197744825)) (lf 128108541542568) (lf 1008900885470511148)) (node (node (lf 11745435815) (lf 864786791201767470) (lf 11745435815) (lf 11745435815)) (node (lf 6510207053) (lf 9002839851673342902292) (lf 6510207053) (lf 6510207053)) (lf 208915598835772) (lf 810727101253746704))) (node (node (node (lf 13355786375) (lf 783718697226534936) (lf 13355786375) (lf 13355786375)) (node (lf 1482931) (lf 8265105231896812109908) (lf 1482931) (lf 1482931)) (node (lf 6510288921) (lf 7969885242734605287460) (lf 6510288921) (lf 6510288921)) (lf 3522881)) (node (node (lf 96216999387275) (lf 9297915704756752678942) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564861) (lf 891802896575283236) (lf 1564861) (lf 1564861)) (lf 140752589668568) (lf 1134986279256612880)) (node (node (lf 10330573028832560988180) (lf 8265060171711282511912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926090784102505085681668) (lf 101164465455116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1135037413930598604) (lf 954862087988478004)) (node (node (lf 92919941079177) (lf 1135002771931119662) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839167571) (lf 140753058840598) (lf 5839167571) (lf 5839167571)) (lf 141304224555201) (lf 7895918111459421437968)))) (node (node (node (node (lf 1138823) (lf 783705505234534416) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 963869282075787316) (lf 3020201997) (lf 3020201997)) (node (lf 134704738771141) (lf 15973417016) (lf 134704738771141) (lf 134704738771141)) (lf 3227913)) (node (node (lf 79174032212100) (lf 95662746484760) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702859460757) (lf 882790748511567884) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728667) (lf 129757942939716) (lf 1728667) (lf 1728667)) (lf 3391835)) (node (node (lf 139273) (lf 7896017198347805163550) (lf 139273) (lf 139273)) (node (lf 4094074925) (lf 127556637646918) (lf 4094074925) (lf 4094074925)) (lf 7852564549) (lf 810737553727979550)) (node (node (lf 319523) (lf 7527136367765052981292) (lf 319523) (lf 319523)) (node (lf 4899528773) (lf 6789140487533087719438) (lf 4899528773) (lf 4899528773)) (lf 139104664461525) (lf 116561319460936))) (node (node (node (lf 2483134469) (lf 918813493921644560) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 8265060184905422045248) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511405016791359471638) (lf 135253218738246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391773)) (node (node (lf 3020005381) (lf 1008911876090232856) (lf 3020005381) (lf 3020005381)) (node (lf 12013854871) (lf 828747553519894548) (lf 12013854871) (lf 12013854871)) (node (lf 15101305037) (lf 17181802728) (lf 15101305037) (lf 15101305037)) (lf 3539321)) (node (node (lf 5704687637) (lf 8265060166213724373022) (lf 5704687637) (lf 5704687637)) (node (lf 532543) (lf 107761266884616) (lf 532543) (lf 532543)) (lf 6912794663) (lf 918841537642201128)) (node (node (lf 99517145063557) (lf 9298113870836938735660) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871693) (lf 15570468884) (lf 130305886871693) (lf 130305886871693)) (lf 7986913337) (lf 138549404860494))) (node (node (node (lf 1006706695) (lf 774706000279355416) (lf 1006706695) (lf 1006706695)) (node (lf 385041) (lf 1008922871206674504) (lf 385041) (lf 385041)) (node (lf 6510288983) (lf 2097388) (lf 6510288983) (lf 6510288983)) (lf 3309863)) (node (node (lf 1171471) (lf 1008923970718318616) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 14496784472) (lf 3825639449) (lf 3825639449)) (lf 778271) (lf 756694357259911184)) (node (node (lf 10671546503) (lf 7527082322370501181480) (lf 10671546503) (lf 10671546503)) (node (lf 1153027620231151800) (lf 1071975467697504264) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638233256) (lf 864786796906020910)) (node (node (lf 15503581351) (lf 9298023799943902789678) (lf 15503581351) (lf 15503581351)) (node (lf 647241) (lf 1099005862360285204) (lf 647241) (lf 647241)) (lf 141304224719085) (lf 79170071887888))) (node (node (node (lf 13355901063) (lf 918826688060915736) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 10402988040) (lf 1482805) (lf 1482805)) (node (lf 14564376788) (lf 1153022670817132582) (lf 14564376788) (lf 14564376788)) (lf 3227973)) (node (node (lf 96217938911371) (lf 7527046288075924013086) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056381) (lf 1107975678689460260) (lf 2056381) (lf 2056381)) (lf 1892581) (lf 95660598911000)) (node (node (lf 1269899) (lf 8265105207707556298792) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 15838838796) (lf 125908377247941) (lf 125908377247941)) (lf 1135037413527748780) (lf 1008913530995081268)) (node (node (lf 101716168319113) (lf 864790089333997620) (lf 101716168319113) (lf 101716168319113)) (node (lf 8929188018558074372242) (lf 108862657576996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304157438144) (lf 7527028265980833103888)))) (node (node (node (node (lf 1204363) (lf 7527082309176361648144) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 9298113875234985246772) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330671253) (lf 108864805060676) (lf 121510330671253) (lf 121510330671253)) (lf 3195149)) (node (node (lf 92368641532036) (lf 1135002771930857496) (lf 92368641532036) (lf 92368641532036)) (node (lf 9002857885867424759956) (lf 698139315632504846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 1044953874094030918) (lf 1810525) (lf 1810525)) (lf 3375457)) (node (node (lf 9731948684) (lf 864777995108745246) (lf 9731948684) (lf 9731948684)) (node (lf 8389107757) (lf 127557845606488) (lf 8389107757) (lf 8389107757)) (lf 16443580645) (lf 86866653634590)) (node (node (lf 1368227) (lf 918828887084433452) (lf 1368227) (lf 1368227)) (node (lf 5973286981) (lf 1071946880797409294) (lf 5973286981) (lf 5973286981)) (lf 1135041812513980628) (lf 123158389325896))) (node (node (node (lf 4630814725) (lf 1134986279256653840) (lf 4630814725) (lf 4630814725)) (node (lf 1071952929991475342) (lf 1135012667535769664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748119) (lf 15973679192) (lf 119311441748119) (lf 119311441748119)) (lf 3359007)) (node (node (lf 95117487743115) (lf 117653516124184) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577257623) (lf 10403102742) (lf 16577257623) (lf 16577257623)) (lf 16980353229) (lf 3391869)) (node (node (lf 98966046916740) (lf 6420241649148895789096) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581247) (lf 135249057988616) (lf 1581247) (lf 1581247)) (lf 15638257831) (lf 783720904101576748)) (node (node (lf 6641602578041397330052) (lf 810743595270570030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062970472097464516) (lf 135249863294996) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 206716105818168) (lf 1135023665269669972))) (node (node (node (lf 1543626759) (lf 86866250678296) (lf 1543626759) (lf 1543626759)) (node (lf 532525) (lf 1135030259721961544) (lf 532525) (lf 532525)) (node (lf 5973401625) (lf 135256305746036) (lf 5973401625) (lf 5973401625)) (lf 3424565)) (node (node (lf 25840603750411) (lf 6420223629252828135454) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953526453) (lf 1933467) (lf 12953526453) (lf 12953526453)) (lf 1843297) (lf 107212047974416)) (node (node (lf 963857191810515078) (lf 864783492264230952) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 565315) (lf 140753058725896) (lf 565315) (lf 565315)) (lf 16040943819) (lf 95668451000366)) (node (node (lf 22542605918217) (lf 1008901980485648430) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510190665) (lf 1153055654958497812) (lf 6510190665) (lf 6510190665)) (lf 9445872513900345131228) (lf 1134986279256260624))) (node (node (node (lf 40133852274697) (lf 783720896249823256) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864341) (lf 127553751810056) (lf 64325255864341) (lf 64325255864341)) (node (lf 761939) (lf 130857454469176) (lf 761939) (lf 761939)) (lf 3211591)) (node (node (lf 783705509597364358) (lf 9297933719155262193694) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056383) (lf 127554490163238) (lf 2056383) (lf 2056383)) (lf 1876131) (lf 4832124952)) (node (node (lf 156136825651212) (lf 7527055302971760164908) (lf 156136825651212) (lf 156136825651212)) (node (lf 1026932878448541828) (lf 7305649320498383061004) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040935598) (lf 105558351306816)) (node (node (lf 828755251310133384) (lf 8265006135112823734324) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327403610133) (lf 15973253156) (lf 64327403610133) (lf 64327403610133)) (lf 3195139) (lf 8264898028930557345808)))) (node (node (node (node (lf 1597587) (lf 8264952072126085890064) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674276) (lf 918839882200711232) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406036) (lf 15973515332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277077)) (node (node (lf 13624254603) (lf 954862082686615576) (lf 13624254603) (lf 13624254603)) (node (lf 12416606375) (lf 828747553117241358) (lf 12416606375) (lf 12416606375)) (node (lf 794717) (lf 140753059233862) (lf 794717) (lf 794717)) (lf 3539297)) (node (node (lf 10134659219) (lf 918821190503039006) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 17181769883) (lf 16980123837) (lf 16980123837)) (lf 15906676933) (lf 1134996726899245086)) (node (node (lf 29140078370853) (lf 1008900880974020652) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 1044953870335934478) (lf 5302231115) (lf 5302231115)) (lf 9298262528114529304756) (lf 112163272900684))) (node (node (node (lf 13221568645) (lf 963849490866487312) (lf 13221568645) (lf 13221568645)) (node (lf 4362461229) (lf 9298167925027583557696) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415255) (lf 1933544) (lf 135804250415255) (lf 135804250415255)) (lf 3178789)) (node (node (lf 112711552868493) (lf 1008918473160097816) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107986675349635222) (lf 891797948437413910) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6510338127) (lf 3539325)) (node (node (lf 954862087049461892) (lf 9297933724652820332584) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564831) (lf 9002893888271801679880) (lf 1564831) (lf 1564831)) (lf 16577781959) (lf 107213927022636)) (node (node (lf 8412526040113556504708) (lf 8264952088618760306734) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 1044926382947483668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072827) (lf 711647907975200784))) (node (node (node (lf 4765048839) (lf 963857187447488536) (lf 4765048839) (lf 4765048839)) (node (lf 335889) (lf 1135019264605536332) (lf 335889) (lf 335889)) (node (lf 5973385289) (lf 1044936279626022948) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 81604190059559036492267526) (lf 756691604051656734) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105565532881064) (lf 2097403) (lf 105565532881064) (lf 105565532881064)) (lf 1153045214564942040) (lf 963849490866135056)) (node (node (lf 31337759285257) (lf 918826688061177896) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1152999579327774732) (lf 1614019) (lf 1614019)) (lf 139104127590605) (lf 1135002774548742190)) (node (node (lf 3825541157) (lf 8265060175009817395246) (lf 3825541157) (lf 3825541157)) (node (lf 794697) (lf 135249997512726) (lf 794697) (lf 794697)) (lf 9335178535360133824700) (lf 711647910793822224))) (node (node (node (lf 79791760533807327459983364) (lf 918828887084204056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 93091568025198314593337364) (lf 698136016963354636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 140753461772344) (lf 1810643) (lf 1810643)) (lf 3375445)) (node (node (lf 1187857) (lf 783713201815928862) (lf 1187857) (lf 1187857)) (node (lf 1400987) (lf 891813891691561016) (lf 1400987) (lf 1400987)) (lf 1892515) (lf 5235040280)) (node (node (lf 1288081174635470870) (lf 810742495758942252) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 56630687899719) (lf 6051198666989325418510) (lf 56630687899719) (lf 56630687899719)) (lf 16443662515) (lf 1008913531800387648)) (node (node (lf 1044936279962452104) (lf 963869282075738164) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102762974726248130400632852) (lf 101166210285606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935) (lf 774698305577123856))))))
set_option maxRecDepth 524288 in
private def p20516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7c1b94d5586be355267cc4b719f1382602d805f1719110e17c82f30575089e1f484428443088417582269c0f14ec6a74e058aa2159a1d9c51f0765380e269847099cb0cf467246518cbe1942700c3a3077937fe14f83029bfb142427f85aa9bf714e42d54df9807e0b026dac33f0309105e29f8db48813105c204436b86ae0daa0e2c18f038937de19183028d231044237468988f61a2435586908a8315042d54df5809203321c5c06f071537ce20284948d4301743504df18966107a6f7c53507130d8403383888c371ac430d4ded881e11ba6f5c5191ba310446e8465b8d86196c1724de98a6a36ca042c5150109379e13b87c686f30d7c1bc46798702038430e86789bcb14cc2a34de385f208ca6f0c33705720ba41a543b386be0eca6efc11d028d0e2e29a838a9bbb13f427f80209bb70a841814dd9845203da6e4cdc90cf50ece02283b506ed0ad61d983ad09290ac62bf8302810f0ac415a8302810b15442b54001810a00040434dd786ae00ac1b54dd58a6215d26e8c35f1ba1140628085669b0b0824181466d9b0a19b2296c18f0a5a07126e9c57d0b55374602483789b9f063c29781c49b9b0d7c28c83789b97001400a8523081e0de26e4c6950c9d371e24383b6887310e421b84949b8b15a4280c5010b2d01c60388d4a9b87148c2078d7a99af0d7c66b44278a56109c1c146118d2a1842160c06301250afe15f82f10581370628b854a8d47192c30ec6a30c3936fe0028156870b0d841c246a1831e04740ad81c5028e1934311c6a10c450a76036838885330a7417482989b7b178c6ddccc302fd36e62568db789a213826dac43b070936ce28c85449133065402181b68b430b5416888988b37047c09b456f8b4213cc2cd456d8ade13c42b64db18bd6139a6d7c527037d102620484949b5b15442b94dab8136030a6d4c33d0571369e08f81569b4b13bc27885729b47026c07940c78136031a6d0c5bf0bd913a62b285e8844b03dc101809b0449139e274847d09cd367e26984e09b3b026c0624d9b8332080c010467580aa19d26ccccbd026d365e19c834a9b2b14bc1c0c3590701364e1ac805f0705364613383029b1f065c29e850a87df191c3054121824210dc1f74d8d822e02526c5cd8b1042161440d4d8b8b0e16244224d89880235ea6c3c0810c8319046c2c6b30c19194e35186528ceb0d641c080810cea1ac43054d838022005c07a4d81840208ca6bfc31d154d35f61fd86bb0d031aac3404d7b86be00fc1bc4d798a62151a35bc18d0ce2069a300c6b70c021a6426c46a98d7616e4301c6030d510da61ab83689aef1ac433a4d75980207545f941a3831a068a6b9c063011d171e18985c69ae314c42a24d6f84020c0a6b6c201014203ca6b5c5930bb5033608f81388193032400380cc9ad30cc406e81809acf16942f04665862e172a2eec69b0d3a19920c3c16b030d0d5669a863a828312dc2ee413b827600240a04353832a00f4292828d03de06f204bc35505ce0d4a04ac097000a02522fcc04906e917de00185f90bed0e36037838c9acb1794314c6c10d2d11063558628871b0d84220853f0719358e28c83729ac3146c0f4854887170d841c54415882611b2203c407082a12526afc26d0605357613382ba9ab7005c0ab438786c20e1a6acc35f032a012c0104d5787d21252553c20104392a965538aa509293556293804b06ed354e3598640870f10f41c346458a6a353a1c5c43d071504f60238291027917fe2ff8644814b05bc0524d5186c20e1a6a7c3610711150e29d85430469352e1b08d4a9a9306ac01046379a9218da6a6c5510ae1352e2a183889a931b0c34b4d47840208e26a2c4b30839350e1b0838c9a830d842a1838c8c331a8c30c461f8d42187a69fc5bf0bb934f6359866c8d0b1b0c3424d3b8c5e1a6269ccccf0d3134de34286c30d691a2e34e868a9a6b180c34446718ce21a543214d33896e0efa698c31d1a0134be32b86ab0c6134b60b5816f01e934ae130824d101534a62c383130b91349e2a885689a4b14e42b84d23840208d2690c5330a89153e60585b3186515362a684ef0a9d347e27d85010ae1347627784f10ae109f6132827c9a37132c2f24d198c0a1af268bc31d1a2b0b6c1a54d13906e097c4b24d118a621532687c31519cd343636086b49a171b14684cccf19e9341e26585e09a0b0c741a54cf5862233d211ec2f90479340e0cc819b060533fe67f83449a0308041114cff8c66179267ec3a3092933ee175823499f316fc19285650bbd33de2d68c3299eb12ac2c385c899e7337c1a24cf18cc618be35c862e99df06a4190821c8cab1ae432a4ced86c60d9424a4ceb87ce10b2674c1750b9204942c1841e99cf12ac2e54ce584ce0804190830299c712ac0ba4ce184ae09843ff4cdf999e198a66ec2d30592226a304c6090d0a10b266dc4ab0b91336628b854499af148c1bc46678c7e191e35886468af3037466345778aee13e42bc40fb81a6331a07cc0f9001e03ea303c6070ccd335626785e499a7047c010418982d60622668c3e9083d333e35c86b6999b0604665c66119931b0c31b4cc7899a0cd42f28cc58302330e364863d8d3a18f2360c6c30d8133061a58cbf85d20aea65ec2dd19770c6c1a54cb98642087a319c6c10d861982302c6050c6532de24f830b02e932d6261832d02fd) (ReplayFast.packedGroup 6 0x2fc2b28c5c8a3f147c1bc4e6d8b46050c15f4e6b839a03ac11946838c6a1a0a357c6070d5d39a62d285e29ccf0c646734e6583520a52731c31d1c7d39861f484449cbf160c14b4c5d98ba0ef272ec4a70632172a72dc5850b0e27f272cc06101f938ce08b811b043a01840f78e329caf02fc1114e5586660cd447d4e53863e38fa71cc3411c71394619a8cc50bc5393e29f83849c9b04bc5eb4e4b825205d2724c12502e9391e25185850b9139162c28cda9c8734342e44e418c061b1a32ec65d0d9138fe19c83509c7b0ce411c44038806125271dc485083538de2688e369c7303b434d4e3788d6138a71ac0ed047138ce01e80929c631a2c3644e2f8a4a06e2716c6bb0c0616f2189c3131a5204a435e860502e938ae1d284948c4f18bc3134cbb866e0b5c65d4e29808e06da713c3350306178c712c1430b460af2711c1c70465388616d854c9c3f146c0dc4e1d80de35425edc51317b5386e3e787c501ba1efa70cc51b1c2f00f40dd4e15809e041403e4cd380d2334a6fbc59d0b2e099c6fb4d8797b6042c6c3413d882604f2701c06d1c0d258608d87ee83a30fe44b0406b80d607420e2c6470389149e2938e028517011c1454e1389aa0622708c04506e9380e02583789be710442fc40c78a260da40d183a7041a031a5bbc04916ed0a2e0f8851b051606f26e4c2751b91379e03786449bb3144c1b44dc98a22069230fc5130c3d36d613382bc9b1b14d414e4d6b81020fbc0e14d6783a615325fcc5370a952fbe03280928beb17d430a80b48d430ea44af405980b2199c350440d80c2044404d840c97c70184088808e97b700bc10781a2806b00d413981a4973301740e24b958a4a06f25c9c0bf07752e4619c8cbc971f12142704b8d8a4e06f2240c31d06960bcc11143c1807a06da1ddc3bb09020f02206c52f00be191c6ec81c283a308c40e84213881a37ca04ec2130aaa02725c2c33706992e0e26c85fd0d312dfe13382928d630824285437b88320dea334c4f90acd027604e820a8c3714c432840df8c36037a328c5150a8d175e25885d68c3b016435845fb895e0eda081cb850ca201942fd81030c3a19445f180651a8219a45f741238266048a328cb850ca2040c30e8bdb0cd30f0c33488b292c3143c1b546518ca21a345f746699492051433489208ca32e14081861d17c619446ba866912c11946574861d1b92074c328496190da25840a288dc8d4308b40e1461d8c3a1a845c680651a822e445ca803f0d6707b404946a18c3a2e542a681030c3a2e0c3598b950d1a2e446f58b7f1b862e645c9852f03a607d45c7829902b609dc350837d113917ee0f6809300723632070c5fb01c1187630e854d17e52fc601f8ba98a320dda30ec10315d22fcc359810917e22f6c0fa861d1b8637ac14c8beb17522fe40ad8de681c704240714c6986760612632c5331ba51ace57486b297db13ac1b4461d97de0e3c5f645fb8c3a17ea631c41d091a0ee262ec48709c12e5e04c85f696ef106466b4ae980ce3542346c0670d191ae65738ae90929192e17c82c28207319401c81031b19187e1d483688207018c632800902ae05ec5cb868d0072074c0f681031ace2e4c5bb8c5d0212192a081cb9703da319404581d300c6187c34680390206318c6da8b8c82072e4c5bb81030d71187e0318b970d1a319401f80090c3e055c19f8e030311192e04c8059045a192a5c8cb93071e2e425cbcd6b172e2e141e18c68972f018c632800902ae0cfc01f8039172e062423e8487077229045f683a916c537261e18bee972f018c5cb4db5821220c26b5c0631aa12e5e6a88b9718d1359e1e18b8498cf113c23388b68d4714ec6a140e380b208b40e186a301c531960318d5117e60b045f8808e98c736546e48dce97e32e145f7811707862fc41c78bed07662fd2630c5150a89192e32580de97e3074c0f68650972f0e3c6324651970a2fbc5f4805b0a5e08b43288d948d87147c1bb46b9972631745bb822d00b20264070864b8c3a192c0c746b397e20e4c5f746b19c1e14bc11686508d5734746b8469d9a3e37ea34dc4d303111a5668e85448d2714c46a6468f87862e5a328c67d0ca2070a0e8c53d03a1187e30f8c67071e318a30fc39707263182001c61f00051a3629a8d428cd305ac6da454f8a9e310a213c359084d0db62df8d6a834f131c6b3418d831a069a0d0c18d034106960c681a486cf0d5c1b341c186ae0db20c7c18f03810e0e1ac83828387063c0e146358cd218d232ec69d0cb9197e34e869a8c571a7431546138cbe184a33dc6950cf5195e35586568bfb1ae42fe42e58d720b9223dc6c308f5185e35986168beb1ac42fa447b8d1a11ea32ec69308f517f6347847a85cb197417240038bfa000a2fdc5fb000517d62fa80029b8b173c28e8dc49c1f14bc02f83c30701383629d83849b7311ac6dc4dcf80be373a14ec361053936be0ca8dae82430d940904d9580be36520a0c5bf028135a62668d688bf30d7c2fc4e0b867234121c3c06f070d358e1af8d629ac314dc6b0412382da048a2c0c5c10b01082e0cc820a83a3065c0e843a586c60e920dfc195037d06f60ca81bc837306540dc41bb832a06ea1bac35f06e90dee1af837a8bb716fc2ed45d98b7e17622ebc5bf0bad06de0ca81b6830b05ac0c245df8b7e177a66dc31919b50dde1af837686e7)) (q (ReplayFast.packedGroup 6 0xea453a8d59043a021453d400195ae3b3c2fb80010d2629ea000cad71d9e17dc28a8001072a35c458940019d9e17dc0008ad70a2a35c454a40019d9e17dc56b849305fe0bb42418025024e067430f821d00020ee40428b0c800302a409381e105da0bfc0ce821d1272265c1af82ed05fe067410e810f02da05bc000802102361b42000c2ed05fe067410e81e1004a043c767804906e21ffc4cd811503a22ac4095812f000219040d041d183c200940b7816b00aa361c04084eb0c1a354c0d080fd1a5a04bc0e38aac824f3b3c2fb8ad7024e14542764127815200940878ad71d9e17dc28a849302da120c0b78d590772049c0e881d303d207c457a8aff00a60204306860f0c2e194c2ff826283a3257c0ed8bf915e9049e0b7816d1ab202a4012810f1d9e17dc02a81270cee19f469e86170c2617fc040807f03a6076c0f281d106ce0fc40958ecd0475074658681d1154108ee3368aad00d62a5a093c0550926120c0b7816d1ab20ee40548025021e3b3c2fb8ad7024e0794040860d0c1e185c32985ff0476098e0f4819502da05bc21385510a6202142ba81ab035208a401087650592098a11dc49309060ee456b8ecf0bee14543f781151d8e151a0e8c06b15e5049e02a816f02da3564012812703a20e0c11d852b1b2a0e045f68af28a570f0c30d842789260bfc24582f50906123c0b7816b046a2a921c1c28b00aa19cc309808100fe076c213816d02d62ab40ac8abb055a055c57d84230a560e0a213c127047714545fc41d180aa00940e881db15e2109c306807f0f0619bc30c823a8f0705bc0b68d5915fa05ac1b4836709d60fc41c18ecd08462abc0ab81591579109e30b823b8bfe2a7c0358b0283a305bc0b68d5915fa0654040893b0e5e18340108d3d008e06c41b38aaf025e253a093c05503a607a40f88af11c1e14bc6968a9e8153009456b8ecf0bee1454249816d090605bc106820f0f0618343058d3d1aee049c11d8d59077202140e881f115fe015405441d182de05b46ac8b0d0cda2c0c0e88eb7164908ee249848b0906123c35c8ae300aa08ec15482ab1572109c577423b80aa29c411d41278f061834107802515ae3b3c2fb851512c2049c05484ed9ae22bb211dcae11c1e14bc6968a9c81530d6469e820d004a124c0b6848302de35641dc8085161a0da4276850f164a08ec0548ab4824f34f4107820d02da05bc5738d59160a0d5c1b484ed0a1e2c5411d8ab1015302a4093496183ca043c76785f7092605b4241816f00aa014c57a8ae71ab207a41dc89608f07083c106810f1d9e17dc3c1805500a6014457a8ae7157e07a46b582a9008e2bfc55881e502be00023c1c025021e094c040466d95da2c0c1458ab48bef124c0b6848302de2a4c53b8b0f004a043c1ca835900aa3b64336820f15d606546ac83b9160e1e0c3c380a90042011c55981270c1a020403f81db03ca056457b8ac11601049e69e85f7024e0d9a336ca9314ee2c3c0878ed900aa0e54012849302da120c0b78edb15d606546ac83b9160e265c3c38021008e06c455989f9025204bc03f866d06cd3b6e76c8055072a00940b7816b03c202046c38b1b0c1a13ac30b85ff154634b407e823115ed3b6602a8395004a05b40b783a9160e356457581e11b0e13ac1e486749d9f1914569461f8732187c7674ed7877215aa30fc6710c3d3b5610789969da707945804ac185522b02761c2351d852a3e012802b151d152629b81eb0a913b46014802515113b3e0f08bda8477011c11d438380aa0e0a766c16d008e04e2765c5511b1d3b260d8821c82cb07740b280829bbb05b40b78ddc9d8f0bfc17a816f02d614c429b823501f9370608683a9100126963ff80ad132d01f6028815900f917fe04c8101016906360fa854c8047269401e802310fe04a409581c10ce617fc0c68aea934b00fc01e803b134a14c47638dc0934b0bb424182fb091e0a6c2108981025e2692763c03b007a0bb417d81f510fe0a4c09489809d8b14c46d94ddf80a205646ef4aa581fa2a9257ccec5045a2be2762c4930916120c2478aa49d8705bc0b580fc9ad705b40b78ec29a5b05bc0b580fd1a5a08a407f8d6a9d8706ec0ca84f500413aee27e8eba9d8313fc282857094e70cb41a24a7194e207540f08a7294e32b840ed8a709d7f2bac0ea8af69d7b13fc27b85449d77140c2b84eb9828a05f21b6c4b506460db275bc28d03713ad60598176852306640cb823282a3127c725414b82960544010423b852208ea759c33f09aa054c0c34eb1867e053c0c246378c6e1362757c315015605da756c08902313a4e19a8e92847714940df423784760bcc11b4e79899239e2755c1c7088608d2754c5a51d113a9e2c3858914a13a662588e989d4b0f4c4184ea3863e34fa750c31f1d3f179c1a84d41871a350415d4cd5866a335274ec33119a93a6e187819f059a0a0272fc1251cbd3a662f38d3e894f129c2e54e97863638fa354c5a50d52336a74ac5b91c82178a749ccc303053a4629081b89c6f12b471b4e8f838e08d2746c1b90a4a14842ef4e8b8d82346a332c4a70cc90b8e171827e9d130f9c225842c9d0f11bc742c4d109c93a0e1978e69898e39a2740c5a51cff0cbc2f14e7d8d7e391273dc65f0d5939e619a8e689cef12bc2704e71817639c273ac4cd066a1792739c1a9052539c605b80209cdf) (q (ReplayFast.packedGroup 6 0x29fe077802083770a5414b804703751d1e3a387490a1529ee2c1829a84170e841d1820a8d63340c358830294ef010c6d54a759ada368c6774a7181a20602536c3031a060814285493b864224ea4cdc3b112cd265e0c3818900d203da4b0c25b049625224a7c0a10415251e0698945899a06024a1cadd19c924ee10f893985060c0a49bc60706891ffe26481808ff3198c31783b08f8f0cfc18143b7891a0eda3c1c4ab1d5d1dd668784ab1a323aba3b2c201043d07860f08d86831f014c0c7416580a605923a8c4b11cdd1cf619985e484f3144413c472f81d63ab235cc4c91d7101f6013807c8d43133c728468f8622392a33ec3211cc919e62328c668c530c543144619899e1862275c31909d519de01b8dd88ceb149475b467380c6369a20bc361082d19c619d869a837f14840df437b8a460dea337c31f1d3119b60f98e188ca7012c6d74641866a332436084cf0c3205fc2d18143088d18a62548eb48c3f127c188846709b234ec0a8461b9aaa0ecc10e4619866a178a30bc319095618bc66781751cbe336a251c4a302560c640ba4613838e36a2307c4a51d5d0ec625483b08bff130426c45f78d2e13622c0c4bd0af7127c26c4003813200b40014575899205140bf452b89b218a42f1451d867a388a280c2f905d206a410f44ed861a391a275c4ab02ed122e2b28140876302b40bb41bf808608640df43ab87560ec424a44838a3a3b2a213c33f030d0dee024837a87df00fc049436b806e144c1b543838a3a140213cc27903490e0603480fc86cf02fc2b3428b806e144c0d141df95ae2b4c3498ad883b3159c0608568806b144c01a41d1825e04ac3e341058a6a3182040c105010102a61148dac80ff2b5c6b380a900fe2c6a054c0a914dd01fe2a88d6703a60bec247807f1da60784575852103a2000400a80051b1e06f414682ab0b0107460218521043206ea054c1d9158a01940ef81d30002074405441d983be076456342638072024a0e8c21903a107961318b0e83bf077c00280390001008e0b6816f0045077e0ef81d303ca01942a68ebe83cb074c04941df83a614840dd821903a60bfc1768e33012906860e98094831f076c116815d1c2a0fbc0c741318082030a048c0390121049e0eb8080822b133c0c0410199960d1203fc1db15ed000e001813080d70004542810102162a640308a6e806300dc289806b17b5008e27a84f7004100062498483000201fc0cb828b07720bfc0b682ed02de2a1401181d303da079c10e803106c200840458b0715d6083c6e04031960e2bac58783a90062083c28981a3071e01ae338836880472b5c03f8493090600040cb828b0772045430d806b150a0bfc0b682ed02de2c1c1d4812706c2008401e803b043a2bac559820f0a26008a093caa305162c1c587838f0786290208ac1151526000403f81a103ce049c249800100fe120c0cb828b077204540d082ed05fe079c10e8d4b03bd0686000807f032e0a2c56b816d02de0684290803d037a008465d81e515960ea454241e58926120c1dc872f04ba1dd20d0c00100fe04540d0819705160bfc176821d1a96124c24183b903bf2a5458683a9132e0e3c58741a1841a06840e8c03d1ad506865498127841e2bb208ac07f0a6e00040f6865115ad02a656181df158d01fe03f812700fe04547018acc80ff0bfc56b82f5046601fc57c80a9154608b457b40a98aa2375203fc1d105ea0bfc119811505da02a410e807f09fe1cdc1078d4f15cd01fe0e8810d05ea0bfc119811505da02a410e800102da05bc03f802103423afc0f2820f15d507963fc808b126d0686249848b0906123c0d0864503c90a2e0b6816f06be00fc01041e595ea075435c41d185ea0bfc1198115015200045488a8b14fe2a240ea8109045a06846ee8d4e8343124c241803f07720684406880f078a202a0d0c08b128e250c1e28944822b02a400082ff02da0bd40b78115034208cc0e88a8b14fe2a240ea8109078608b44a38757101e022c01041d185ea0bfc0d082330926045417680a9043a000424181e505160ee40e883a91daa04345708e09153a14bc1e18099045a19e2145c2f505fe08cc0f2816d02de00fc6ee80210a0a1d442bd8af883cb05b40b7838f03a200fc6ee80210a0a15d457c87370eae083c34741d195ca2a84579820f078608b44bc41a1822a0bb417f80a9043a000456b849309062a140d081d107720794131c38f160d079675f810d03ca08ec04586a1159508ee41780b30ffd07960b6816f03ca00820e8c16d02de00fc01081d103cb1cf41078ac283a30bb417d83930a3e2bac58b840f0822083c58e8ab3053609e439c41a195ae14547638544824f0bfc17a8ec2822b0bb417f80a9043a2b5c249848306be13d42818ed6815305bc0b68d590926120c1dc8195000200f4010807f150a05bc0b68195007a00846ac8acb07520e3c3c3407f86c22b32000c001015204541e4807e822b05b40b78ed11ab22a3a03fc0a91d9e04545488395021e2b5c2fb807f0a52353454a407f80aa19d41c081db03c2079433e8a8b15122a34309828b055201fc54081591505045676785f700020ea408a8ad70d262c3208ac0a9004a043c00083a71d9e17dc56b82ff02da0bb40b78d59043a02141ec8aed1626078402a867509d6361a054c001074e3b3c2fb8ad705fe05b4176816f14da) (ReplayFast.packedGroup 6 0x25aa57ecd2f02e1091e123825915f90d3619b82db06992c0629a850a848f091c5804bdb867e384a589c4b50b39091e1238af9063e0cec68a4af997b62be46e08d4d162624d4566cacd05b60cd4267811502fe033c0a18dad9b5a14726e0caf91b8223d404689891cbe39926e0caf90f0637647124dad85f2184a57ccaf91b5a35366a689b496372c6c3184dad95f202346d689f704aa26226d6c3191b8234261978d090cc62c5e164834484ef0c6413b4af997b636b40468a1d06222be416d8b1713da33042d188d314ca04a426581710c5a1b042f04dbd85b6025a6d6cbdb1b7a0b6c04687830c5a1b046d68241137e33042d18d07142133060e3833b198136f60468989095634a435e86051b792f6e5ed893c95830cd456042af855e08ca74cc26b0605010e1008d01043e010c28d81bc9cfb00f40de4e6f9546399635a8cf49cbf1b0466a4e4b952e38ce3628cd49c4b02344c489110f060cd43168cc9128e2842711c6350d7e34a270cccf51a1a39a2707c5170a8e13ec2cc4e098a3608826ecc6350d7e33d2671cd090c7109de3178ccf19c609dc66d4dbd895636f25edc973011a254c2c38bda9bab0c44252812f02e937066d689949b7b1a3c3c188849b7700ec09b4daf8afa34642534dad8b0e2a4a6d3c4ef0b312e3631781748097012c5c64da38c62195c13d4da18a2e16626c7c6bd0c0a1a3a2e6c4ab063217342754b958446087c0218b949b0f093c12f89489b0b121c1dc408d811a32ec6654d77865e346a6b6c005027135ae14b80470529359e75d8d8e9ab3133c19a817e9aaf0c8c2c984b50bbd045619a81149a9b095451f4d4b86e204d46a2448d89660efc24684209a5b2a8c3304a4f9a5a11a42318a4e9a5b233422f88b899e30c6c6cb4ceb8ada313a673c4770859337e28d85170531332e1308259132933160cc81970469330e66a8335099e331207ac0f5052124c668d893098cf14842b44c618b8636125fcc4f90ad12fb60a7814900412f6e5498972970f097c12c893c964b12cc6ab40f7800a03da533c46314cd2c867188428963b18ec58dc44102cd2c5e12089b48f471e8c3d28020962b34345654aa3899e0cd45514b13936a09044f64aa399921b045514b0f867e0aea3e3c2670f8d06ee14a85210375082e1058302961b0cd44a34a7d94fa2412583c6c90c7a15d2582c5211a4d07160e2863e9607337c66d4b0184c2265412089cc95ff04ac5714afd91ea29c44be4afb8c0a1b22549ca930f05173631a85cc95f302ac4da424795f20904123893c95f32524128897c92c30b4c38241b38be20db2046c08d0366159465d826107ba28ba0d9c32112c206a43b281b295ef33c41a241b384c232ec0d94af5997617c2313c5f11a7d05a6313816895cf1294573496192c20234579c5bf03b12bc6130825f12b52bbe252830b15cf04ac0ba4abd80c201941194a8f951e256c16a88ae92c332ec4b08ae685070c841418abc8b230c842c885610bb129f607d89e48123168c0a18dbc811b023419e80908afb0c641d8409184c202440d9c24f139906c62d286a082170c646714091866e02360d8809104c215f4085820101fe0b640e688af011a256c2f68a7d03b106c62be826101221df43bf810b04ce073c0ec8aef1b4206cc590409184c215f40858af3021608046918af104c215f40b580910efe1df46918201046615c429c81b101e209a40a482c295e72b6448e4af184c215f43bf877d0216348c68e8267057614e4577493b866a133c6dd8cd48123170c2a8893a811b0c84048808c95df07642e085c30a1506c627c84ef064206c256cc33515b10236764808c95d7099c15c410b84c215f44e6824704c215f44ad82d902152afe18c8abe953f0c6454f45cd8d7e173255ec211060529d60c38069031115f619081ff8bd20d420d9c321036507262cb82948217098419080ff06961dfc3be89cd157a2bac0d482670392072c33e829315de07fc28b8af1123a29d40688b2915322a6c0858a9506062d7428580410afa366c08f82bc95e3099c33e81a903fe145c190829304c20d2c3be877f02d63acc54a8a3b082a22bc28584570afa169461d4aef84c22bac1908abd03920d2c4e680ff03da2bbc48e8a7501a22e1a577c1a90642099c149867d04c20d2c7598a3b115e105422b85ed18792bae190834b15cf2b9c4e64abd86420d2c4e6877d0efe2bac0d481f703f2099c15d82b90cfa0a4c2998abd00c615f428b803b0042142c0b78a9495db00e40474aeb86420d2c573c24712b52b962368caa836706cc28b829495c70c6467186351cf92b8631e86c90c3129f603a8a7c94e30cc45384a9786322a5a0ecc1df19c906c60d8821f03b2087256cc2010466033c566811494e329c4566ccc319a92b2e263873c889b11346754ac588d205a2561c14305852b064a3896a957f338c66d8a7b824a29ea55ec269023e0a4a55dc2f905352ae618685c8956b368456f4ab18b461a82557c57718a92ab60d4822094c30f745304aa5926e1b2a551c6191c4a05fa550c47f091a0efa54fc4ab0b9634642754a9d85e20a4a54bcccf19cd2a562e18205060529c62678a7094ff12ac18c8a9302e903c60788a7e9527346466d4a918b2e0a62547c2d105a621ca546c32b065a2412545c14b030d2a261d1899695070be417582ff0d612a0617c82eb0529)))) (q (q (ReplayFast.packedGroup 6 0x1d4c3c785c509ea141c1af8cdb0d7a1814085859707ea30e23a9c35f06ca12b43a9841d0f27160c0928a7e8ea70d7c1b28efe8daf0c642248f170f0e1d4c6d786d68ea71e4c3a9878f0846171427e84f50a0e165c2d585850b4a315a3a9cef50f2612b437d8f190d8a2b0456587151c721d4a78cc35f06ca18bc667810b19b604942c184209deb1e4c21184708f27112478c84ab0f263c6c77a4f199e3a1e4c78d8f189e3b13143c54f1b88d61bec57f878e9e2f3c5c6ffcdff095e3c663cb84bf897e1e2a78bc4ab1bfe12bc77ac7971dea13626ffc36306be0ee4610c0a7153d17361b1835f06ca12cc20d83b90b06029c2e642a5854a37fa028c4ef09f215aa014c051005205740f1808287ef0c5c24e85ca80630ea401843f587ee0fd46104f1587b60f4c5204f1398660e4c6144f11895a1382787c09706963c2e18f85e89def12c477b4cf3863233cc7334b1188ce1ab2013c055004e057c04142fd95aa153417e81e915a915062e0854085fb0bf40f88ad485fb0bf458881fc85fb0bdc17e8f0b0a361512786c6191d27133c7494f0b8a660aea580c5c30b820d845804f098b7e0d2c2f54b1183e62b52584c4ef0b5529e65888b09072229e277bc31f1ded3c1e2918cd08a7b14c429e81fa855f0be415746ad865e12743564f0589a60cec0c341c18a260702781c061011d049e01481269b2714bc6c94f01952e1b1277fc4ad08353bf624284de8d6f12cc20d41c18d6e070277dc3df07c620ba6b6c0111ad93be605f822089ab0cec26a4ef78bce176a668c4ad08d6334277aca970d311ab618685ff035e1a6434f8ccf0c0e2ae42d783448d171a2c3564ef38a6a0e122afc55f0b1e177a778c5f109153bbe25e844f09b13bb6188817483070cd40c14cc185b6330213cc3331a3500ce019827882a30c440a84e27899e389a063c037018d35060378d409a330c2c68c4d658982359426c4b77852a2ddc1494eeb862a05da065c00f000a032a68ccaf702ed199668c86649dd30cb42ba44038426100c14b4d4380de350a773c00f000a030a594c109021e2ca2772c3230bbd3b8e2608e7e9dc30bc417382949db7065476d494f88e210723e3c94f0f8d048e1f581228f8f05ac3e34edf814e3b7618581769db7066410f4ed98c0616ea295c72304aa1cb20d7c4c10a5501360d7804c9daf102c369823f0da1102e12a824b0e6d09a605e8020824709a409144038816100a536c32114d924e623389388c6f130c31b817e9273113c22d88ca850b0a1449c4ed588ce11944364b27821a043c5934ed380ce0462601c22d18053b4627d84ef0b2d07260ca819b0a1213dc0e44ecf89da0c346794ecd8022001409f4ec997d6387c6054ce799ce34a258ec457028a2c742ba4ec78e7a34342534ec39a1a172a6c7c4ab1b1e343a14fc303053e08ca6d1c5151a4d0ec66d183b11439368e2c38da29d6b01a40ab40f7800e03da6c3c6c1034d2a2e72085ba89ab13545454b878a9a311a578cb8701df03bc5784b87970e03bc7318d869c5f14c46ba448d9c5212326d1c585142934be0cf8bfc970f03bc5c345d99c5e3a442ec40ef83a603ba583c30d0b952a262438a8895830cd45838e6881230cf40e38335099e184c04882ba94d33474702448b864a122a4a3c32d0202251a07ac019002603d24cdc325060515fe0978bb48aa308742a885210acd03ce00c801301e50eb62598495075a10821d8c58914d109fe18881291b461a3a123c3191b5d03be12383b1040202340778953062215fc13f88e515f2266c3168cc9158133fe72f862c84ff02344a98311048e080457c899b10e60b3c094827e95f30c942b28b9519f109fe2df8341064a08040b5830304ca0c44318865704fe160c67c8d2f12cd15fe0778973011a254c188857f1a12256a2bfc2471a2a0ec2077c3b1048e15fc077808d198a244448e8311065e2be41a286610d8224c2662c1c7067a2b625bac1c7067a348a078c32f19fd03be1d882470afe03c419285ef037e03bc0868b74837f080428e40ef848e03c41d8857f064a17bc17480ef035a0d040e38d231d763acc34e82c317da00e476141ad868213fc2828571198903c612383b1040206b410e81ab032a15fc2f880f0835b05ac1d88341048e080475a85bf0606340c2bf808d0be206b42ad81bf0682071c0788d23007215c429881fa9d87043c59c4eb58afe17b41d882471d860d040e38d231a3a03c40d580c11c0a1d92078c2011d6a0d0410081c70a3a09ac6918ebb01e13b0e130877c9d6b0d040b58adf060524de49b85e49627005c00480c48aff0ec46e08246835b1d942ec8d3f035a15fc5894dc1863a370268ac5e91cc529f61838b1687630ec41278a7c8ff30cdc68a43b19d6a17c475a8247011a3b0c192848b076226fc4e689df06221fe458b43b19d6a091c761808d0762092c4fb43b184960c44192848b145e0ec431686c115963acc51d4ec39d6a023476189bf139a27b41858d089d87092c04689f7147e33d425586bd0c0a1a3c4574937863224da75fc2c715ee1a3a49bc6c50d9609dc49b4eb9832a065c0fc4eb59d6a361a75bc03901893ad6123833b1a2d3ab619d8e65863a0d42712c4ab06252c5e1978b169a9b1984665c6c11cd1091e1238cca95f30b2448e4247970e2be46a682469b830ce468a4d4d86720c7c68a4d2f8796) (q (ReplayFast.packedGroup 6 0x17542b44a999b9e0e34604474b8a0a13fc27b85090336065416280ab0e962a6419e8a9b0e7615a416485bf0e720c8c35882950b9e2b7254dc50509ee0d2c18f8568953302ac162819703362a643868eb3067e37f415d4a9981561cdc07f817b01a203cc3768bed0dda2a6454d800b003a0cdc681831b026e1ce40948b7c8e9702ac37682c5001600740cd819518be0b3c39c831b05260a540928583027229fc6ab874a98bf1bb45f6c2d30e752f8e1078bf497bb1c1c3b882c70f012f163b885890f6d2efe17382b8977716143b34bab87be3a925d0c1c71ab92e161f183d30f9d1e1e1e983db1179120e11c878704650796046883483b3099c0ec85c105fa07942418294818b003c00280c496630cec7504101820205fa596c14508a218da591c34101da061258bc45109b11606228858095ef0cbc56ac2d30c6739a43198014959f3c1402086708a4308046a382331a02148410e43ff86160ffa559c32f15070c1c2558ebe8acf07942b38ad494f318bc6678ce894db0c2c169836595ee2b9a108c4a5025e0d92040c211042e0c0a020c09b00820002027c04f010125860368d508933126426c40038d8a1b24317863d00051ef635a86bd19921814001c1810216000c275422789a2089a3d9c4af09c9154e2a9809f813e0e92000c00119a5135600084d48f370004536479780022fb2358c0010d611e2e0008a828f0f000476544838002120a0a5c00102951d4e0008e708e7f00046cd450b8002142a010c001004113e66a784f907490f0e5d083c319311cf62f48af0801b1274260800c8e3b00e45f14715807e0dd237dcd0d0c31159e2e185bf0a2a159a17bc2f715be1bec1778f088df71bec56a412780a6049a37dcadf0b7e38842f546dd9d4e396c501469f87d211ac20d4173825605ca300c0010446087c04d8d488bff080419e85cd83be0c0a2bac2f905d60a4a134c001017209a22b5cbdd165a05645d545498a9221ac16488688a930b3c169894a8a4300042908eca8a0700246df43d7874e0f5c78a44fd9666076c60044f5893e17fc34b86c11d010fd623382d3093e0fd225fc2c500290f1e07683411a8d07061a08e34803f0e641c78b308003000400f8787078e1e6c0e087148003135c00085f10ea50fe62f98c5487eb17fc34f8607002b0c2c1fc4001897e0054000801f07ea36bc1e9879689bb17a475644bf80021b7400f42f5866e0bd21dcc6970d820d8e260873c86c30ce4691435f862a2b9a17ac2d71b69006e19a8574802b005400d87870e7e000400f82f508ce1bea17ac0a70002007c24f831502ee18bc34c8001003e12fc26c401b86c60d7c1dc856b0775005600083f5003d003630085ca80033aec28184f50f161d4c2f384dd09b600042b48ad7164633b2000c0010f161d4c26d84dd0bce077c6768015001a023c27e84f506c20d7c2a28a79159d000618e878b0ea6136c26e85e70a0613d400080bf0ace07942e6816b05ea006c1a541e586021c7200dc753068e179c28184f50f16137426d8001017e159c75d836106be006c3828d230b9a15240f28ace80370054006801b01fa046416d80928f4b0cdc750477f89a6109a226c6890899000600a800119da0bbc18082fd04391dbe0768bda8ebb127c6b2474986361eca3a3c0cf1985062607681888e673b0c66a46e385d60aa411943a987522dba2b5c50309ea1b8c2b5471d85fa087a382c2fd06020bbc10f46e3896e15a236ec3d307c61b72341c3db1df505a6573812b02d117762ee83448ae712cc21045078252059a24bce7b0b790ffe0ba862f0cc60fe21b2cdd50d060ffa0bcc2cd17d5007e00f877f078e1ef4185836506c60d7c4b081790cc618bc0ba8171092e12a405387a5077e159412b874882f3140c27e84f50a0e09341a28a730eba0ca438e826104ba095c37187330e8e03b40e38d80803f007c0bc875d05b60924399401f89fa140c0bc8cbb0ede0d9400f800d0ae61c1409b82cf178905e627a800d19762c5c0de87330ede0c441b28ab30f7a12ac2c38cf50d761af432b86051d3605e43a480a71afd2ace3b78733059a13d400681bd09fa16fc18f85471566382c62f819f0e912ace1b2801f001a094c09b874917762acc10081d5054a2efa58bc33905b63c3a357c6af0b791ed61978b168f670b5c5c243658e0a0d94094876e86cb04943da83650f650a5e18d829686cb0d7c1b28593096a10826a6c39116652c5e1838d4d162d36be1b1835f0aca02fc699429784ce0b5c14b47538ea6311a3dac7b502561c12568c3331ac91e3e19b8e64838312c42df836306ca05ac0e0478b95a212c43c78d9f0e2b1c543c54ad18f1e2b3e1e3879a888b13442224abb8676384a3d9c3c70f791e7e18f831b1b4107062698494806f00dc0e04797878e1eca0c4c34103111e2e28184fd06c215c461647158f161c541e18cc28f1f0d843a98f12878f0f1c3c3c75306c20d7c60d838f18511d4e27e84f50a891b5e19081a9157633ba340c267064239ca332c6650c510b960c8819305c9173626e84db19d912e6318868107f90fe6197834487eb0f4c1ed879e878f0fd43cb86d707f21e3c2e68787078e1e2a1fcc3f50f2e1b5c25585c506be0fc43a98c1915a22b3c1fc869909b212ec6ff84b919d90fe63178ccf02160fe466d475387ea116c3cb43f58dae1d4c3c785850dae) (ReplayFast.packedGroup 6 0xc940ef825584b60c0a00cc50509fe065c0cc833d0ae208d2009c00b0026007400c8d1904aa127c3d14245871a1cec1448723034609143688737071a1cec391874b06161c3416882b9959229ca147c19703321d1c1194289851213dc1478eb91ae2303a147c289071a1cec0cc82d901e60c1c368828f0a3a1d2c067870d0e820cb453984cd19990a3e16c8739071a1cec18382890e6e0cac1a286610d821ed43a28eb319aa1c32144c6ed05a60e3439d42878a0a13dc0cc8195043a0d9c76d425b867e0cf428284ff0ae2065c009801901fa096c139cc031711096e0eb87570de609cc1e4875484ab12a468c424183aa31ca0ebc5bf066e0a3c1c641c984c2093c3a741a38a56096c128873a83170c2c2548174827f1d8c09f83f102721db43b8818b0baa04e43b68b110ee1062e24f86cd031629fc54c86b50d7a1afc664865f0c0e3bbc3b581a30e1e0cb42618a87030232d402b811d0f79068e0cb819b067e054c25f82b8827f04e409f876d0ee21d9c22d86ac827f0074005813f0b5e13dc284859f0afe0b2418587b7065e2a4a09cc00b003a075c0d1846b0272072412a846b0b5e13dc2848597176907260e481d7034611ac1b284f70a12165c00e800b0272066c0ca8547053507260eb81a308d60d941628707065e09020d1c1a303920a1c144834305820b9c2a5436589ee002c00e8509032a04e454842898392075c27b800b003a142414442878392075c27b800b003a142414382898b3204dc66885af0e610a1e0e481a30f7507260d181d70e0e0b4c1438289039212b41f4832f09a20c2c1a28a7b0cc10a260eb81a30e0e0b4c143832f0616065c0cd82e7068a198457582bb0d82054c2d186190e3d0a1e38384f7001600742848599026e1dc466881290b5e2f1a0d1c2c503ae13dc005801d0a120ffc0eb82c506161d340d187070dd20cb45398ecf1526198c38085830f5d09061b287b683470cbc0eb81a306160b141a286610e9a168c268871907d2190438f8241050e0a24668471986160d143308cc906ca13dc0cb800b003a14240cd81950272165c38c829b1ab20b9c561474d9d66075a0d1c1d703460cbc162830b068a2a4c33185830c5e333c085812519a2391418583450cc21b043d384cb1cfd068e19781a28e87160c3a641a3858a0c2c0d183448a8f0c84143828919a2095c3768aff0e850ffe2cc813719a2151c12a87b7094a0ffa53dcd9f0c821c7a3d7c62f0f5d1eee19082c08a8f151c398c25514fd18ce16c8ba08a97065c0cc86f31d8208d2160c19b032a0a4e14a879305250906197830b033606542558a9314f60ffa0ebc50909fe16ac0cb81d7058a090415f41d7865e075c31987ba83af0cbc28484ff0b560c2c27b81970016066c0ca84ab16062a4c1ff85830b0e04943b5829905360b64173873105860b042a581d696070cbc3194ac99cbe1982563cd391ddd2ae678884ad1c752a6e5f18b6e9533127455c4a9396060d121b2c30b06c92a1e2618467150b127426c47af82161d360928cd08e97065c0cc83410a210c1e18383090e711bc60a886f08e5302ac0b8445d88ba126212ac72904aa1c02394c12b02521d9a379c6f30e6e095c3a746f38486093439d438d866e0e322e6c40105690e3617b838d0332066c18f85cc8c273af475c45af978a151e2c38bba8a2303b4119438d83be340c1c6846183a613fc27b8197032a151c6ba440b97862f4c13a8bbc871b0c6c005801d071a1ce43918d9908c21bb21c6c31b001600742058d99071a2a7c38384610ee10e3628284f7032a0e32230c50509ee04a42b48bb088170c6c18287290e6a12ac71187350956141427b819502ee0e362b48be2851f06640cd831d0b9909ce2b283251db5095609786f28483065c009801d03362c3c0ab422d895e31720ebcb331802075c5f941a3865e19843608d1b0f5d05a6230816881eb0c4475f40f381fe141427b800b0336065400c81a30a2203cc2c180f5052a0c8c061856916dd03d6288822d04aa066c0cb82bb0e7203d47598dfc81eb090407f80f4848309043a64255845a03cc2c18511032a0cdc770876304aa1ce2116c0f30a22068c07f800b032a00640618b6304ea2d9a0b1c5af182903ce0d18163066e0cfc19e80ff01e6065c005801901862d941168b5c82c7184c288840b03a6068c07f84f7032e002c0cc85090336065400c82bb0572030c5438b6316ca2a145b38df702c6104c2078b6116d200d431f86471b9e0e345b54163834603fc00580190c26030c54281990a1213dc54385110336065c15c83031bee2d9c0ca8b6316da0a3c5b0827302c61bcc376859315261c1a147c28f0b35184e0d180ff001600640618b70845b3b5c116874e8a2303fc00580190346102c16c82db018614422eac6f30b0e1c1a288c00b003a04dc5b085110baa04a412a86f48bab09543b145118e7204a4376440b8816097c391440b834606640cd825108162a1c54282550e5a0cdc181831f06361ca439a84f70a1216642c38b70881703fc00580190185068e055825f01fe1c8c0d182d905b61ce439d85110816175407a440b84be1c8c0d182db08161cea2eaceb30f6a1d12288c0ff067a3b5a0d1c1a3049e1cda0d1c1950e962fac017819717fe2b1c564825f0e46141427f84f70a12066c19e86130d620aec54c86491aa6068c60685111822))) (q (ReplayFast.packedGroup 6 0xf7436d41dd8cba346a0e2c1dd0389070e2fe81c283bb34d43638e7883b30d741ac81450855070e34381c283af0c6c6c841d586b60d742fe41c588ee11d40e1c5a5085106b625885de8347134c08f818683330cf416d8eaa832f0cbc18686ad093a0d142d885b31c863b8a0cac1e51401063e178823c82cb03b411b415f82be04a409788b482bf226c09589fc82bb079c0ec400b80160a0a0a5c00b159d04fe0058600827b002c13440018016000209cc00b09a9049e0058b00823f002c3cb40f38016052a02fc00b0ea50176005850a8043002c010401d80ba14b2009c2b10bb5002e230813f0026047c00e800b0efa127c37a819708ce13040d7861f09b216943b186970ef20b64759805f0e21002e079800b027a1e0428284f7032a1cec2b48be3153d002e14481df0b7e096c0058d0281e704e4144825b0a950076093838d01e60572005c38d0016007430982d90dea1d8c193813702522ee42e98bb082bb0cbc36a833506661c443a5874e824f047c1978127066a0ccc38881ad0e9d049e1948d16823f04fc093813d023d04fe09e838c824f049c09f81d70e5904fe09f870a8027095c00941278e6a1c2c0cc8195027e049c396413f827a1c8c11f8725067a0a3a09ec20d0025049e09f838c823f1c8c39681a3047e1b3c3a58724821f0ea460e410584822ff202fc6c11992133c02f817e81c316ac054c5a5005502167218e78810717cc627405f9cda186202ac3e908d6111a029c341050d013e59c81db180d010625b85de806b16947348457151500c60fe803d03f100be02b809901c100ae0138c448053173c1c140278a9a00a459b802700623012014c02b182600a45fd851b03e235e4629402b804e301402980a9184600ac0ee802917f600d401786490c9e34f4308867b02ca020c61d815f02ba2edc5ef811f071604f46178c571b26365428784c506d2375c1cf84a107e6113201ac0a9184600ac0138c0507220e6c6178c3b0716363401a8bde805f00bc61780411bce2f7a020c02f185e009c60280a9184600ac6c68035831e2e2a017c027180a07746e74029820a009e0548c230a6e15340e981ed03d207ac59b8bfb182600ac0138391073630bc61d838b1b1a2f7c5c5815d1c2a18346a98dc904d9009e0138bb70152308c2a681e917f6144c0f68b3703d6304c0e98197006a30bc02a802f16e600a43068d3d1aa619dc14583a7189a08340428c52805302a4611802b009e00a402040358152308c2a681ed166e00ac0f58c1303d22fec0e980350c1a34f46a9836b051637241f88c4d041a043c62b40358152308c2a681ed166e00ac0e9804f00bd009e0548c230a9a07b459b802b03d6304c0f48bfb03a6057c01a86430c2238545c580271b1a30ba013c391004d00d60f18034821f371462d403183e600c45fd404197be01045c5410580623012054cc450a3202a2063c1f30a99017e6c68b8a806331346228031020a30ba018c03100be0e5459b405f8062017c1c78c2280bf00c4622852f00be07541c98c3b1b8637ac62b8bb7038a00ca054cd7118a500c60548031166d02a6622852f00be07540878c53024e14c43058647038602a4626403183aa18745c5803116e600e420681110c7e19ac0638c2307663132018c03118a509b666c8c568063311429881d5006236cc61141d9807a2fba001c33d0522080411981cd050a351c0ec826d050614740ef8303063a000c71c8bdb053e21d44ae8af712e10a7e157886b10d20a7c43942af89560abc4a5895312a20cbc2288d64855f12ac559868f12b6256469d8580853f0cbc260893680070cf4148820104660734136828503be0c0c1828d4703b20a0c28e829f0006239c68488d880070cf4148820104660734136828503be0c0c1828d4703b20a0c28e832d055e0b04393872b099e179449d8aa309561b2431686610d6a05d431e801509da047408a815b00ae000a160c2c905710abe4aa8d2d14f90a7e19e8291040208cc0e6826d050a077c181831d1a8e0764141851d11b62574737894a850b0cf410082331a8e17042e18d1d1acd09b619e82e904d609b43a9852085070cf41008233039a16fc19282830ea605b474c4283864a16fc19e820103be357c29041d9864207620cdc49f065a130c23384d90c6e1a6431782830616066a141c15b196d020617e808082e712940b9427589823a02138c2f1055d089e235822684ab12b434f424b896e157a0c1c4cf0305072617981c8848b0ebc2a9422b867a0a7a0f0c2fd050500be01781e084370bf414241c986021e2a0cdc5dd09b1006619285651cad004e12281990336006400981df0392096c14341c983921d7c160824f0dc907260cc8195027f0c74610821c802700641228199032a072476d822119720c1419280a7027e004c1838780802704fc05381390436092c1958255017e004c5ee80a7032e0654275862d0c6a1afc66d827104ea196c1158be884ab1b9425582c91a31086e183875e83930064122821b04aa096c0e4425583be06640cd82870393095412681c90da50a1e2df899a84ab0a1c190813f049a04e43af875b1cce1af430286f0843709141b280a706ce086c0ef8199033616fc12a4367953e1e021b2c2450332065410e8245064a1e0419087631cce1af430284ab0d1e1bd2183c4ab1c4613aa160c31d050d0a260cc819b0b7e) (q (ReplayFast.packedGroup 6 0x15d4677442b87d200ec215808e807700fc01d841c8857018c0338e6086d717041b58704885306ac55343bf88fa121c1df440d89de19a206ac1a9150233ba068c0d101aa216a1ffc89108b2222a1fec1d706d50fee54a805c87e722ac07d8854876f11fc1db435d8b2a0d721f8c62f0cc629f21d4c3e31755014e1008052873f306c6a68c2883a307443e8812910350e6e2c388188723155c05183a4871b05540a6802087171614502438388e630f21b5c5630aba01721aec36f0d6d005e00b83ed1c550d6e233845b11850d661358286864f0f4c485430781ae070c05085e7060e0c9c12c89b0864f035c0e180a10bce0d6465d82011c160b6c57c832686b3070c05085e701ae0f8c12789e8850324e453388ce8387070c1b580a101ae22b41ac835d06b60c9467c85650eca160c680819d0352029c4fa831102520b3c57e828086d7070c51980d7079628b20a3c939028d009e632802686d315842ad805c86cf1a7411a4365867a3a3a1adc25906b50d76130825f12b109de186827714e50d6e130899286b3093c13089ca86af0c440bb43559a1a39d21a7c2cd0b790c9e1f18a608143035c050826104be09641278a3d12e226cc6e089ea82d30c2c0b44313899603c20ebc5c11abd028605081c384c2035a017c1c3005d028619380d7014222b40eb831304b2220a189c3131c96217a189c201063a0ce40b58f051c160a8417b830283af028406b824f1125028618983270142075c72581e51c4a243a0ebc2f71e0a05ac06b877501f2389465d898681f30ce418e82011bb6382a050c0d7064e028407c857706aa093c48140a181ae05ac269833b0ce23c144cb8007014215dc56d81d70b362ecc094824f13790c4e189891b069e035a189c0d706ae1dd44c9816b09560bdc672831313e90d5e06b824f13950d565c480d101a6278a086c10d16bd0d3e07d8a32865712ac347432987a6283a193c30714d6035c467808d1c4a2862183c3e301ad0c06261849f1cbe119c2fb42af85ae0aba178c4630b0a38b472240378b0e161401b4293867e068c04d869a84830c840d482670525051e2368c3c81af035c265883e81af1f4c0a387e70482211c06b8b3110560c2c16980f081af212406b882b0fa60cbc1698cf281af212465d82f080af015c06b82b18c5e333c15842f18fa6389440e42c18cc21a5c35a8345150a16cc54c4147828e20442bc883e8563070c18c84ab021605dc253811d005a17d2157c31b04ce185c11f409184ce0b640484147855e051c41542af855e212472985e70482211a157c6df03ca2074096c28319923564096811485071ad4733426d8bb234ba12dc5e71cc509061e9883e828f097412b87f5198a2012096c1c30b0e015c7128cf514fe1af408e812d0c0a051c2758b970c4108fe31c86c50c3207f66ac81eb8b46050c17a41e9896604f41b88c62838707a40e1849f06ba0d6c2608b8308ca1be20f4c1c30982127c1ae835b08ce2e0a0f2c2d719e1070e0e187ad079e1e520eec5ad0b91076607480e5004103a60748eb083ab12745638d28838b169416785b8838707541ae835903b2131c2d281c30ee6114c2148d350d8e341c3bb41c383ba07640e181c508a6115c37c41c58b4a131c1ae8359085234d43638d07038a1c5a0eec1d9098e3c140a181dd03d212ac69a86c716621e640f283e10dcd079671c8acb0ec107660ec8791079e1eaa0e1c1e506ba0d6c26381c303ba17f422981430d8a3c1473c871283cb07640ea87730ef6114c0e141dd86ba0d6c263868903d1070e1ae835906b6131c0e141d99d66077422481d903ca07f4095824083cb07640f281dd08d61c0c0948cbb0ed107660f281d909520774235835d06b607ac38d84cf08f618b4776810b02ea1da43dc8305066e0b5c2f3834e83d7076425481dd08920d5c1ae83fd0cfe07f411f81eb0e4109060f5870883fb07f426884b109c908fe0ec84a906ba08fa11ec5e7091507660ee846b089213441ab835d06b608f43d987a10dfa129409583fd0cfe07643ce423f86b609b211ec1dd08d607f43c683cf0f5107f60ee846b03ca179c0fe844906ba0d6c0f5823d0cfe11ec26587b0847b12940f281dd08920d5c1ae83fd07f604ac2c18ef70e1107960ea8773079e1dda0eec25b09a239dc0ee878508d21bf20eec35706b207720f1c4b10bce138a0ecc4cb08f507560ea81d903ca078c6dc87a883cb078c0ea845f047e1bfa0f1c3cf03a9076619783cf047a1eaa0eac1d50f0a076438984d31cee112412081e3050507660f281d90df107960ea87851cee13443c881e50df10a7e667862f02161d0c66d405589a20152148c59319f10a0e141878c851f0e146a884ef000a0dda144c37704a90a160378d4e847b114c11e4283847e1be2136c4cf08f5075625481d483bb30646198de9184d07560ee84cf03aa38ca134c03f00ce023a0ecc449047e07643c681e388d61e420ecc4c903b20d5477441dd8952078c197871706ba0d6c0ee41e3874e078c2548e39049a0d741ad8759065e077626581dc84b70f641e4878884830cbc11e42118b12084211fc35706ba129409584b915dd08f61ae83590b4a39a42638b2083fb12ac25287b883d712ac1ab835d1c8a16146be41e986ba0d642d2843283cf0b4c00a41e589923ba422b863b1a6a07620f1c1e307920f5436c41e38f3a) (ReplayFast.packedGroup 6 0xc05988be8027099c14d400380061e9400940c98bce2aba016c5e71ca5004e009802d019221ec1218888819300b412b824d10ed00b601688a9079222aa016c30107ee38e400b825704ba21940168a7d012221e2016c30b0cc2198c66486c10c5e12a4314818b02ee00b406443f784ae09843e143f384ae0974432401784ae213a009c0170026223412688a8868b0fcc3e44017802e004c1fb88a8802f005c00983451151005e71c8013198a2162009c003002e004a23dc02b083733dc62143dd864a177c6ab8b9480530c942b085170bbd005e00b83d909a9005e1ee84b11c7200a426d8017014e0f64290429d9a9e0a74769401784020c942df8d01043a077c08b811b0ab6039c075803d08be00841f5801708dd00a629d84e30a76106c71c8325040211ec2588029014e129c290c8a710ae12a467f8edc894f129c1cf8db70a41129e08884a71e2500a60ef8325040216fc680821d0052157c0d5800b06b2152a29dc41b064a08042df853b0ac2156c01481df0a8a15c45ba855f8a9e154e2ab82de8a77106c1928201096216fc2ef821f03be14ec2ab8b948a7714940d4859d1a3e2dd220dc325040211ec20d44e38a9a14c45ba441b8962138c2e78b8f083514864b084a689c7080419284b11aae177c5ca8d0103be1cbc1ac805e87bb0f641ee87ca86b3080419e835880272abc00184b1002631542988c468027080456e83251a7e16fc1b4833d00251356453824d1115129e29d8071046d02c6058886704ba222223bcb9917c109f613e888904c21f1213ec24d049e1f22058c24d049221aa001c003016217a2059c3c9118d000e67580b100063ab44308e4b11a502c6001847704fa02c443f80b304b21f32059ce670d6a02cc121888c816738e472f88588163000c23b827d0ada02cc72e8665153e02c435a86bd19921b04302810b019221dc13c888081931bac07f82291c72213c6ac81151cea1352059c0c916de02b405987c284fb09f425387cd09c6093c44644e38f9a382c12f8552894f11dc13e84a709c6148412387bf06323c1476384c702a6035a290c2470f89129e2718477048e129a271c47704fa138c70581df04020ce418e8247153e1efc0538f051a62160410e44e39c9611da13ec31d08ee09f4290888d09c6216419d834b0492154e16d886e8a4338e4725885884fb11dc13e85211cba1ad43608553159609e442d88c502a63c122a9c3c9111d148623b827d01fe129e26783191cba2a7c76386b50d7a02c43778cc90d8218146ac81151cea1354085427d83be0c7419c82011c72382c1628e4b0632397454f86bb014e195c698821b043a214c0ce80810b0e09f223bc8c107922322180c25710fd000e00188b111a609843eb8257110e0c044318e39049a225a180c24d112e331412e88748007000c23b8301115111de1fb830d04c2129c35a86c11aee1f3a001c003115e22a472e86b50d82397c42a8e391d66222456588ac8007000c45f825710fe11dc42c8e39049a223223bc24d111a33141a2c25d10dd000e186832f094e095c35a86bf049a097436086071aee0d141628477111e38e40768003110911de72f885a88cb050c02a43f784c21f32180c2470f9109d62cf868e83d711dc30441dd825204ac50241af83ba06bc1ed849f0b361a5c36085a504ea341c51541dd87b60f5c0f541af83ba06bc18083db0d06127c18f859b0d2e1a64360862f06c632ec2328d9705822c8a0eec3d707b6127c26084670c3e136450386970d820d8c0f289dc835f0f6c0d7849f03ba166c34b86990d8218bc1b1855303ca23f20d7c3db09820f5c24f81ae8603127c1eb83db060207ac2cd86970d821a6429083f707ea28c21fbcccf0c5e05ac1b183f7160e157c4e2898f04ce339419082fd0b2914861ed83d7060207ac2cd86990c5e14843478cbb141514862cd8699199e18bc34b86c109ae17a4756836307ee25dc74b852083d70f4c52d41af925a0cd4233861f035e18dc0f58a068b3f04a458d459b897a2c5a2ccc2d915d5165e16b8b7e828f135c0a34595999e18bc55f4581854202022bfc3d3142508ae19b822b1e1d0b0615680a883bb0cd45964197861a0cbc26086ad032e0b0433186c1199e07747714563819e000a2afc68f13e10f5e3c383d706021dbc34144ff950e34e41fb430187b60c0427f45538d1e24221c8c3910aa60e922aec3d310b5155e19e8d908aa7082411a454b81ce03ac0104549838e192c28e454785be3054296c54905961682295c3d31305148634789808a2734ec1af450f8aee17a462a43d787ae143c1e989da8a1f127c19984ed0f0d119634789b88273039409c4223997626ea102c46508ce215a0dac05f06d2088c11082050e7e06d402e450b9b4a35c2283c2cf0a0d142619988508a0b0f4c447445b88ce119422d88b489ff0f7c48f41a3867e068a27bc33d0c65086e70582010672077c18e821a82030cb4080445d9a761172276c4671ac913961e989ba89c715e445e44d5823a00ba266c203040a0e92231c56f08c5131609d8bb8897f0ccc233875c88c7074409d846289730c743fc44a187a6203a23dcd550c36087a231cd8b17690dae10081cf06d60a921fdc5a70b520fea230c33703ad0436084810c88bf17442ad8e2a88b31624499421b843608721fdc2a307f5113628a8e08888f11f46e344338352))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee0dd888913922504260849905aa125a0d9c4d7036607fc13fc1cf033606f20ffc8f9111227240ff84c308b907fe444897506be27220e7c3d311fd06f612b88768377119c1ff41778be604e20a0c1bd028209fc272828702ee0c6c19d84d703fe0cec65e84d7039e06ec433825310ed06ee19d84d7039e0a2c19d8cbd0636355c1b6826705ae06ea145c33b197a0c6c26b84671d6611b40a3826705ae06ec61a41779112119c0bb89cf063200320bbc88908ce127c26b8177036613044ba89c90a26136213fc1bd04fd0a1e0d783db111909fe1f184a084230f6c4e2420b89f6369a0dec1bd03e306bc3c341bd83e206f41d4820b063a0cec1a58ead09ae02fc2f484e919f23be41a9811a84170f4c121898283e306f40a081d793e60f344f741cf99f215941f38ef8837b0f4c0de41cb8922082a0dec141097e22ac19d8cbd049221c20d4c33309d9064e199875c82830934272824d02820f5c0d781a90326224a0d4c467089e224a0a0c14103520fd444941418686135c0a08177032d05061a184d70be2065c2df8323028215643e38bda832f127c1fa8197112d06d6045811a8353113c0c9c4bd09e905de25b85650ae9055e01c8daa829f3bbc66586968273135c33c8471187903362c385b90d4a1a9c3428ccf19cd01be5a6804b872e0e7459d404780d2356c1c0401980920dda005c06f02ad00060a783250016159467c80cd1df200641798001051a0d2a000c14f0016033400c820305e60c9405f85651a0212dc2bb8ef919f205dc24083530226000409c82db00963acc550894e800304ec0238419000234cc243818682ef053c0058019040633e42b28ef90a4a0c9405f8d010aee05dc1a9811301fa00140de81f1188105de0a7800b019a00641798325069504e62398a4f186d03360a78ef1001502ce09c8aba8017002c0a78af3197617c4005814f016608442ad40b395ba0db42c88267064a08342df81d303520b645fe8b7f052a16341bd8c25051618fc32380b305e61e6c0e584430a6607e2059c1d3064a087c10e8369017614a40e580cd08ee301a005c14f032602cc20a81930672053c1008229064a16fc00580eb03be0d640eb81b5039e05dc56c855682ef05dc0a7841503260ce4100800b01d6077c1438265064a0d6402f821d033a075c0da81cf15b224bc16784a904fd064e20a8337029e05dc19283f11d660d2c162842913d227942d28457032510a60a7841507e23acc19287f9066e0d2c124817706660b1401a896e87e30fc421489df125e15e452e442982ee12a4347862d0d8210a44828333126110a60bb84a919fe1a3a09bc005026d105620a814f02ee0c9400580e701d617c40ef854706b2017c21480208837133424a4415882a28bc1e48a34882b05dc197824d13be03d44df43e7851a3c3a0bbc14f07ce000c19280bf0aca34040bb43f194120f2450843dd896a0f721f3c14f1de2000a16fc32f14d909c61748bbe84570fc46ea41eb827a15820b3c12902ce07ac13a4209939a24742bc8a34839322641e0811283272a2c683414f829e07241f38995063e064c6cb876f16460b044d84193829e07241f38995110a25f4199831f1d661fe44d884151279053e0a78cbb0392167407683e7029e22bc5ed8a3b0be2064c2d2845706da1a745724193947622bc2f8845706da11b4654414f84e212dc0e48193063e05ac2df82df1b2e1dbc0768b231ca608ac0a78149055a1fe41548209027a00ac74681650ae22a6c29885cf08e2106a16fc19304e212dc0e48577063e3acc3fc82df114626fc50c89530666105616a803485bf0c7c7468bf7033e157a138c1c903260cec18f816b05be365c0c480ed164611f413882a90ff231840b285951d1a38bc2b842df8006064c2848577059e303c16d859e83270f9c4fb819305be0c3c4ad419387ce22bc4fb81c90b4203b40e3851d17b605941758a3b0252064c22b8a39096a17c434e85a50bb632ac20a8bd88b4317c455741eb83d61892187c19f059a3b220e4c1c911ea0c3c1f38cbb13290c3e4428989059e335418881290d8a1b1c364862f088218f40b88115014e033c0898073158a267a0e4c30f0392094c47241c983920c7c3fc430f839232ec0e485a1061e2b341298952861f2b342d38253061e0cd4094896b1a36331c36280cf0c5e05c405381168b2b16544b345a784a621ca2d0c1c9063e1fe42cfc2530abd142612189be839307241f3859f123a0244284459d87ce167a107c20f02e107261f3859d115e24742f885470b3e28d46638c551276033c68f8d1d028614740e485a90a91167e12189cc8b3b24744578ac11475166e22b82808b2b0f24129896a87cf165412b83e701da22145ed8af713610f9e2ca8257061623d42cd898901220f9a2cdc4cf110a0b1c078459584ae09344be4581841234922bac3230c4d15861dd83bd06e20e8c010455f848625222abc9050aae24422a4c33d0a910b0e6f182c281eb12a407a455b92b609244e641bb8b9e06ea284c509132914ee2678521861603c21f3c25704ba24f2108c25d049a25220c9c3e7089608420c8c1910326196a284c25704a6256a068c0d1111e034c42844e3898e16947448d371c8d129e19a850886030934121887a85370c6453c40d5835233bc06a87930ae9062e5528e7e82ef225412487f910e502ce076800a8007) (q (ReplayFast.packedGroup 6 0xd4e00489948653002443943278012254a191c00912910c5e004893c85f3002447242f38012256a177c00912e50b8e004896685c300243fb42d58012258a160c00914c90a9e004896a853f0024420429b80121f5214cc00910950a5e00489cc852b0024463429180122842146c00912690a0e0048a56844300245254215801220d2104c0091401081e00489d683f700244cf41bf862a1ca209fc335099e0a7c36286390c3205fc2d18464821f3b4466c40e781ce082204dc09b16ea07ec5ba8a69013608846aa8b75027e08040df810f023606fc1008b750136081c09f82211aaa043c07382e9038e0cf40f78da9057608261c6869c821f0cf40878abd011d043e701839f021e2c9c417413f96ea026c0d5813e83f714c42268544827f29a411040c582b22ee204dc1bf16ea031410a81c7013607ec29e86948137026c0888eb6818b2dd40df81c704020cf406280eb03be017c13583031a3a381438240c5813603145898d9d1d6e04fc0d58e050a2a07ea103c2010aa23402102ca37079e28a20fec5c10b860172046c009011907c64ed8e391255075e2578d9e83ab0b141688562839f114c2dd406f80de24342c2891280df161c22c404b80de012c1cc8c8882a30024104414f80122bc2077c5a5066a3a52026c00901dd00ee0048a34805f071435286a70d82195417185e280130134004400d96460624244816b01f1002601783a9001200343b7803b065100360a88319029e00320a8c03b0afe00241d4802f02a22c8c3b7831f1b2e0f4c01d82c1141d054601d857f00120ea40f8821102a200ec12b81d682a300ec295402f80760c9c725815108ce073c1d480ff007600bc29541cf87a60ea40f8803b00120844509415183fa00ee01d846707a60a320a7c451040904e612b8880807700ec00483a90982127c26c86970d3218bc72f8151199e135c09c8d2910c500ee1d481f1096e0024260849f09b21a5c34c862f06ae375472f80a702a2029426b814f03aa03b43b7818911962c8c089848508e200ec08f41398ede17a409c414188da2eb2059c31f04021fe457c40b181f6284a004c4c10162141400484c1016302c430f81408013073c1038b8509820d8c36286c90c5e197c24f80b103e2050426c84491dda049400480b30cf1081e05881410aee09bc09d8bb307a60a0a0e7c24d040d02c605881cf097e1574058c2910162130c30f850505230a4424f833109d90a462bc828d87be22ca0c7c201063a34c40ef83fc810f021c0c7428b8a6e0afa143cee715d90a0e094812f118506166a88e1d00da061213fc565172508160ea804d03f907560ea8204842302fc2b283251a01081622782050f6a081e1e988aa840b08141e988c8840b169418f84bd0ff20f4c2f088710d8e0b3476c41fd87a622720f5c5e91e1e1b8c71f41e980c604620e5c4b303d5021e2a08086801300140044193898e3aa2001c787000506460b6835880a705ac02941818b7e117a0bec2a707f5021e17c8086801300240f4417785de159a0bac3371e1d047632986751d22226424640af95f61862017c4c3093e136456886971992356434c862f093e0c540ba8eeb015e04746648335032200ba0b0c25711e5051e16685b6826b3acc0e141339a1e048e6c386b4822b124c0e5410183be0eaa017c3d31ab200bc08a409386160402041c40107550136026826f0302135c57981e50bda079455a8942802f005c42a404d809a024c2b684d71976020a049c04d07ae32ec0a3404d826a04e41d4826f03020294108844908b6064c1f4835d0246024c04482070099024e2a68ed5012601940fe41238752084409a845b06da05dc10284c304de06040528b39170e0464397839d019e0134091813302862ee40be816119920a0c45d421184de060409a813915ba2b7c1d480a509ae30f41c184b306da08445c3872f009a048c0998439074209fc38e8c4703ea07cc66f82990ad2103c1dd427f822e0ebc6274211826a04e426b83a904de06041c1811901d6046c09e8207829a048a09ac4d715e9029610380e7074602e4052404d827a00841b88135011601320ffc0cf156107f66ba8e1709f906ee6c18eb483670974129887a83530e5464b4175862a127c0ba417799760ea40d481b309ae05da0d9c26f0ede06020d4c3a904de06043b7814683270fa46a540d181a2386a0a3c4d70be2051a0c0c0b10302127c33c8ad0828f0db40a34181837602c41eb8181093a064c224857906b60fa4259836305361b120c9c49d09860ee426c418187ae06040c981b3052207f20c0c18101ba064c0d9844907ae0d8c0fe86c507d2164c24f862f1be204940ba8315035222020c0c3310986060431e86c906c506ce23381b283fb15e41ad41bb8282053a0d9c579119106be08d811700c30184049419b822e396408d4197862e1cca0a7c3d307be2482058c4e5028202c428281af032e130c233814e832f135c0cb85e90e91065e24f84670982136434c862f032e2404148859311d20a5c18a8e48832f127c57382e109d9053e2bd833509861a5c66486c103fa178a058c141075202c40cb814f0642135c05885f311f222244e78a870d32099c30b82d9170d053e058827f11f222244ba84ff139d02c605883d7042206bc4498851111a0cb424d814e816306cc14880bf0aca33e45568583037602c40cd825d11ad) (ReplayFast.packedGroup 6 0xfbc59941a7940624a40948ac1175e295409d8411082609520ccc47b1866082c2b7845708d22954113828500a9021672583191976073425585cb0d6a1b0471c8db9033232ec0c181cd1c4a02120ccc1a7121d02a607581e9033102166dc8e39058a021442988a10b4a39e43638603039e226a042cdb909560c6471c80a9010a231419a8cf51d161ad2042c587010902a66dc80a910bd06e62588000823b060c0e68cbb05b617142f4822f058608c408e41059a2234740dc8104846338941e3422f8b8a345208ec0030772116c08e8d2e839b171465d813b0ade08bc11881cd07620aa415d83a8855332ec2e283b10ade04ec0958bd681db0cf40768c690552144215dc12917ad08c61178cbb000608c425782899d0e139a118c5c50ade04ec1d883b91c9a0ffa117c5c50bd207360c18e39197612ac16281cd045e32ec11886b50d7a1b04302828906562432144c32b1cea2832118ccf51c962432117ce3910ba227c69483551185073671c85851c8a1ad435d86c10c060bc400184af0b7a112422584e109a2217c73a88c483830cd401a41b7836e226401e811a833307340758288830708c41178d9705d638f4067833d05d20af40a181c1063e382c0cc8cbb05760d64671818287a7237c12988f086b30f4c17c825306b10f4e1e988d50b0e0b3463b8e0f18f90f4e68786b50d82094c2c381a711c636e4426854d0ade0b3c63c42bb86ae0aec47383a784a623da1abc9ad061e25b2118c22f1b2e0bac71e80cf067a0ba415e814303820c7c65d823112260aec5094231997608bc6cb82eb0382382c0cc823111b2094c4754231997608bc6cb82eb1c7a033c19e82e9057a050c705823113060aee7498e74846308bc6cb82eb1c7a033c19e82e91a1e1ad466486c11c4d08be1178357067a365c17482bb038e08c41d343c784a60f4a1dfc25308b50e9e08c8263022d0d5e19e8e6a845f08bc22142c385de0c5c1948d8f064d0a2619e82c284770834055823a80930a2412a804919a1091e4198a43048e2942159c46b044e0acc730435382560ea2056c0ad05c50d0616c86808643164c00940579d3a24ec66180570d8905665f38b5702b22f4213ac275169905a6169816884eb06a41c98b4283530e740d441fb98822cd46f78c2c83d711fc5c740138642004a0dac4111be9062e6e18cf88313148c0d6417b85fe106a020c51f06ea335c0204167895e361473b416588ee39a20aec32f031504f60b3847504e9047e75980d681bf115c35440cd859e033204cc5e70e9100ee01d8099016b2c8c076833b000207aa052c0010bd1026600085e90aee00ec04b8e21196100ee01d81b480b70f6c1268438807700042f7800d04520d04076803b1a3a347c05282010466120c038813d041a05ec07f83a7017e3be40ae8d61174e327c5bd8b5700b6026401280df0169029601d800d027a02940008d1d1a4e03b40c48b2301d2047c05e8113077e022c1f7403b801a05940388165078e00042f78ca10ede071c01d846706fa09741fd403b8076095c1ab41d983b207ea0dac577036907ee227824d06a507661218257052d037e06f8614836b00041fc413d879e0f6420a4133879e0f64515400d801a04cc246800d0912052451081fb001a0cfc34d81d9091203a40f8813d036a09244ab448d8efe00320fdc3c9143d04ce12681f0801b05ac2468207026607ec1b1800d07ae0bdc000828319ca2acc1044133891a081c00082830ede04cc1fe448d80020a0c246822104f21b146678d0f09ba07ea246c24d07ad122624487f9063a3acc19d8cbd166207c42468333048626744d08e1912fd12360f88b310676122465e87f9063a3acc19983cf048626a44d68e191305122671c8577078b15346204223808a046a0f8ceb308fa38e459881f103ae112411183c5079e27521e2c5a5079e341c4ec86c5199e33d465d89b68447279c4f183c519ea088a1e2c5a5091907c623e8b311c7205ec00183c5091207c44f185a51cba115c246c6bb0c0616d42c3822289130f3c1e489d0878b279c4ec83c513c11206759846e88fb11f47598e390902223c1e7888a89030cbc16984811aee1b2c30381e6890300d44f1447d9c72270c1e789c6819b131c2d28457019911de7188192838b115c0e2447389de2fe222fcbd117ce056c63d43df955229bc0ac8ab68247112c1ff40d582460f7c16483b902a2117c162800300020da406a825708b5035605f80d482a30544091829b059202341dc44718af20a7a0a8c04d0831048e16982cf0706048c046841882470b4c167838304ce117c1628001040a054475983fb0246336c68785830cfa0d4a0a8c2d307ce0b3c1c1845f01220542236c0010be5119e1798257062d00260048a8c80030024000446580121cf20cac00903290ec600483b088bf0024547445d8012218222dc0091109116600486e088a30024409444f801225f2226c009112910e600489ec885300245314419801220b220ac00914b90ffe00488cc87fb002452943fb801228ea1fac009124d0fc6004891087cf002448e43e380121fa21efc009115d0f6e0048a3e87af002451343d3801226221e6c009103d0ee600488a28753002450a438d801228621c1c00913ed0e060048a1c86f7002446743698012234a1b1c00911710d76004880686b700244da4359801223d21abc0091355))) (q (ReplayFast.packedGroup 6 0x26643078eaf0156291c23a81710bc604942d1805500bb16940e1405589a605ac59283e908d601541d18d4506e203ca020c041065e014c33086c11a36198c6678e671499010619780530cc21b0468d86630c5e036c06c8343064a159473481c30082001406081ab154e08945ed89208083060c2b2832505ee248402e8a470082129476f83ba80bb05ac2688cf9064a2c94125858b07460e8402e80f30b520152029c0db01b200541308d2b19c21f7c4188d771e0220dc02985650a02337207ac1a901b6036407a82610fbd03d60e3833d01b20cbc1a1800315ee079c0e1866102a61b042cc8d1b13f603d452041a981b234aa06dc0d91a56331404880db159206a206dc2c904ae25fa06cc0db01b214ec169800281b7003406c891f0792248206cc257061600340db825d0626093406c88ed10ae237447d80bf058e0804677890681b30c2c19781b71aee1b14172831304ae03fc1a18cc71276036c06c82b105a622ec26a821110f906de12b82f7001a266449081df049a274c1088e5f19ca38cc526866104ee27ea0c1c183042a0d0c0264183836e3acc0c141b780020a0c1b1830d028e0ff20c1c00105060fd41a180d5030506a65398a7d061225fa0d3c2d30a75067e267833519921b046ac85e31cf2050c2d18055038506664ec8a29006220da0c1c30d057105f623f8efc825f05f41dc812f07fd05f6094835282f308ec4d2417782be13120aec52716ed051e26385a505a6057209ac46b1ced04b61bb8f0706e904760af810b140503b671c803a80ff023401ac135084603b401a807f07c6116408e83cd025a0a640a3835d063e0f341a6826d05c1051e07680350f1d04d603f813501ad047607680350e9103b60a88419002a19843608d77053d00d62f8807f01da114465d83e30bd22b34170829b006a047209ac3e315820a6a08ec25306b903b603f847107c501fe07684190616054403f815d0b4a04d2082c31b0b2d03b614d8cbb079a0b3c076829f1a0e1b1c3018eb301ae115c2dd40ed8b4a047a02bc4ab032e015a054c31106160e0a03fc4cb053d00d62f3800104be00d470580ec806b179c000807f063e0d1c01a83e3049211440548ad881db0924228403580020c9419b834b079a0b3c75983070b4a00d401583330546014c22840e785b6025c78587f8815f06a413a40a589e62c22042c20b1ba500c602183391d4238e404285a3015e03b42578031014a0aac15180b5019e077c0738361020a1a8412988e6820b1a8447b40a58062010c05780a506723a8471c80850b4632ec705834b06ae0c1468386c50d8e18bc301810511ee24fc16681470b1226bc6dc81a7110d04160db830f10ea0b3c094820f17d503b619c804301da02947508003059e382c2b68c0c81db02bc052833900863a8471c80850b460b6c001810511ce25a41888129095203b2082c0af0006021415582db014a0ce40218ea10b4632ec1888129020a186407686c50d422b64254862f019e15b44d3817103922f8a082c33900863a8471c83a7010a0aac16d804306723a8471c8cbb1a461a746888db9033103b630c8b8d0d89039e19c85390d3a347468f8e8503fa0d2435840b58466160411b4031810a0ce401840af867202140578031838e0b6c3fc8de105d6147474780e71a3a35c401840af810a0ce405a831d0402382c15581df046a02bc68e817c816b02942c380431c7202142d185c70d6a1b0430c8d0707a502be19c823508c237ea052ccbb015e010c71c80a50672021416d88d905460aac05a834904a623ac6918d1d1a3e14e40ef81fd0d6102d665d83391cc60d441758105046902be042804306723a842d18cbb015e18643628ccf016a343c45240b5810a168c65d804306723a8405280af0c321b1466786c1062a0b14687811d038102be02183391d4232ec057820110f203b405a40af810a0294155833903fe08ca052ccbb00860ce47058ea11c7202142d180a5122623ac68786b50d82341c48540a59976010c70583391d4202142d180a5114a02bc43c40a59976010c19c834b060a382c75080a501da397c08ec62d0d6a2b9c6878db9142d03b64c5813f15fe261205acac1130d029665d804306720d2c1758ea1010a168c57080a50d72033c34e8238814b392c50d4043814a08bc02140a5814a010c04285a3016a0c64255803b0b961bec17c40b5816a010c255831919760efc712873307e102960528dbc815f1bec68740438002010c17782db038e02142d183390ff2378417581430a3a14440678f0d0519010e65d8001070202142d1833900860bac18e835b033e02bc16084cb02f20aac0768233051a033c72840af80860c740e9800119760e040428e1f1c520f0427e82b705560da4165856a8087074c0008cbb0702021419c834b06d20aac15682a302522c8c146804305fa02bc27e8ad31ade0f02057c51b1bc9010e0e983810622168c6ba85330ca2010c1ad8be3015e05c2042c085000204740c182db05de32ec19c81cf06b60c740bb41cf84a60bba0e0c1c11435069e0e089b282ef077c0548d231a2234746ba8e7d09f902a6100836b02ee0a92042c08501520ce475088bb079e23220ccc56f027601bc5e740a983060b6c19c8ea1010a153471c8cbb0332069c0548db902762ebc0e6c1290256285a054c18305b615340548c410d4630a41c783951836) (q (ReplayFast.packedGroup 6 0x2ae42c785cf00c215dc040818d19590206574800d1e26031c69081ed0886087a030c00100da017c0f581b901760c9401e808b015e107455c8593032236ea02fc06d0116022402f819100c1017e03680bb013a00042bb80dd064a00f404580af011206e404085cf0146030402f80db043903760368325043e036e0638c4081031124192803d001a036400181b90bb6160c0408132813b01b4044808b007a06e400083250b7e0804101873f07d605ec26d84d31a7e03f404e811681b31e9400040bb8372000405d85e7051102ee036803d000602ec006406180be152c08b403d80da00043a8818b04fd004e0dc83250bbe01b40098061007a0c82009c2190025018608b86d700c1028e00084db03be16fc2028213030209140518116817701cc09983d9079e05a452c40b7838e0cf41b3406d823201b4075811b0322017a036c0d9017602dc07e806d003f007c00640b7816e046a05dc00101ca046c05d81a281b3046c06c832503720ecc2ef40d98a46046c05f80bb06ed012e025800c81930f64006408185a61abc00a401f803e0202060c3eb084102be361818906ed02ae000807e815306e4258807e814b0df4006409984b2097c18b4085811a021412f80e7064d021604680ff01520e0c04283f102a2251c1484085811a0e0c57b8eb3071902065978395182d01ee03d800c80eb02bc006406b873e003202bc43108f210ba02ac4c901dd010e234800c808304c41d6401b88020eda006c01b0082003441183d5144100be16784570b4a131c017400d8082006c0068055008628a202ac0410036229c00d8041001a245402a8ac11449015600d804100aa287c1e48a2080ab006c02083d7001a245419a8a211a3615e436289c30c5e08444c6835f1b72288a021c4ab0632006c02087331229006e021806b1b7232ec042805700ea006c44d88150f0625fc25c854d00aa253202bc01b010a042c021805709a6020473b84490252161c0068cf50f961dd435d887d0c060c741a787f910d90216021805709a6020473b84491662030478281431176021450182cf0b4a04f2042c04300ae2cc4040800d1a26134c73b806b067605ac18d82dd17222a2417b826708050206021805716620cec00d800301022914254868f140632f44b2854d001a015441b40818006010c02b8b3100360cac27580a700ea05e40508081102a20bc10d8e5d162a202a040c01b00ae000c195833b0afa27e465e825f12bd01d6006805680d7010c02b84d3003601ac03a84a3010211bc73b8a430afa003441940819d66015a03ac04300ae134c00184811ced01ae035804300ae2cc419d801b117629441af81731342029c10d8cbd13b209244b2406b8086015c598856f02be04ec06c405780861e9402b801b00860214188832b0d1e375409482cf095229440b88a45014e01d40df89a1063a02644ec8339040234c4035821d033a0204132827b0cb218ac079818f09a2150c159409980ea29c404c407580ae006c042832b0d1e12a45228dd514a20b3c0948099008601040cc833100ea2c7452a4085810a026400d8043023a280c0558815006226dc4fd80dd014902ae042801b1406047404c804313f6034c052c6a10b4a04fc4ff40578132015c3e580fb1165015e37b804301fe00c444580570f4a22ea042c099010a029415788ba814b026404280a500360cdc16b82af1a0a29441af89a0810b010c0168084814b02643a482d7066e0abc02185e70156029452240ab8086179c00d86291a0a2682052c0430bce22ec560807514a9026604c892910ae006c1958907063613ac05380a511f60ce401887df0eea23b467882011a62077c0f0821c814b215c00d809912520cac483833705ae341412188ec8133215c00d80430bce0264483836d12460d7c476825b0109026602185e710ae006c188868f025212a40b8891f091623b405587df0062021200dc04301b6006c0528b31120e010c04c801a814b036c3168cc9014a00c40648815161a27ea064c62f047d029600d80858192010a00dc0db0c5a1b0404280a5026a006c48389211a36079472a401b81ea036c3168cc90c5e010c00d813f047e27fa09ac08501ea036c31780a515fe248c11f89fc814b021406d862f140608fc49440859d66003431686850086030478281430326021425684af048d0216021862d01ea03042d28f050286115c34284c7085a0f9401582b7055a02943608acb02920bdc269833b14ea19c40b586350d7e367c24a84810146008409a8a8907420dc470585690776052c53b8573020a021209ac33b0ce2028c1c88e6713b103d631a86bf1cce22ea06dc0430c62110406d8dd901e63bdc2c186030c5a1b0459880f5026a39e445b413581b6010c31884411bb203cc3018ef70b062cc407a862d0d82332400d8e75149103d642b81c5124903ce02188bb14aa115c2838143028a3c1449440db8c6a1afc31686c10086036c2f38cf51d6624a473a8a4c81b709bc0bb8e370085036636e8bb48087036410a800d07ea00041418043040e0d8c712820906360b5c13386170c7235a411040d986c603fc0ca80d91c4a0a0a06cc31f0ff2097c16a40c1801a028203ac4d10269015604a80751665014e16c82408083097406c804104c21fb2020c32f01ea036c02986610cc61b043178d1b00820c2c17b80d9065e060c1a189211062) (ReplayFast.packedGroup 6 0x3fc04e85e9063e1fe412f82f880c7013407f809d14e217a40318085063e0c443fc809901fe02742f4831f0ff2023412f80a901660c8a054c0ff013a17c42f4831f04be1fe40568cff02e1021e34e8086814710ec03540919a3a32b203fc00100f20a2c2a240798a9a0004690405580aa205c051807f0fc2015440b807905a21fbc048824d101901e603f87e106160d0c01a8a730cc2198c0cf862f10722b9c001405580aa209403c822b107101e601a807f0fc2015403c882480ab000c19b8e2500aa20ea03fceb301ae02a440b8003006a01fc4128f0502862cc4066883a815301fc051ccbb104901fe0018af7023d00ee3e1803b0ffa0b4c40184cb0a4101e606d8a7c807700ec404833700ab0c7c74f8034807700ec06b8eb30fb20abc3fd8e250f8500ee01d87fd00aa32ec3fd40558f860b3c22b8079006a01fc4048b3100aa1f6203fc079059e037a03cc0350b06161c77b880880772bdc3e1402f818600ec03c803500fe119418f84b50bbe160c054808500c60c44759802f014502a605480788187030c01d80dd013200d206ec0c3007600d404e84e904be0592061c0e700f300ec03c40a99d6600b203fc03b00fe04ec0978eb30282166c0918280808312bc70040398a9a00042a240378a0635ca014c6ab0bd606b41738cfa803313bc14e4015983a03bc61540018002145428c801518420eea00ac019019200a400a81350192095c51540298002032428d85190a2a145c1068bf5189600dc60e4015802a263a00cc001026a032428d85190a2a145c014841504aa0b6c00c8003027607745e9840b071500a609a80c914b613bc27980e080333b8465e4001826a04cc28b8029000200d477b88428003032400c8039000210a201cc019005204d406485171dee297a00cc029026a146c28c85150a2e13bc1dd8ef900723bdc14e8d1d003207b406e823704e6279a014c135026600a401a803980020b02014c135019204cc17b85190a2a145c2778173104e00a422383b70bf60eec24983a3108633e405480c31dce010440c80391a9e20f42c48148805320ec258802904ae20020b9c1350192146428a85170306175c0b94183830617ac28a8517002606b41758d1d026a0d9412b824d12f1060e09a85150a2e081400981ad13220bac68e8365026a090c4e3417394be111c3d94019803203bc07a8b3c8033320c0988b44801f006420484ef02e6003c6a7417d82fa2cca0c0cb4f026203d46528c8b1bd232620bec131183505ee5ad8cb101ea3bcc650417982f203bc07a8b4082f32d2c0988c8682ef04c45a9415f8b4a39a472085b48293052464280f5167d0526098815e81d3134c73b833f01d2061c2378149039505ce278836f074904a60948c8d02622d42094c0af023a2d0207ecc2501ef03bc61840b7983603bc61440ab81fa16ea040c0010069018e094808480af02940858056805b020400180631e0a04d442d802d110208f472588c8805b04d4055802d1192343c25586bd0c0a3abc01887ce805b04d4055802d04b21f3a055c243111d020665d83b9010202ac1b4845b052a342c13c844d006200d412880e7065102ae040845b0002096401a40818102000c1b48001006a02ac059824f089902061bd8081006211341998cbb1c320ee2040c0350b8a1192031c063026a0a52031c00300c6020411e80a1018e00c40b94081866e3a84050888311a2031c255819710bd018e0bb81350f9e018c0b58259110202dc35a86c101ee382c15082f7010103de565888e816f2cc473388c880c704d40bb87cf03762ca40bb8063011e025428182db067619c41a580f705d602dc6604177826a031c19b803119763a8425388c91c322272023c047023105ce05f8047022d01861808061111105a609981350f9d059617183cb054d05865cf80f31735057e0778b4882af05f42224151800a0de20a7cae912c204620a5cc2501de052c6234015802a098440040db833e198200ac00305a60d0c00a86610d82093406d88ef1cea268a04dc14f1232026c47984b902a1026e04d82590fc90546470809b04be1f9204dc09b11e6053c0a889188137004c04d8919006224040ab824911c1055e009809b097224620a8c243006224020a7c1610136004c13087e4813724cc197825711e60934480820104c209743f288e1013602fc677890d150621720a5cef3186104fe09a8826827b0174015413789ce39dc24284af02ce08b42e7841f0a3d01e60268034801b01e40064135879e0032099c3e1001904c61cc800c823b0e74006410b88aa003207ec453001903d61ca800c81e70e4c00640ef871e0032075c37f0019021e17d808681cb0cbc0b240dd8222055a06dc47d0075036628c8d7a818f122401d40c183e200ea016c02d000102a60548ee48023004409b40bb8486095c4e540af872e0032051c30703863a8c050409d829e00d2040c201063a0ce4181407780ee0032036c3d10019018618081bc80bf022c0448020807b3c4c0064013807a000403683250b7e02ec06c805f00c208041ee81df0aa602042e7801315722fc42a740138176017c030820107ba02042e780d90b7e0c940ef8553007a000c051854d002614b4605408181b2017c03082010b7e0c9405d81df0aa600f4001836d0a5a153460540618aee0f1402fc001017636e401e806d064a022c057805f09ce)))) (q (q (ReplayFast.packedGroup 6 0x21a037c06f02662082037c06f114a031c05689131582286a037c13b114a07342b78bb500de08a4452813b039a2ecc2858bae80df270403780311b1501be4e088a502760734058806f02d6030455580f904b2262a03bc5a500e301e4015403d95d200f2036c05101f501ae1f6816e80d31c5404e814080cf11bc01a40458c7a3ba2011cb3301ea30a200dc083084d000606e80e10001003600680671bf22cca006c0671bf2010c21e801b036a01140a980230a4e050c034807b001a1efc26781d1020a1f24168809280d3008c00d806900ee04ac3f9406980461f040368870808b2cac07a8bc88087006c237402380ce37e400d811b008a0de427981211c22046417b806900460ad405383b30085019e1c380b68017002c1358d40809305143f1401b8266012400d81350fe201ec3e740498036153404a8b32803b327c07a8b5680370104024801d0096045c17b81df0b9a006a024c1df003a0bdc020854d009202340d74049809604442e6806a808302740a7401d813a053c00e40258232045c0338262803b153405b8041010a06bc6aa82f7012e012c200837709e2032c04f84948037153405b400f810a0de2003c0451752373400d82b4800b00145a980f5193900160b18177000a02ec0578071000e003c63881db00e231c456b8049070e105c5f28c4d003a19243268d530c4601f421180a9086a02746ef82b50a4e2f345bc8c6b1ba2009428684ef034a353c1378ecc80fb012420b8c4d00e231c41c38be5003a193c308809912c210445d28bcd020e01f2024c11d1945003e6f4800782c6323a002c0bb15ae307414780a9001e03fc00380051a9e13e42778373080e012205dcb191616146409340b38cce00ca057cb3d16a63b145ac400f801e17e204ccd51070a13bc0a8404b814e052a021c4ef007232ba01ac04b02922ba402180351866010e021804b17e2039c0a480af0ce600fc04c807902ad02be0b8804300962fc40b6848700a200fc04c80f1077a04441398043009603645f8816d090a37c40c680f1090e01441de80bf0cda336427d80b3022205c405781490d1a02ea059c0b30f3e0d2c54e8da08177005c0a480bb02cd03c6025804301b22fc40b684851be206341da817300c102ee07880ba82e733642e7854d08e610cc10540af8086012c5f8803f013200c411b8111015d05c62988043009603645f8816d090a33646f8416d8086012c0768bf082cf03c44bd41498096010c05480ad01da1c52079c149023a03cc5a5414996a203d464d40f182922bdc4e3404f82da0fac15a404b8086046c025817100ea1aac0c0811d01e62d1a025c09700a23842021c04f0086012c0b38b9f022203c40208ca282cf013c05b8167029e02a402180ed002630d20b3c04f02ce033c08c409980ca1aca027c099009d05c602d80a9029d010e021801682c714d401c40cb85da0bfc011821f0195052e06a814f00c2052c618840f01ea316459c8c4700f206340b1802a82b301cc0ac416f87d611ba020c0410011055e0c682be8083055c0208165016d0106020800882cf0e2405b4165810a1b0a0abc0130071052608583c2828302a404b842a824702840e18123050d04e61a68337197d04de1ea8916823f01440b78cfc809f013c60c80ef184d02be08f80ae8083004c14e400180820002074c0e9000104be2eb8000805300a4000412d82ae0002091c23d0001047e09b8000822717ec00040ff825a0002024c049000103ee742800081e3059c00040ed9cee0002073c1d700010386149800081bf078c00040dd8346000206dc1ad0001035671b800081933c4400040c38f660002060cf05000102d677b8000816719bc00040af9b620002056cdb9000102a62688000814f136c000409d88d6000204bc4ad0001020e26980008103179c000406189ce000202dc4e10001015626f800080a312bc000404f81e602bc60b403581e630a2009c0510026103200bc03501da005c09a8e4b10b5005e01a8031006a03b402780170026218a027c035009e01541f981b310d5015602a88ab1276331c0a180cf067a15240e380b480ab0c2c09c84cf1276331c0788143019e0b146d6404f899e00d400988c9040a331c18581d501e10136041851e806b15dc6208c55009a00d408b804f019e03046618850809f093409a88aa809b000401685e71b7204d408788c3119216146284035800602fc030402f992204c45aa40098266032402a400180020134053804d0102143a000c001009a00d42368c468003000429b803880031534004804d03ea000404085450a6217a463f809701a900262a6800905b60272004c04f009a020402d809d009e0b140178e670d6a1b0400482971d3a0f9a004c02f001233ca053c0310069013e02780a7189e013404085e8814f00bc0268081014e0bbc72582f8814f14540268081014e368c0568568814f1a4c5ba409d809a00d404e80a703ee0bf405480b30432085c0d581130a9609ac2ff40b3809a02045828c67015b15541b240a9813a013401a80a703ee02a410c811a815305d40ec40a7809e05d401782f905e60cb4026808105de00d454b8a9f0c72029c08980cf128a0a9a04ec175009a00d42368c4e809f013404085e9009d026629a829c811b021405b408b9b9a021601f822280c7022c111404d809a0a5401780fb08b90136031802f009a) (q (ReplayFast.packedGroup 5 0x2bdc3df4007800e0044054818d0079004600280070152020c05380370005001e0038011014e000a008c0110025005600280a900b9004e00280a90279004600880a91c9e01d2008c00502d2001405481c302161aac0c04007800a02a4003400f800a20a457b87d0800f0ab409e4005800a003c00380891c0e19146204005800a05f40078d8d0231003e00b8039001e004c0028014801f005c3558005001e03bc60f400f802e003c08d80730d5607ea007c03505ee02f405c8051002e00e43558007001e0044044805f1bba01ac24a83af1891005e00280b6800f15340034011800a007a003c005016e00947018c40800b001c002808502ca02441bb4007806a004400782f7010a123c0268005195a004401a80071a3a3622008c00505ee003c0808c3e800f001c0028022801f00d4054804b00cd001e01a80410032003a002c08b006a153400b8deb013a012c200800500620bdc0428ba9023e001c15a804f02d6017c02383de800f031c0cd40058a9a00140318ba8800b00d401c804b08020bdc008840f013a14dc08f8005025e036c01482ed000e03a40cd4005806a1aac04e85eb000a05ea008c101002500160308003000a03dc00e80111925007600886ab1929001621e807c8007000c0b18c46800703f40028003002301f405480d501861c52001c08d000a068401f809504d2023c7818065000607d400e801100c237cc0368690803b001404a800303ea00fc781808f04d2372c291812d06ee015406b81230219004664f8cb3174e31cc6368bd1006614bc02c4003800a00fc0478065012a023400180d501b207e2001c003000a00fc04780651e0609a404681a117c2040c0308dc3010e05a40a2801117022f2c5e080a501d6038a008c15b18ea320403d8c6e8007001401f808f003a01a40018ba91be60124008401d80a203ec00e8005007e023c008869100ab05a4024c10b194d0076002803f1e0609a4028808f17c237ac09680550022020c024801c811b001401f8527012e035404c8093012a09a40478411002207cc046409983de0252049c005012a07cc22f8168811b00147818be100aa05840418049821204d40248168803b2e8c2128b9c800b00145ab801d000a00e45ab401d8a622d6a002c005003a058c0bc401d803a005c0b4401d97c202346f580c4800b04c40468c93000a000c6f98158800b04c4649801d011a0014706817a800b2c7c00e82f7015210d41d58004811b03cc094808d012604745ab409381e604a4653808d9de602a406a805500a2358a013c0271865004618380a100220db46b64087838602d4050407d8296019a03dc0b31b9d01e615f8da904e2) (ReplayFast.packedGroup 4 0x4d40af839b1085002e00280d708ae16943f587db0b0e009c61c4001800a000c06b85a505ee000400d8005005a035c09a8012800311bc0058001001a2ba40b18d430a7e00ba006c071016d0006003816b06e210041d580008017001402182db066e002c01b80710045000e00c82f700060204006801d05b601fc04e8cbb00290076002809d0a9a025400a831b04ce0b5c17a815d0145005600281d100390036003809d029a055421f8437023e008400a854d0019005600280810972007c0e880150039007e16d83370636099c27b8d6b02ba04546e28112803b00146c5856f02762f3a00ac00501021aac0878cbb1b1604ec5ea4003800a02743a48003087e04ec0e88bd10072153429b80148033001c076401780ae1a2c055401585b604e2008c335000a0cbc3ee4007800a001c054801101420c7c19b830706a1004e56087e28023004405380a90b4a00ac34e8c548023001c054802d0b4a00ac34e8457186d001e00280110152070c56080050032007400a801300220cd40038083097618641a286c90c7a05fc12e8143002e071c3e080d310e1007600280110152070c0418ac101a10066008801515c20014008833501521ffc0e14017815201e2009c0050152033c00881b103850046008808304c204da008c0050152070c09f80050106))) (q (ReplayFast.packedGroup 3 0x2e0028169000a0004005800d061a02740a380d6801b001404e80d700022bdc3eb400b800a000400587d705be2112005c0050002002c01d8011001a1f44571812504ba0d043e04011800a118a006c005001600ec0008aff00a609743f9400b84ae0002001c005000600041a1800b04ba0fdc13e8cc50f81002e00181a70001000e00280010686000c0e1809d00221efc536809a8007001400083430022000c56a87be800700040028e83026a1b2402287ce8003001409f8007000a000c06b802d0b4a115c00080df19760034005801b0286004c421806f059e005a009c005000e033418c84e30192206a006c005066a) (q (ReplayFast.packedGroup 1 0x475980028003001406b800b000600041a1801b02860394007400b800a000c04e80d7001637b419f818500ee02da005c0050002002c67c82570075) (ReplayFast.packedGroup 0 0x133000a0024003805100b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20516 : (runProg 6 (evenMask 217) (s20516,get4 s20516 0) p20516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h63 h64 h76 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s20516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4804,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R Z5612 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2164,(R (R (R Z7417 u16 16) u52 52) u80 80),Z2164,Z2164⟩,Z3331⟩,⟨⟨Z164,(R (R Z4958 u76 76) u103 103),Z164,Z164⟩,⟨Z1333,Z6034,Z1333,Z1333⟩,⟨(R u109 Z2315 109),(R Z7731 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3710⟩,⟨⟨(R u24 Z356 24),Z5228,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1497 93),(R Z6510 u52 52),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2515 113),(R Z4094 u76 76)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5434,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1788,(R Z7052 u64 64),Z1788,Z1788⟩,Z2942,Z4546⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4836,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),(R (R Z5709 u100 100) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2187,(R (R Z7450 u16 16) u80 80),Z2187,Z2187⟩,Z3424⟩,⟨⟨(R u65 Z232 65),(R Z4985 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u91 Z1389 91),Z6130,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2334 45),(R (R Z7793 u55 55) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3823⟩,⟨⟨(R u65 Z447 65),(R (R Z5269 u100 100) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),(R (R Z6672 u52 52) u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2555 113),Z4247⟩,⟨⟨Z904,(R Z5471 u100 100),Z904,Z904⟩,⟨(R u109 Z1905 109),(R Z7154 u55 55),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2998 u124 124),Z4595⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4878 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1204 24),(R (R Z5753 u100 100) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2235,(R (R (R (R Z7475 u16 16) u52 52) u55 55) u80 80),Z2235,Z2235⟩,Z3489⟩,⟨⟨Z292,(R Z5027 u76 76),Z292,Z292⟩,⟨(R u91 Z1411 91),(R Z6270 u52 52),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u63 (R u45 Z2385 45) 63),Z3880⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5329,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1593 93),(R Z6847 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2616 113),(R Z4338 u103 103)⟩,⟨⟨(R Z957 u27 27),Z5519,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1976 u104 104),(R Z7226 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4932 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5802,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2257,Z7522,Z2257,Z2257⟩,Z3614⟩,⟨⟨Z323,Z5201,Z323,Z323⟩,⟨(R u29 Z1468 29),Z6350,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2483 u80 80) u104 104),Z4029⟩,⟨⟨Z580,(R Z5376 u100 100),Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6902 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2778,Z4415⟩,⟨⟨(R u24 Z1001 24),Z5557,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5620,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2171,(R (R Z7435 u16 16) u80 80),Z2171,Z2171⟩,Z3341⟩,⟨⟨Z173,(R Z4968 u76 76),Z173,Z173⟩,⟨Z1346,Z6046,Z1346,Z1346⟩,⟨(R u109 Z2320 109),(R Z7748 u52 52),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3719⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z5238,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R u29 Z1502 29),(R Z6548 u52 52),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2519 113),(R Z4115 u76 76)⟩,⟨⟨(R Z774 u80 80),Z5438,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z7078 u16 16) u55 55) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u60 Z2962 60),(R (R Z4559 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4852,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R Z5715 u100 100),Z1148,Z1148⟩,⟨Z2210,(R (R (R Z7455 u16 16) u52 52) u80 80),Z2210,Z2210⟩,Z3434⟩,⟨⟨(R u14 Z255 14),(R Z5003 u76 76),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u91 Z1394 91),(R (R Z6174 u16 16) u80 80),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7829 u55 55) u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3860⟩,⟨⟨(R u14 Z471 14),(R Z5275 u100 100),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1553,(R (R Z6733 u16 16) u80 80),Z1553,Z1553⟩,Z2575,Z4262⟩,⟨⟨Z920,(R Z5482 u103 103),Z920,Z920⟩,⟨(R u40 Z1937 40),(R (R Z7188 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u91 Z3045 91),(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4892,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5762 u100 100) u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2242,(R (R (R (R Z7479 u16 16) u54 54) u55 55) u80 80),Z2242,Z2242⟩,Z3500⟩,⟨⟨(R Z297 u78 78),(R (R Z5034 u76 76) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u60 Z1426 60),(R (R Z6308 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2395 45),Z3885⟩,⟨⟨(R u91 Z550 91),Z5335,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1645,Z6853,Z1645,Z1645⟩,(R (R Z2677 u100 100) u120 120),Z4352⟩,⟨⟨(R u91 Z970 91),Z5535,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z7259 u52 52),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,(R (R Z3181 u61 61) u64 64),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4939 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z5845,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2262 60),(R Z7533 u52 52),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3620⟩,⟨⟨Z331,Z5208,Z331,Z331⟩,⟨(R u93 Z1485 93),Z6368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2487 u80 80) u104 104),(R Z4054 u76 76)⟩,⟨⟨(R Z591 u16 16),Z5388,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1735,(R (R Z6936 u16 16) u80 80),Z1735,Z1735⟩,(R Z2782 u120 120),Z4443⟩,⟨⟨Z1019,Z5572,Z1019,Z1019⟩,⟨(R u109 Z2110 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z5627 u103 103),Z1128,Z1128⟩,⟨Z2177,(R (R Z7441 u16 16) u80 80),Z2177,Z2177⟩,Z3357⟩,⟨⟨(R Z190 u100 100),(R Z4972 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1353,Z6066,Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R Z7757 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3737⟩,⟨⟨Z380,Z5242,Z380,Z380⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6580 u52 52),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2531 49),Z4210⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,Z7085,Z1822,Z1822⟩,Z2990,(R Z4567 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4860 u100 100) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5723,Z1193,Z1193⟩,⟨Z2214,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2214,Z2214⟩,Z3454⟩,⟨⟨(R u14 Z265 14),(R Z5010 u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u91 Z1401 91),Z6198,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2358 109),(R (R (R Z7839 u52 52) u55 55) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3866⟩,⟨⟨Z483,(R Z5287 u103 103),Z483,Z483⟩,⟨(R u29 Z1567 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2602 113),Z4290⟩,⟨⟨Z926,Z5494,Z926,Z926⟩,⟨Z1967,(R (R (R Z7197 u16 16) u54 54) u80 80),Z1967,Z1967⟩,(R u60 Z3062 60),(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4923 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1213 24),(R Z5772 u100 100),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2249,(R (R (R Z7483 u16 16) u55 55) u80 80),Z2249,Z2249⟩,Z3506⟩,⟨⟨Z308,(R Z5045 u76 76),Z308,Z308⟩,⟨(R u60 Z1431 60),(R (R Z6324 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2409 109),Z3990⟩,⟨⟨Z556,Z5346,Z556,Z556⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6868 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2708 113),(R Z4382 u100 100)⟩,⟨⟨Z985,(R Z5542 u100 100),Z985,Z985⟩,⟨(R u40 Z2037 40),(R (R Z7282 u52 52) u64 64),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3198,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4944 u76 76) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,Z5974,Z1311,Z1311⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z7618 u52 52) u54 54),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3639⟩,⟨⟨Z343,(R Z5214 u103 103),Z343,Z343⟩,⟨(R u93 Z1489 93),Z6406,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2507 113),(R Z4066 u76 76)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5406,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1756,(R (R Z6943 u16 16) u80 80),Z1756,Z1756⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4462⟩,⟨⟨Z1030,Z5599,Z1030,Z1030⟩,⟨Z2136,(R (R Z7404 u16 16) u80 80),Z2136,Z2136⟩,(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z4791 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4830 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5638,Z1140,Z1140⟩,⟨Z2182,(R (R Z7446 u16 16) u80 80),Z2182,Z2182⟩,Z3375⟩,⟨⟨(R u1 Z195 1),(R Z4980 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,(R (R Z6110 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u45 Z2330 45),(R Z7778 u55 55),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3759⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5261,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6656 u52 52) u54 54),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2551 113),Z4226⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5465 u100 100) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1831 40),Z7092,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R Z2994 u124 124),(R Z4583 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4869,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),Z5733,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2222,(R (R Z7471 u16 16) u80 80),Z2222,Z2222⟩,Z3462⟩,⟨⟨Z277,(R (R Z5016 u76 76) u100 100),Z277,Z277⟩,⟨(R u91 Z1407 91),Z6238,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R Z2381 u78 78),Z3875⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5317 u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1581 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2612 113),Z4318⟩,⟨⟨Z931,Z5512,Z931,Z931⟩,⟨(R Z1972 u104 104),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R u60 Z3075 60) u64 64),Z4667⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4928 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5789 u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2253,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2253,Z2253⟩,Z3569⟩,⟨⟨Z315,Z5195,Z315,Z315⟩,⟨(R u91 Z1441 91),(R (R (R Z6334 u16 16) u55 55) u80 80),(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R (R Z2458 u16 16) u64 64),Z4015⟩,⟨⟨Z567,Z5367,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6874 u54 54) u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2768,(R Z4391 u103 103)⟩,⟨⟨(R u24 Z994 24),(R Z5549 u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z7292 u64 64),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3206,Z4769⟩⟩,⟨⟨⟨Z160,(R Z4953 u76 76),Z160,Z160⟩,⟨Z1327,(R Z6008 u52 52),Z1327,Z1327⟩,⟨(R u45 Z2302 45),(R Z7720 u52 52),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3645⟩,⟨⟨(R Z350 u103 103),Z5224,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1493 93),(R Z6434 u55 55),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2511 113),(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5423 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1762 u100 100),(R (R Z7022 u52 52) u54 54),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),Z4530⟩,⟨⟨(R Z1037 u88 88),(R Z5608 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2156,(R (R Z7408 u16 16) u80 80),Z2156,Z2156⟩,Z3320,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4805 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z5615 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2165,(R (R (R Z7419 u16 16) u55 55) u80 80),Z2165,Z2165⟩,Z3333⟩,⟨⟨Z165,(R Z4960 u76 76),Z165,Z165⟩,⟨Z1335,Z6038,Z1335,Z1335⟩,⟨(R u109 Z2317 109),(R Z7736 u54 54),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3715⟩,⟨⟨(R u40 Z357 40),Z5229,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1499 93),(R Z6518 u55 55),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2516 113),(R Z4095 u76 76)⟩,⟨⟨(R Z750 u13 13),(R Z5435 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1789,Z7054,Z1789,Z1789⟩,Z2946,(R Z4553 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4849 u100 100),Z35,Z35⟩,⟨(R Z1145 u88 88),(R Z5710 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,(R (R Z7451 u16 16) u80 80),Z2189,Z2189⟩,Z3427⟩,⟨⟨(R u65 Z233 65),(R Z4986 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 Z1390 91),(R Z6146 u52 52),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2335 45),(R (R Z7818 u52 52) u54 54),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3854⟩,⟨⟨Z455,(R Z5270 u100 100),Z455,Z455⟩,⟨(R u93 Z1533 93),(R (R Z6676 u54 54) u55 55),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2556 113),Z4254⟩,⟨⟨Z906,(R Z5473 u103 103),Z906,Z906⟩,⟨(R u109 Z1906 109),(R Z7157 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2999,Z4602⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4881 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5754 u100 100),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2236,(R (R (R Z7476 u16 16) u52 52) u80 80),Z2236,Z2236⟩,Z3495⟩,⟨⟨(R Z294 u78 78),(R (R Z5029 u76 76) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 Z1412 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u45 Z2386 45),Z3881⟩,⟨⟨Z512,(R Z5330 u100 100),Z512,Z512⟩,⟨Z1606,(R Z6850 u52 52),Z1606,Z1606⟩,(R u113 Z2617 113),Z4342⟩,⟨⟨Z959,(R Z5532 u100 100),Z959,Z959⟩,⟨(R u40 Z1984 40),(R Z7243 u54 54),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4935 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1222 24),Z5809,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u60 Z2258 60),Z7524,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3615⟩,⟨⟨Z325,Z5202,Z325,Z325⟩,⟨(R u29 Z1473 29),Z6358,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2484 u80 80),Z4032⟩,⟨⟨Z581,(R Z5377 u100 100),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2779,Z4426⟩,⟨⟨Z1003,(R Z5560 u103 103),Z1003,Z1003⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z7314 u52 52),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4776 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4816 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z5623,Z1091,Z1091⟩,⟨Z2174,(R (R (R Z7438 u16 16) u52 52) u80 80),Z2174,Z2174⟩,Z3351⟩,⟨⟨Z179,(R (R Z4969 u76 76) u100 100),Z179,Z179⟩,⟨Z1347,Z6050,Z1347,Z1347⟩,⟨(R u109 Z2321 109),(R Z7750 u55 55),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3722⟩,⟨⟨(R u24 Z365 24),(R Z5239 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6552 u54 54),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2521 113),Z4190⟩,⟨⟨Z830,Z5441,Z830,Z830⟩,⟨(R Z1815 u100 100),(R (R Z7080 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2978,(R (R Z4560 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4853,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1149 24),(R Z5717 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2211,(R (R (R Z7456 u16 16) u54 54) u80 80),Z2211,Z2211⟩,Z3437⟩,⟨⟨(R u14 Z261 14),(R (R Z5004 u76 76) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u91 Z1395 91),(R (R Z6176 u16 16) u80 80),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7832 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3861⟩,⟨⟨(R u14 Z472 14),(R Z5277 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1555 29),(R Z6758 u52 52),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),Z4263⟩,⟨⟨Z921,(R Z5483 u103 103),Z921,Z921⟩,⟨Z1956,(R (R Z7191 u16 16) u80 80),Z1956,Z1956⟩,(R (R Z3046 u124 124) u127 127),(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4896,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1209 24),(R (R Z5763 u100 100) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u60 Z2245 60),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3501⟩,⟨⟨(R Z298 u78 78),(R Z5036 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1427,(R (R Z6310 u16 16) u80 80),Z1427,Z1427⟩,(R u63 (R u45 Z2396 45) 63),Z3886⟩,⟨⟨Z551,Z5341,Z551,Z551⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6855 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R Z2678 u100 100) u124 124),Z4362⟩,⟨⟨(R u91 Z971 91),Z5536,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u40 Z2034 40),(R Z7264 u64 64),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R (R (R Z3182 u54 54) u61 61) u64 64),(R (R Z4741 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4941 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5855,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2269,(R (R Z7552 u52 52) u54 54),Z2269,Z2269⟩,Z3632⟩,⟨⟨Z332,Z5209,Z332,Z332⟩,⟨(R u93 Z1486 93),(R Z6378 u52 52),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2490 49),(R Z4061 u76 76)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5392 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,(R (R Z6937 u16 16) u80 80),Z1736,Z1736⟩,(R Z2783 u120 120),Z4446⟩,⟨⟨Z1024,Z5575,Z1024,Z1024⟩,⟨(R u109 Z2116 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1131,(R Z5630 u103 103),Z1131,Z1131⟩,⟨Z2178,(R (R Z7442 u16 16) u80 80),Z2178,Z2178⟩,Z3359⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4973 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1354,(R Z6078 u52 52),Z1354,Z1354⟩,⟨(R u109 Z2326 109),(R (R Z7758 u52 52) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3739⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5245,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1507 29),(R Z6586 u55 55),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2532 49),(R Z4215 u100 100)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5458,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1823 40),Z7086,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2991,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4861 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1195 u88 88),(R Z5726 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2215,(R (R (R Z7468 u16 16) u52 52) u80 80),Z2215,Z2215⟩,Z3456⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5013 u76 76) u100 100) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u91 Z1402 91),(R Z6210 u52 52),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u109 Z2360 109),(R (R Z7841 u52 52) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3868⟩,⟨⟨Z495,Z5296,Z495,Z495⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z6787 u16 16) u52 52) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2603 113),Z4296⟩,⟨⟨Z927,Z5497,Z927,Z927⟩,⟨Z1968,(R (R (R Z7198 u16 16) u55 55) u80 80),Z1968,Z1968⟩,(R u60 Z3068 60),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4924 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5774 u100 100),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u60 Z2250 60),(R (R (R Z7484 u16 16) u55 55) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3547⟩,⟨⟨Z309,(R Z5049 u76 76),Z309,Z309⟩,⟨(R u60 Z1432 60),(R (R (R Z6326 u16 16) u52 52) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2412 109),Z3994⟩,⟨⟨(R u91 Z557 91),Z5347,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6869 u52 52) u54 54),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2713 113),(R Z4384 u100 100)⟩,⟨⟨Z989,(R (R Z5543 u100 100) u103 103),Z989,Z989⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z7284 u54 54),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,Z3199,(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4947 u76 76),Z141,Z141⟩,⟨Z1321,Z5978,Z1321,Z1321⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z7622 u52 52) u64 64),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3641⟩,⟨⟨Z347,Z5215,Z347,Z347⟩,⟨(R u93 Z1490 93),Z6410,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2508 113),(R Z4070 u76 76)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5410,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1759 u100 100),(R (R Z6944 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2835 u120 120) u127 127),(R Z4515 u100 100)⟩,⟨⟨Z1031,(R Z5600 u103 103),Z1031,Z1031⟩,⟨Z2144,(R (R (R Z7405 u16 16) u52 52) u80 80),Z2144,Z2144⟩,(R (R Z3316 u120 120) u124 124),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1141,Z5641,Z1141,Z1141⟩,⟨Z2183,(R (R (R Z7447 u16 16) u52 52) u80 80),Z2183,Z2183⟩,Z3382⟩,⟨⟨(R u65 Z221 65),(R (R Z4981 u76 76) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R (R Z6112 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R Z7781 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3762⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5262,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1527 93),(R (R Z6658 u52 52) u55 55),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2552 113),Z4227⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5466 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R Z7139 u52 52),Z1833,Z1833⟩,(R Z2995 u124 124),(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),Z5738,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2223,(R (R Z7472 u16 16) u80 80),Z2223,Z2223⟩,Z3463⟩,⟨⟨Z285,(R (R Z5019 u76 76) u100 100),Z285,Z285⟩,⟨(R u91 Z1408 91),Z6242,(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2382,Z3876⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5318,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1582 93),(R Z6842 u52 52),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2613 113),Z4326⟩,⟨⟨Z932,(R Z5513 u103 103),Z932,Z932⟩,⟨(R Z1973 u104 104),(R Z7209 u52 52),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64),Z4686⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4929 u76 76) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1218 24),(R Z5790 u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u60 Z2254 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3589⟩,⟨⟨Z318,Z5197,Z318,Z318⟩,⟨(R u91 Z1444 91),(R (R (R Z6336 u16 16) u55 55) u80 80),(R u91 Z1444 91),(R u91 Z1444 91)⟩,Z2467,(R Z4019 u103 103)⟩,⟨⟨Z568,Z5368,Z568,Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6880 u55 55) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2769,Z4402⟩,⟨⟨(R u24 Z995 24),(R Z5551 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z7293 u16 16) u80 80),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3207,Z4771⟩⟩,⟨⟨⟨Z161,(R Z4955 u76 76),Z161,Z161⟩,⟨Z1328,(R Z6014 u55 55),Z1328,Z1328⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7722 u52 52) u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3649⟩,⟨⟨(R Z351 u103 103),(R Z5225 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1494 93),Z6442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2512 113),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z724,Z5425,Z724,Z724⟩,⟨Z1763,(R (R Z7026 u52 52) u64 64),Z1763,Z1763⟩,(R (R Z2839 u103 103) u127 127),Z4531⟩,⟨⟨(R Z1038 u88 88),(R (R Z5609 u100 100) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2157,(R (R Z7409 u16 16) u80 80),Z2157,Z2157⟩,Z3321,Z4800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4807,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5618,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2166,(R (R Z7421 u16 16) u80 80),Z2166,Z2166⟩,Z3337⟩,⟨⟨Z166,(R Z4961 u76 76),Z166,Z166⟩,⟨Z1344,(R (R Z6042 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z7738,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3716⟩,⟨⟨(R u24 Z359 24),Z5230,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1500,Z6534,Z1500,Z1500⟩,(R u113 Z2517 113),(R Z4104 u76 76)⟩,⟨⟨(R Z771 u80 80),Z5436,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7068 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u60 Z2958 60),(R Z4555 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4850,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R Z5711 u100 100),Z1146,Z1146⟩,⟨Z2198,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3432⟩,⟨⟨Z244,(R Z4989 u76 76),Z244,Z244⟩,⟨(R u91 Z1391 91),(R Z6154 u55 55),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7819 u52 52) u55 55),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3858⟩,⟨⟨Z459,(R Z5271 u100 100),Z459,Z459⟩,⟨(R u93 Z1535 93),(R Z6690 u55 55),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2557 113),Z4258⟩,⟨⟨Z907,Z5474,Z907,Z907⟩,⟨(R Z1920 u103 103),(R (R Z7158 u52 52) u54 54),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u63 (R u60 Z3005 60) 63),Z4604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4887,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1206 24),(R Z5759 u100 100),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2237,(R (R (R Z7477 u16 16) u52 52) u80 80),Z2237,Z2237⟩,Z3496⟩,⟨⟨(R Z295 u78 78),(R (R Z5030 u76 76) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1413,(R (R Z6298 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2393 45),Z3882⟩,⟨⟨Z519,Z5331,Z519,Z519⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6851 u54 54),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),Z4346⟩,⟨⟨(R Z960 u27 27),Z5533,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u40 Z2031 40),(R Z7244 u55 55),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z3158,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4937 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5830 u103 103),Z1254,Z1254⟩,⟨(R u60 Z2259 60),(R Z7525 u52 52),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3618⟩,⟨⟨Z328,Z5203,Z328,Z328⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6362,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R (R Z2485 u80 80) u104 104),Z4042⟩,⟨⟨Z585,(R Z5380 u100 100),Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6933 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2780,Z4436⟩,⟨⟨(R u24 Z1006 24),(R Z5561 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2083,(R (R Z7383 u52 52) u54 54),Z2083,Z2083⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5625 u103 103),Z1095,Z1095⟩,⟨Z2175,(R (R (R Z7439 u16 16) u54 54) u80 80),Z2175,Z2175⟩,Z3352⟩,⟨⟨(R Z188 u76 76),(R Z4970 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1348,Z6058,Z1348,Z1348⟩,⟨(R u109 Z2322 109),(R Z7753 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3733⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z5240,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R u29 Z1504 29),(R Z6554 u55 55),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2522,Z4194⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5454 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z7082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2979,(R Z4563 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1154 24),Z5719,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2212,(R (R (R Z7457 u16 16) u55 55) u80 80),Z2212,Z2212⟩,Z3451⟩,⟨⟨(R u14 Z262 14),(R Z5006 u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u91 Z1396 91),Z6182,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2356 109),(R (R (R Z7833 u52 52) u54 54) u55 55),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3863⟩,⟨⟨(R u14 Z476 14),Z5279,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1556 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49),Z4270⟩,⟨⟨Z922,(R Z5486 u103 103),Z922,Z922⟩,⟨Z1957,(R (R Z7195 u16 16) u80 80),Z1957,Z1957⟩,(R u60 Z3055 60),(R Z4631 u103 103)⟩⟩,⟨⟨⟨Z87,(R Z4921 u76 76),Z87,Z87⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5766 u100 100) u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2246,(R (R (R Z7481 u16 16) u54 54) u80 80),Z2246,Z2246⟩,Z3503⟩,⟨⟨(R Z299 u78 78),(R Z5037 u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u60 Z1428 60),(R (R Z6314 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2397 45),Z3923⟩,⟨⟨(R u91 Z554 91),(R Z5342 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1654 u88 88),(R Z6863 u52 52),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),Z4370⟩,⟨⟨(R u91 Z979 91),Z5537,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u40 Z2035 40),(R (R Z7278 u52 52) u54 54),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R (R Z3183 u54 54) u61 61),(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4942 u76 76) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5954,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7556 u52 52) u64 64),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3633⟩,⟨⟨Z334,(R Z5212 u100 100),Z334,Z334⟩,⟨(R u93 Z1487 93),(R Z6386 u55 55),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2494 49),(R Z4062 u76 76)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5395 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1737,(R (R Z6939 u16 16) u80 80),Z1737,Z1737⟩,(R Z2784 u120 120),Z4450⟩,⟨⟨Z1025,Z5579,Z1025,Z1025⟩,⟨(R u109 Z2122 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3313 u124 124) u127 127),(R Z4789 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4828 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1138,Z5633,Z1138,Z1138⟩,⟨Z2179,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2179,Z2179⟩,Z3372⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4974 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1355,(R Z6086 u55 55),Z1355,Z1355⟩,⟨(R u109 Z2328 109),(R (R Z7765 u55 55) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3756⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5258 u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6590,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2549 113),(R Z4216 u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5459,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u40 Z1825 40),(R Z7089 u52 52),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2992,(R Z4571 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4863 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R Z5727 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2217,(R (R (R Z7469 u16 16) u54 54) u80 80),Z2217,Z2217⟩,Z3458⟩,⟨⟨Z270,(R (R Z5014 u76 76) u100 100),Z270,Z270⟩,⟨(R u91 Z1404 91),(R Z6218 u55 55),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u109 Z2361 109),Z3873⟩,⟨⟨Z505,Z5305,Z505,Z505⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z6789 u16 16) u55 55) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2604 113),Z4306⟩,⟨⟨Z928,Z5501,Z928,Z928⟩,⟨Z1969,(R (R Z7199 u16 16) u80 80),Z1969,Z1969⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64),Z4656⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4926 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1215 24),(R Z5777 u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2251,(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),Z2251,Z2251⟩,Z3564⟩,⟨⟨Z310,Z5193,Z310,Z310⟩,⟨(R u60 Z1433 60),(R (R (R Z6328 u16 16) u52 52) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2421 109),Z4006⟩,⟨⟨(R u91 Z558 91),Z5350,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6872 u52 52),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2714 113),Z4386⟩,⟨⟨(R u24 Z990 24),(R Z5545 u100 100),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u56 (R u40 Z2040 40) 56),(R Z7287 u55 55),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,Z3202,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4950 u76 76),Z158,Z158⟩,⟨Z1322,Z5990,Z1322,Z1322⟩,⟨(R u45 Z2297 45),(R Z7704 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3642⟩,⟨⟨(R Z348 u103 103),Z5217,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1491 93),Z6414,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2509 113),(R Z4078 u76 76)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5420,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1760 u100 100),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2836 u103 103) u120 120),Z4520⟩,⟨⟨Z1035,Z5602,Z1035,Z1035⟩,⟨Z2151,(R (R (R Z7406 u16 16) u54 54) u80 80),Z2151,Z2151⟩,Z3317,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),Z5645,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2184,(R (R (R Z7448 u16 16) u54 54) u80 80),Z2184,Z2184⟩,Z3385⟩,⟨⟨(R u65 Z226 65),(R (R Z4983 u76 76) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,Z6114,Z1359,Z1359⟩,⟨(R u45 Z2332 45),(R (R Z7782 u52 52) u54 54),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3763⟩,⟨⟨(R u1 Z408 1),Z5263,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1528 93),(R Z6662 u52 52),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2553 113),Z4236⟩,⟨⟨Z883,(R Z5467 u100 100),Z883,Z883⟩,⟨(R u40 Z1836 40),(R Z7144 u64 64),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R Z2996 u124 124),(R Z4591 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4876 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z5741,Z1200,Z1200⟩,⟨Z2224,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2224,Z2224⟩,Z3465⟩,⟨⟨Z286,(R (R Z5021 u76 76) u103 103),Z286,Z286⟩,⟨(R u91 Z1409 91),Z6250,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u45 Z2383 45),Z3878⟩,⟨⟨(R Z509 u76 76),Z5322,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6843 u54 54),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2614 113),(R Z4330 u100 100)⟩,⟨⟨Z933,Z5515,Z933,Z933⟩,⟨(R Z1974 u104 104),(R Z7210 u54 54),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64),Z4704⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4930 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5791 u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2255,Z7492,Z2255,Z2255⟩,Z3591⟩,⟨⟨Z320,(R Z5198 u100 100),Z320,Z320⟩,⟨Z1450,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1450,Z1450⟩,Z2473,(R Z4020 u103 103)⟩,⟨⟨Z573,Z5371,Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6886 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2770,Z4404⟩,⟨⟨Z997,Z5553,Z997,Z997⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z7296 u16 16) u80 80),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,Z3208,Z4773⟩⟩,⟨⟨⟨Z162,(R (R Z4956 u76 76) u100 100),Z162,Z162⟩,⟨Z1329,(R Z6028 u64 64),Z1329,Z1329⟩,⟨(R u109 Z2313 109),(R Z7727 u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3651⟩,⟨⟨(R Z352 u103 103),Z5226,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1495 93),Z6494,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2513 113),(R Z4087 u76 76)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5426,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1770,(R (R Z7038 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2921 113),Z4534⟩,⟨⟨(R Z1040 u88 88),(R Z5610 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2158,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2158,Z2158⟩,Z3323,Z4802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4808,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z5619,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2170,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2170,Z2170⟩,Z3339⟩,⟨⟨Z167,(R Z4964 u76 76),Z167,Z167⟩,⟨Z1345,(R (R Z6044 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u109 Z2319 109),(R Z7740 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3718⟩,⟨⟨(R u40 Z360 40),(R Z5237 u100 100),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1501 29),(R Z6546 u52 52),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2518 113),(R Z4114 u76 76)⟩,⟨⟨(R Z773 u80 80),Z5437,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z7076 u16 16) u52 52) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u60 Z2959 60),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4851 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R Z5712 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2209,(R (R Z7454 u16 16) u80 80),Z2209,Z2209⟩,Z3433⟩,⟨⟨Z247,(R (R Z5002 u76 76) u100 100),Z247,Z247⟩,⟨(R u91 Z1393 91),(R Z6156 u55 55),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2337 45),(R (R Z7822 u52 52) u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3859⟩,⟨⟨(R u14 Z466 14),(R Z5272 u100 100),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1552 u78 78),(R (R Z6716 u16 16) u80 80),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2558 113),Z4261⟩,⟨⟨Z908,Z5479,Z908,Z908⟩,⟨Z1924,(R (R Z7162 u52 52) u64 64),Z1924,Z1924⟩,(R u91 Z3041 91),(R Z4622 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4889,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1207 24),(R (R Z5761 u100 100) u103 103),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2238,(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80),Z2238,Z2238⟩,Z3498⟩,⟨⟨Z296,(R (R Z5031 u76 76) u103 103),Z296,Z296⟩,⟨Z1425,(R (R Z6306 u16 16) u80 80),Z1425,Z1425⟩,(R u63 (R u45 Z2394 45) 63),Z3883⟩,⟨⟨(R Z536 u27 27),(R Z5332 u103 103),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1639,(R Z6852 u55 55),Z1639,Z1639⟩,(R (R Z2676 u120 120) u124 124),Z4350⟩,⟨⟨(R u91 Z967 91),(R Z5534 u103 103),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 Z2032 40),Z7245,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R (R (R Z3180 u54 54) u61 61) u64 64),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4938 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5838,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u60 Z2261 60),Z7532,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3619⟩,⟨⟨Z329,Z5206,Z329,Z329⟩,⟨(R u93 Z1484 93),Z6366,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2486 u80 80) u104 104),Z4043⟩,⟨⟨(R Z588 u16 16),Z5385,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1734,(R (R Z6935 u16 16) u80 80),Z1734,Z1734⟩,(R Z2781 u120 120),Z4442⟩,⟨⟨Z1018,(R Z5564 u103 103),Z1018,Z1018⟩,⟨(R u45 Z2084 45),(R (R Z7387 u52 52) u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3306,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4818 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1107 24),(R Z5626 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2176,(R (R (R Z7440 u16 16) u55 55) u80 80),Z2176,Z2176⟩,Z3353⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4971 u76 76) u103 103),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1352,Z6062,Z1352,Z1352⟩,⟨(R u109 Z2324 109),(R (R Z7754 u52 52) u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3735⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z5241,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u29 Z1505 29),(R Z6578 u52 52),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2530 49),Z4202⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5455,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1819 40),Z7084,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2989,(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4859 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,Z5720,Z1187,Z1187⟩,⟨Z2213,(R (R Z7459 u16 16) u80 80),Z2213,Z2213⟩,Z3452⟩,⟨⟨(R u14 Z264 14),(R Z5007 u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u91 Z1400 91),Z6190,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2357 109),(R (R (R Z7836 u52 52) u54 54) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3864⟩,⟨⟨(R u14 Z478 14),Z5280,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6783 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2591 49),Z4280⟩,⟨⟨Z923,Z5492,Z923,Z923⟩,⟨Z1960,(R (R (R Z7196 u16 16) u52 52) u80 80),Z1960,Z1960⟩,(R u60 Z3056 60),(R Z4642 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4922 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5769 u100 100),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u60 Z2248 60),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3505⟩,⟨⟨Z300,(R Z5042 u76 76),Z300,Z300⟩,⟨(R u60 Z1429 60),(R (R Z6322 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u63 (R u45 Z2398 45) 63),Z3986⟩,⟨⟨(R u91 Z555 91),Z5343,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1655 u80 80),(R Z6865 u55 55),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),Z4378⟩,⟨⟨(R u91 Z980 91),Z5540,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z7280 u52 52),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3195,(R (R Z4743 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4943 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R (R Z5970 u16 16) u80 80),Z1307,Z1307⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z7587 u64 64),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3635⟩,⟨⟨Z340,Z5213,Z340,Z340⟩,⟨(R u93 Z1488 93),Z6394,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2506 113),(R Z4065 u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5403,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,(R (R (R Z6941 u16 16) u54 54) u80 80),Z1755,Z1755⟩,(R Z2786 u120 120),Z4452⟩,⟨⟨Z1029,(R Z5598 u100 100),Z1029,Z1029⟩,⟨Z2133,(R (R Z7402 u16 16) u80 80),Z2133,Z2133⟩,(R (R Z3314 u120 120) u127 127),Z4790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,Z5636,Z1139,Z1139⟩,⟨Z2180,(R (R Z7444 u16 16) u80 80),Z2180,Z2180⟩,Z3373⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4977 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1356,Z6102,Z1356,Z1356⟩,⟨Z2329,(R Z7776 u52 52),Z2329,Z2329⟩,Z3758⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5260 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),(R Z6630 u52 52),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2550 113),(R Z4223 u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1829 40),(R Z7091 u55 55),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z2993 u124 124),(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4866 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),(R Z5730 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2219,(R (R (R Z7470 u16 16) u55 55) u80 80),Z2219,Z2219⟩,Z3460⟩,⟨⟨Z276,(R (R Z5015 u76 76) u100 100),Z276,Z276⟩,⟨(R u91 Z1406 91),(R (R Z6234 u16 16) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u109 Z2363 109),Z3874⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5313,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z6791 u16 16) u80 80),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u113 Z2605 113),Z4314⟩,⟨⟨Z930,(R Z5511 u100 100),Z930,Z930⟩,⟨(R Z1971 u104 104),(R (R Z7200 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64),Z4666⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4927 u76 76) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5781 u100 100),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u60 Z2252 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3566⟩,⟨⟨Z314,Z5194,Z314,Z314⟩,⟨(R u91 Z1440 91),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,Z2435,(R Z4012 u100 100)⟩,⟨⟨(R Z560 u76 76),(R Z5363 u100 100),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6873 u52 52) u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2719 113),(R Z4390 u103 103)⟩,⟨⟨Z992,(R Z5546 u100 100),Z992,Z992⟩,⟨(R u40 Z2041 40),(R Z7291 u64 64),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3205,(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4952 u76 76),Z159,Z159⟩,⟨Z1323,(R Z6006 u52 52),Z1323,Z1323⟩,⟨(R u45 Z2298 45),(R (R Z7719 u52 52) u55 55),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3644⟩,⟨⟨(R Z349 u103 103),Z5220,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1492 93),(R Z6426 u52 52),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2510 113),(R (R Z4081 u76 76) u100 100)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5422,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1761 u100 100),Z6950,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z4523 u103 103)⟩,⟨⟨(R Z1036 u88 88),Z5603,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2152,(R (R (R Z7407 u16 16) u55 55) u80 80),Z2152,Z2152⟩,Z3319,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),(R Z5708 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2185,(R (R (R Z7449 u16 16) u55 55) u80 80),Z2185,Z2185⟩,Z3417⟩,⟨⟨(R u65 Z227 65),(R Z4984 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1388 91),Z6126,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7786 u52 52) u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3764⟩,⟨⟨(R u65 Z434 65),(R Z5268 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1530 93),(R (R Z6670 u52 52) u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2554 113),Z4246⟩,⟨⟨Z894,(R Z5468 u100 100),Z894,Z894⟩,⟨(R u45 Z1873 45),(R Z7152 u52 52),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2997,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4877 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1203 24),Z5745,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2225,(R (R (R (R Z7474 u16 16) u52 52) u54 54) u80 80),Z2225,Z2225⟩,Z3488⟩,⟨⟨Z289,(R Z5024 u76 76),Z289,Z289⟩,⟨(R u91 Z1410 91),Z6258,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u45 Z2384 45),Z3879⟩,⟨⟨(R Z510 u78 78),Z5325,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6845,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2615 113),(R Z4332 u100 100)⟩,⟨⟨Z934,Z5516,Z934,Z934⟩,⟨Z1975,(R Z7221 u52 52),Z1975,Z1975⟩,(R u109 (R u93 Z3141 93) 109),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4931 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5794 u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u60 Z2256 60),(R Z7516 u52 52),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3613⟩,⟨⟨Z321,(R Z5200 u103 103),Z321,Z321⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R Z2482 u104 104),Z4025⟩,⟨⟨Z579,(R Z5373 u100 100),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6900 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2777,Z4414⟩,⟨⟨(R u24 Z1000 24),Z5554,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R (R Z7305 u16 16) u80 80),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3209,(R Z4774 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4957 u76 76),Z163,Z163⟩,⟨Z1330,Z6030,Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R (R Z7729 u55 55) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3707⟩,⟨⟨Z353,(R Z5227 u103 103),Z353,Z353⟩,⟨(R u93 Z1496 93),Z6498,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2514 113),(R (R Z4091 u76 76) u103 103)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5433 u100 100),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1773,Z7039,Z1773,Z1773⟩,(R u113 Z2928 113),Z4536⟩,⟨⟨(R Z1041 u88 88),(R Z5611 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2159,(R (R Z7412 u16 16) u80 80),Z2159,Z2159⟩,Z3328,(R Z4803 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20516 ok20516)
