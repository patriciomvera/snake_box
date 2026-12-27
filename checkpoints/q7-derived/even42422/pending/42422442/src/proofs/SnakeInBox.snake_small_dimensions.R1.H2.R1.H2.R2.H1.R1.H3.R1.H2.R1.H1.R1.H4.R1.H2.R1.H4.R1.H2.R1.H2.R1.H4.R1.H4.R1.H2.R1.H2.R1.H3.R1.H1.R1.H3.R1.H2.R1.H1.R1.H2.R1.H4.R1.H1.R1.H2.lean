import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s26785 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551552344080) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 9298059833138968330294) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544200349672228290580) (lf 118757322850326) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 132506990739632)) (node (node (lf 110512261111943) (lf 1135019269370642508) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702591025301) (lf 1130533257969762312) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 1062957276547874884) (lf 1728715) (lf 1728715)) (lf 9372063017957968232630)) (node (node (lf 12282159251) (lf 1135006070465789968) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 1130533263338471512) (lf 175926223028284) (lf 175926223028284)) (lf 9003074085041038983332) (lf 3547567)) (node (node (lf 127005875314855) (lf 9298059825442386935848) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296258756) (lf 135249057988616) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 68727060930605) (lf 3490135))) (node (node (node (lf 1597587) (lf 95668450885678) (lf 1597587) (lf 1597587)) (node (lf 131403519221931) (lf 131948912312384) (lf 131403519221931) (lf 131403519221931)) (node (lf 119311441649815) (lf 8781532974780047196196) (lf 119311441649815) (lf 119311441649815)) (lf 68727329300533)) (node (node (lf 24740152582155) (lf 138546787385379) (lf 24740152582155) (lf 24740152582155)) (node (lf 11437512784544503480342) (lf 16845471756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794719) (lf 8560262136579375169606) (lf 794719) (lf 794719)) (lf 136905775325369)) (node (node (lf 153937533632520) (lf 138546787123216) (lf 153937533632520) (lf 153937533632520)) (node (lf 97926681079912863791333380) (lf 16846323828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577847527) (lf 3195173)) (node (node (lf 1333122667058085896) (lf 9372080988917983051816) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 59928551661581) (lf 9002983962463372509196) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823917) (lf 3342691))) (node (node (node (lf 11074117765) (lf 1144013269854871604) (lf 11074117765) (lf 11074117765)) (node (lf 132503030833321) (lf 963882476886474828) (lf 132503030833321) (lf 132503030833321)) (node (lf 729175) (lf 1044931881714122790) (lf 729175) (lf 729175)) (lf 2023543)) (node (node (lf 3154255887) (lf 1144052852273938499) (lf 3154255887) (lf 3154255887)) (node (lf 136901614280873) (lf 138000521805862) (lf 136901614280873) (lf 136901614280873)) (lf 1876163) (lf 2056435)) (node (node (lf 1351717) (lf 1117010363385823248) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 7969732104954111623176) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 136905372803303) (lf 3408175)) (node (node (lf 8560118009301034123428) (lf 1116987273641721900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449698375) (lf 90169483231246) (lf 7449698375) (lf 7449698375)) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 10134560903) (lf 131952334995520) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 1144050653250650208) (lf 1482805) (lf 1482805)) (node (lf 136354006221000) (lf 972886382975057990) (lf 136354006221000) (lf 136354006221000)) (lf 136905775538359)) (node (node (lf 12013723795) (lf 1116987273641295888) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 138004548485228) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 14093884496544902398014)) (node (node (lf 6641602578041397330052) (lf 783718700582027304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 7969876220142187741192) (lf 48933166948361) (lf 48933166948361)) (lf 9150666052579048063144) (lf 3506497)) (node (node (lf 24741897609229) (lf 918833285130879028) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932433) (lf 11812372500) (lf 7583932433) (lf 7583932433)) (lf 1144046262788341934) (lf 94568939094032)))) (node (node (node (node (lf 1138821) (lf 900812295390167080) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907596) (lf 963870382258569270) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 828753601907441700) (lf 1761367) (lf 1761367)) (lf 16443662515)) (node (node (lf 900812293645844612) (lf 117658683703382) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098979476296319124) (lf 9127026696) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 1098997068683182168) (lf 1810525) (lf 1810525)) (lf 2039929)) (node (node (lf 14429642887) (lf 918834384642424848) (lf 14429642887) (lf 14429642887)) (node (lf 21475369022) (lf 1130533264412213352) (lf 21475369022) (lf 21475369022)) (lf 7047274567) (lf 3293449)) (node (node (lf 127005875298439) (lf 8855355982071061905448) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044953874296258696) (lf 7305649320498383061004) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 68726792233005) (lf 3440987))) (node (node (node (lf 2483101701) (lf 95668451147822) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 918844281589432392) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164759) (lf 8781541981979301953572) (lf 135804116164759) (lf 135804116164759)) (lf 136905641320629)) (node (node (lf 81000834017446539126980612) (lf 139646433230883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 1130531059349127182) (lf 135802102669479) (lf 135802102669479)) (node (lf 1040479) (lf 130856380121176) (lf 1040479) (lf 1040479)) (lf 136904835801273)) (node (node (lf 14765162636) (lf 1080973869248479248) (lf 14765162636) (lf 14765162636)) (node (lf 918844288368394372) (lf 5534662808028219293704) (lf 918844288368394372) (lf 918844288368394372)) (lf 16577781927) (lf 3326245)) (node (node (lf 128104984289447) (lf 9297969755648862617644) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306960629957) (lf 6051207674188580175886) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590605) (lf 3178861))) (node (node (node (lf 13221798021) (lf 107214598307894) (lf 13221798021) (lf 13221798021)) (node (lf 131953275011240) (lf 1135019264605683788) (lf 131953275011240) (lf 131953275011240)) (node (lf 5973401673) (lf 118758396592166) (lf 5973401673) (lf 5973401673)) (lf 69827109511271)) (node (node (lf 11745222795) (lf 900812289282998288) (lf 11745222795) (lf 11745222795)) (node (lf 136351858458792) (lf 16845684774) (lf 136351858458792) (lf 136351858458792)) (lf 1892547) (lf 14020088513050675216444)) (node (node (lf 88255274378863047984037892) (lf 136347495694352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 7969741112153366380552) (lf 57729259987013) (lf 57729259987013)) (lf 136904835915945) (lf 3424565)) (node (node (lf 8560118009301034107016) (lf 819750796135940142) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 925773) (lf 101166882078734) (lf 925773) (lf 925773)) (lf 8523735087) (lf 3441021))) (node (node (node (lf 11208351879) (lf 138546787147840) (lf 11208351879) (lf 11208351879)) (node (lf 11363464594523139899412) (lf 1130481580922486792) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 761939) (lf 1062968271127281752) (lf 761939) (lf 761939)) (lf 136905775440087)) (node (node (lf 1220629) (lf 95661806960656) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 972885277557686299) (lf 4362575925) (lf 4362575925)) (lf 7852564517) (lf 140204511772910)) (node (node (lf 8412526040113556504708) (lf 7896026211044618059816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 7969885227341442498568) (lf 7047028745) (lf 7047028745)) (lf 7449976939) (lf 3227973)) (node (node (lf 11068316684945203691532) (lf 918833286473154612) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 712787) (lf 134150351650836) (lf 712787) (lf 712787)) (lf 7584211053) (lf 4496818192)))) (node (node (node (node (lf 1138823) (lf 92369916264488) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 1135007169977778230) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 101166882258980) (lf 65426780905495) (lf 65426780905495)) (lf 9224480056519836713138)) (node (node (lf 9597722763) (lf 1135024762163740739) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 1130494775330652172) (lf 30239992635415) (lf 30239992635415)) (node (lf 761933) (lf 15973417070) (lf 761933) (lf 761933)) (lf 1693419988264583256)) (node (node (lf 1543675913) (lf 1135007169977434128) (lf 1543675913) (lf 1543675913)) (node (lf 614467) (lf 16846225512) (lf 614467) (lf 614467)) (lf 7449927719) (lf 3162383)) (node (node (lf 8486322021408760414342) (lf 963862685677174824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 91268860657676) (lf 15772246155) (lf 15772246155)) (lf 139104396091627) (lf 3408225))) (node (node (node (lf 2483200005) (lf 1135002774548742190) (lf 2483200005) (lf 2483200005)) (node (lf 792729753094504590) (lf 9150548940839411433544) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8191327264458147414166) (lf 8781623046772594769956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641205941)) (node (node (lf 13758472331) (lf 1117024659922944112) (lf 13758472331) (lf 13758472331)) (node (lf 828762948696850582) (lf 1130538755930636302) (lf 828762948696850582) (lf 828762948696850582)) (lf 1585320401457348696) (lf 9187586568371679461560)) (node (node (lf 14899396750) (lf 963882476215304208) (lf 14899396750) (lf 14899396750)) (node (lf 5839069255) (lf 78074452492296) (lf 5839069255) (lf 5839069255)) (lf 66528037642313) (lf 3309863)) (node (node (lf 101716705222821) (lf 94564442964012) (lf 101716705222821) (lf 101716705222821)) (node (lf 990904631520952460) (lf 6125057700878335901710) (lf 990904631520952460) (lf 990904631520952460)) (lf 9298240007368016167116) (lf 3277173))) (node (node (node (lf 1543577607) (lf 1144014369366499382) (lf 1543577607) (lf 1543577607)) (node (lf 7717953587) (lf 1080981565830070358) (lf 7717953587) (lf 7717953587)) (node (lf 729161) (lf 130854233178222) (lf 729161) (lf 729161)) (lf 69826975260759)) (node (node (lf 1140973581) (lf 1134999473395925008) (lf 1140973581) (lf 1140973581)) (node (lf 499739) (lf 138004279984232) (lf 499739) (lf 499739)) (lf 1925283) (lf 139105000128732)) (node (node (lf 95119098552453) (lf 1135039055815114768) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528713) (lf 972874285662797832) (lf 4899528713) (lf 4899528713)) (lf 132506789388457) (lf 3506487)) (node (node (lf 3154468875) (lf 900815589428756526) (lf 3154468875) (lf 3154468875)) (node (lf 598033) (lf 12349194254) (lf 598033) (lf 598033)) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 13356032135) (lf 109957605818435) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 138000521560072) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608356753915930) (lf 1071984266475061352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421687)) (node (node (lf 12147925139) (lf 1080959575597105168) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 1130537660042870852) (lf 8389107765) (lf 8389107765)) (lf 15638241477) (lf 3162371)) (node (node (lf 88859811120685952419553314) (lf 9371765736944066543656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 110514274869385) (lf 8560262102494514708488) (lf 110514274869385) (lf 110514274869385)) (lf 16040943819) (lf 3293511)) (node (node (lf 11068532865973856010252) (lf 1116991671688233012) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7852417093) (lf 91269531746326) (lf 7852417093) (lf 7852417093)) (lf 132507192107185) (lf 6442737680)))) (node (node (node (node (lf 1204363) (lf 94568939520044) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 1117004865827602496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 891813892295540772) (lf 119311441748167) (lf 119311441748167)) (lf 68727329415221)) (node (node (lf 13624270987) (lf 131954482479200) (lf 13624270987) (lf 13624270987)) (node (lf 11437260579116744491030) (lf 1130522263121756172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810637) (lf 108864805060676) (lf 1810637) (lf 1810637)) (lf 136905775554777)) (node (node (lf 153933104447496) (lf 117653516058640) (lf 153933104447496) (lf 153933104447496)) (node (lf 1663171) (lf 1130537662861443182) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3408153)) (node (node (lf 57727112241189) (lf 1144006672785342504) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755205) (lf 882806691430170636) (lf 6241755205) (lf 6241755205)) (lf 139104127639725) (lf 3514795))) (node (node (node (lf 10000343173) (lf 98966986031156) (lf 10000343173) (lf 10000343173)) (node (lf 1071952929991475342) (lf 1117002666804510792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 127554355527716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1135043461982863540)) (node (node (lf 112711552835717) (lf 1144046259834699888) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107986125593821334) (lf 16845537300) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 106994141370981130044981282) (lf 1024123)) (node (node (lf 1351843) (lf 1135019264605519888) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 9076473698983914684424) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 108807456308923179341512744) (lf 3391789)) (node (node (lf 128105521225897) (lf 8855355984270085161004) (lf 128105521225897) (lf 128105521225897)) (node (lf 1062970472097415308) (lf 7969732108252646506510) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 2617434119) (lf 6442975267) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 1117024657037197408) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 891820490170613828) (lf 8120901705) (lf 8120901705)) (lf 69826975031351)) (node (node (lf 1543675923) (lf 94562295316496) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 138005219508342) (lf 516123) (lf 516123)) (lf 8929278100447367282850) (lf 69826975227999)) (node (node (lf 125905424130181) (lf 1144052852273938448) (lf 125905424130181) (lf 125905424130181)) (node (lf 5973286981) (lf 1071957875511640072) (lf 5973286981) (lf 5973286981)) (lf 136905372803273) (lf 3375425)) (node (node (lf 11745452171) (lf 1116988373153349678) (lf 11745452171) (lf 11745452171)) (node (lf 6510190665) (lf 118756785979406) (lf 6510190665) (lf 6510190665)) (lf 1144046262788374758) (lf 3473791))) (node (node (node (lf 2751602697) (lf 112163273048140) (lf 2751602697) (lf 2751602697)) (node (lf 134702322573477) (lf 891787497707888648) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 15973351534) (lf 2056413) (lf 2056413)) (lf 140204310192311)) (node (node (lf 3691175943) (lf 98960341893136) (lf 3691175943) (lf 3691175943)) (node (lf 8523358271) (lf 16845930564) (lf 8523358271) (lf 8523358271)) (lf 15906676901) (lf 3350935)) (node (node (lf 100617059377319) (lf 7527172394363048755240) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906181) (lf 129751499767816) (lf 128107668906181) (lf 128107668906181)) (lf 1941613) (lf 3391829)) (node (node (lf 130303739125925) (lf 918834384642506806) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973254165) (lf 891813891356016662) (lf 5973254165) (lf 5973254165)) (lf 1085498367919587504) (lf 131952334995472))))) (node (node (node (node (node (lf 155659) (lf 139648916504592) (lf 155659) (lf 155659)) (node (lf 130303739076749) (lf 9371846809433940754486) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262711205908) (lf 127553416003606) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 7986913395)) (node (node (lf 110512261111941) (lf 1144026466477916236) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702322458773) (lf 1130534357481406472) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 13154844740) (lf 2056403) (lf 2056403)) (lf 9150697582724241866934)) (node (node (lf 14429642899) (lf 1144013269854748688) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028284) (lf 1130537661385048152) (lf 175926223028284) (lf 175926223028284)) (lf 1892455) (lf 3178761)) (node (node (lf 100617059360903) (lf 9371846801737359360040) (lf 100617059360903) (lf 100617059360903)) (node (lf 972888033719779464) (lf 6051171644292049518604) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129722466349) (lf 3539287))) (node (node (node (lf 7158066364012550996100) (lf 918829992434565166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 136347495694400) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415255) (lf 7969885242734605287460) (lf 135804250415255) (lf 135804250415255)) (lf 8389566517)) (node (node (lf 24740152582149) (lf 138549404860512) (lf 24740152582149) (lf 24740152582149)) (node (lf 101717107957927) (lf 1130494775464869902) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523620447) (lf 118760544075846) (lf 8523620447) (lf 8523620447)) (lf 136905641238745)) (node (node (lf 1220749) (lf 139646432968720) (lf 1220749) (lf 1220749)) (node (lf 125907840344261) (lf 16846340214) (lf 125907840344261) (lf 125907840344261)) (lf 16040911047) (lf 3227941)) (node (node (lf 1333122667058069512) (lf 783720899605282860) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 130305886871749) (lf 118756651761676) (lf 130305886871749) (lf 130305886871749)) (lf 139104396091597) (lf 3178857))) (node (node (node (lf 13221601413) (lf 100066497396790) (lf 13221601413) (lf 13221601413)) (node (lf 97318457409704) (lf 9371909871923351961676) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526963769431) (lf 11812519974) (lf 66526963769431) (lf 66526963769431)) (lf 69827109511283)) (node (node (lf 3154239499) (lf 1144052856904466556) (lf 3154239499) (lf 3154239499)) (node (lf 101717040857256) (lf 1130511269750145062) (lf 101717040857256) (lf 101717040857256)) (lf 1876131) (lf 2056427)) (node (node (lf 29140078370853) (lf 1135024762163740688) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (lf 132506789404873) (lf 3457327)) (node (node (lf 8560081976655523119240) (lf 1135001672419639340) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449665551) (lf 792724803412082702) (lf 7449665551) (lf 7449665551)) (lf 7584210991) (lf 3375485))) (node (node (node (lf 11208302727) (lf 131948912074816) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 1144052852273938528) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354006221000) (lf 1044943977013116998) (lf 136354006221000) (lf 136354006221000)) (lf 140204444672231)) (node (node (lf 14161207443) (lf 1135001672419213328) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 1507355) (lf 2056371) (lf 2056371)) (lf 7047258149) (lf 14093884496544365527102)) (node (node (lf 8412526040113757855906) (lf 7379508369780556333096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 8560172030501967134728) (lf 57729259970569) (lf 57729259970569)) (lf 8855486620552901755048) (lf 3522881)) (node (node (lf 59926403964965) (lf 98962489475124) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510157841) (lf 12349243412) (lf 6510157841) (lf 6510157841)) (lf 1144045712696983726) (lf 95668450738192)))) (node (node (node (node (lf 1204357) (lf 900827139132686376) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 9150548930943806783542) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254343) (lf 7305658340891777351716) (lf 65426915254343) (lf 65426915254343)) (lf 16577880275)) (node (node (lf 109962438189190) (lf 117654187327555) (lf 109962438189190) (lf 109962438189190)) (node (lf 1098977826827436180) (lf 16845438984) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794717) (lf 14497022040) (lf 794717) (lf 794717)) (lf 66528440393833)) (node (node (lf 14429905047) (lf 100062001020944) (lf 14429905047) (lf 14429905047)) (node (lf 21475369020) (lf 1130534363923857512) (lf 21475369020) (lf 21475369020)) (lf 7047274535) (lf 3178765)) (node (node (lf 6715398561535624495238) (lf 9150503887250951602216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874296242312) (lf 7969732107153134878732) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 110016824881924623630630988) (lf 3490139))) (node (node (node (lf 4630585349) (lf 95663954616366) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 8855355999663247949896) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804653068487) (lf 9076689887159191650340) (lf 135804653068487) (lf 135804653068487)) (lf 139104664576181)) (node (node (lf 9887797121270128132100) (lf 139648916504672) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 1130533258372415502) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 134154915053656) (lf 17114587351) (lf 17114587351)) (lf 1121531563521933528)) (node (node (lf 1237135) (lf 1117002666804314128) (lf 1237135) (lf 1237135)) (node (lf 1026930679425286276) (lf 792711608869699592) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15503777959) (lf 3162407)) (node (node (lf 101716168335497) (lf 7527091331768779194412) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793800333) (lf 828744804337893390) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590573) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 1080963977066709046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 1144026463994642508) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 127554489745446) (lf 8120901719) (lf 8120901719)) (lf 69827109511255)) (node (node (lf 11745222791) (lf 918826688060915728) (lf 11745222791) (lf 11745222791)) (node (lf 516157) (lf 12349472795) (lf 516157) (lf 516157)) (lf 1892515) (lf 14020088513050138345532)) (node (node (lf 88255274414891845003001860) (lf 138546787385360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 91268592222216) (lf 40136939708425) (lf 40136939708425)) (lf 128108608430249) (lf 3522869)) (node (node (lf 1400875) (lf 9371765740242601426990) (lf 1400875) (lf 1400875)) (node (lf 630801) (lf 11812323342) (lf 630801) (lf 630801)) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 13355835527) (lf 139648916504640) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785700) (lf 1130484879457419272) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 761883) (lf 1098997068146311256) (lf 761883) (lf 761883)) (lf 136905775440055)) (node (node (lf 172051) (lf 918829986595848208) (lf 172051) (lf 172051)) (node (lf 4362575917) (lf 1130522266879852612) (lf 4362575917) (lf 4362575917)) (lf 6778560549) (lf 140204511772894)) (node (node (lf 1368103) (lf 819747497601056808) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 8560181037701221892104) (lf 57730333745161) (lf 57730333745161)) (lf 16040960235) (lf 3293509)) (node (node (lf 11068532865973856059428) (lf 9371864822732938641460) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309215443) (lf 7305649325995941199894) (lf 16309215443) (lf 16309215443)) (lf 7584211049) (lf 13086752784)))) (node (node (node (node (lf 1204359) (lf 107213658783784) (lf 1204359) (lf 1204359)) (node (lf 11142112669538808283150) (lf 1144014369366736950) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103367511432038939215151174) (lf 972874287541846052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007157)) (node (node (lf 11476770955) (lf 131948912312355) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 138000521592844) (lf 65424633258023) (lf 65424633258023)) (node (lf 1024093) (lf 16376070260) (lf 1024093) (lf 1024093)) (lf 1693419988264484952)) (node (node (lf 5972877333) (lf 1144014369366392848) (lf 5972877333) (lf 5972877333)) (node (lf 680003) (lf 1130534364192292972) (lf 680003) (lf 680003)) (lf 7986798663) (lf 3457297)) (node (node (lf 8486322024707295297670) (lf 1080956277062631464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 101166882062348) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507057873101) (lf 3440993))) (node (node (node (lf 4630683653) (lf 1144009973803499566) (lf 4630683653) (lf 4630683653)) (node (lf 1071953480082866342) (lf 9298122893429356281928) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9076798002144061571222) (lf 9002983975657512042532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664461493)) (node (node (lf 112711552835723) (lf 1135039058432458864) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107986675685277862) (lf 16845488142) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 843877) (lf 1121531562716496056)) (node (node (lf 1335331) (lf 112156629106704) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 81372987424776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66528037642281) (lf 3326247)) (node (node (lf 97318121808009) (lf 7527172396562072010796) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062962225558880396) (lf 792723703900438542) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9298240007368016167084) (lf 3162487))) (node (node (node (lf 2617319431) (lf 112155286831139) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 1117010363385905238) (lf 12282405043) (lf 12282405043)) (node (lf 991321) (lf 134152768061556) (lf 991321) (lf 991321)) (lf 69826975260727)) (node (node (lf 1140973577) (lf 1144006672784883728) (lf 1140973577) (lf 1140973577)) (node (lf 1007677) (lf 138004548419692) (lf 1007677) (lf 1007677)) (lf 1990851) (lf 139105000063196)) (node (node (lf 125905692598437) (lf 1144046255204073488) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745223) (lf 1044931879700856840) (lf 57730333745223) (lf 57730333745223)) (lf 136904835899593) (lf 3359035)) (node (node (lf 11745468587) (lf 918829987938271278) (lf 11745468587) (lf 11745468587)) (node (lf 925793) (lf 7969885230639977381902) (lf 925793) (lf 925793)) (lf 140203907735727) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 109964249792584) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 138001058430984) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827037) (lf 15570698344) (lf 1827037) (lf 1827037)) (lf 135805995245751)) (node (node (lf 12147925125) (lf 1116988373152940048) (lf 12147925125) (lf 12147925125)) (node (lf 8389107757) (lf 1130538759554515012) (lf 8389107757) (lf 8389107757)) (lf 15638241445) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 918826688061112360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906183) (lf 9002983960264349253640) (lf 128107668906183) (lf 128107668906183)) (lf 16040943787) (lf 3342663)) (node (node (lf 97318390292645) (lf 1135006070466150452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241853509) (lf 101166882144278) (lf 6241853509) (lf 6241853509)) (lf 132507192074417) (lf 10939531280)))) (node (node (node (node (lf 1335435) (lf 107213927219244) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1135019264605519936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 12349374500) (lf 135804250415315) (lf 135804250415315)) (lf 8389599349)) (node (node (lf 13624500363) (lf 136350381572192) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 1130531059214909452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2072797) (lf 8560262135479863541828) (lf 2072797) (lf 2072797)) (lf 136905775554745)) (node (node (lf 1261056275651919880) (lf 6442975248) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1728707) (lf 1130538762373087342) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 3424537)) (node (node (lf 57727112241161) (lf 9298239969427482083368) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315497029) (lf 1062950676525318156) (lf 7315497029) (lf 7315497029)) (lf 130307900154029) (lf 3539297))) (node (node (node (lf 11074084997) (lf 98962489499700) (lf 11074084997) (lf 11074084997)) (node (lf 97318524526761) (lf 1135017065582428232) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 9076870031144286797860) (lf 1777753) (lf 1777753)) (lf 1117027414004498612)) (node (node (lf 13758734477) (lf 1144050653250650179) (lf 13758734477) (lf 13758734477)) (node (lf 101717107974313) (lf 1130531059885998102) (lf 101717107974313) (lf 101717107974313)) (lf 1892581) (lf 1040507)) (node (node (lf 1368227) (lf 1144026463994478608) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 82472499068936) (lf 963880284776317062) (lf 963880284776317062)) (lf 108807751456828358694338600) (lf 3440941)) (node (node (lf 128104984289417) (lf 9298077842039919706156) (lf 128104984289417) (lf 128104984289417)) (node (lf 909383) (lf 8560027918612425900046) (lf 909383) (lf 909383)) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 4764917767) (lf 10939531328) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1135039055815114848) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043081) (lf 972885283463430212) (lf 136903762043081) (lf 136903762043081)) (lf 113038991888536552793096246)) (node (node (lf 10134659219) (lf 918828887084204048) (lf 10134659219) (lf 10134659219)) (node (lf 1007679) (lf 1441819) (lf 1007679) (lf 1007679)) (lf 1876069) (lf 69826975227967)) (node (node (lf 99517413499013) (lf 6715389554328785485864) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028805) (lf 1107986672530669576) (lf 7047028805) (lf 7047028805)) (lf 136905372803241) (lf 3408193)) (node (node (lf 15772016811) (lf 1135002771931267118) (lf 15772016811) (lf 15772016811)) (node (lf 5167980561) (lf 135249460641806) (lf 5167980561) (lf 5167980561)) (lf 9372026984762366017710) (lf 3506559))) (node (node (node (lf 4899086345) (lf 1080976068271767619) (lf 4899086345) (lf 4899086345)) (node (lf 134702322573461) (lf 972852292208517128) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827027) (lf 16376004724) (lf 1827027) (lf 1827027)) (lf 135805189939383)) (node (node (lf 5838659591) (lf 98962489376784) (lf 5838659591) (lf 5838659591)) (node (lf 4228309039) (lf 972886377069330459) (lf 4228309039) (lf 4228309039)) (lf 16443547845) (lf 3416479)) (node (node (lf 96218610196615) (lf 7896107275837910876200) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502109321) (lf 9076870015751124008968) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930667) (lf 3424597)) (node (node (lf 130303739125901) (lf 100062001102902) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852466197) (lf 12349259798) (lf 7852466197) (lf 7852466197)) (lf 1085498367919587504) (lf 131954482479120))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646432993296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 918834385984782390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063285182484) (lf 135249997512726) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 16577896691)) (node (node (lf 92368171745412) (lf 1144026463994478659) (lf 92368171745412) (lf 92368171745412)) (node (lf 828761849185206420) (lf 1130537656016338952) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2056395) (lf 972886383511928902) (lf 2056395) (lf 2056395)) (lf 9372063017957162926262)) (node (node (lf 118209782145171) (lf 100059853537296) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 1130538760896692312) (lf 175926223028284) (lf 175926223028284)) (lf 7449944167) (lf 3211529)) (node (node (lf 127005875364007) (lf 7896125290236420390952) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 792711609138135052) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68726792429645) (lf 3359067))) (node (node (node (lf 1089541) (lf 963865988708352046) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 138546787385408) (lf 131403519221927) (lf 131403519221927)) (node (lf 135804116164807) (lf 8560181053094384680996) (lf 135804116164807) (lf 135804116164807)) (lf 112434676557187077582389300)) (node (node (lf 42334217707533) (lf 138546787385411) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669491) (lf 101164599435278) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 127557845188696) (lf 778327) (lf 778327)) (lf 136905641238713)) (node (node (lf 1810581) (lf 918844280247222288) (lf 1810581) (lf 1810581)) (node (lf 112713432342661) (lf 792710509358055432) (lf 112713432342661) (lf 112713432342661)) (lf 16040911015) (lf 3260709)) (node (node (lf 101716705222823) (lf 7527082324569524437036) (lf 101716705222823) (lf 101716705222823)) (node (lf 112713566560397) (lf 134149814779916) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091565) (lf 3211625))) (node (node (node (lf 11074183301) (lf 100060054945846) (lf 11074183301) (lf 11074183301)) (node (lf 131953275027628) (lf 1080976068271931468) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510288983) (lf 12349390886) (lf 6510288983) (lf 6510288983)) (lf 66528440377431)) (node (node (lf 3154239495) (lf 819747494782369808) (lf 3154239495) (lf 3154239495)) (node (lf 136351858475188) (lf 1130531060959739942) (lf 136351858475188) (lf 136351858475188)) (lf 1925351) (lf 2072701)) (node (node (lf 88253503491431971867082756) (lf 1144031961552699408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 792724803009429512) (lf 4899528773) (lf 4899528773)) (lf 132506789404841) (lf 3506479)) (node (node (lf 8560118005452542083208) (lf 1144008871808598060) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322920488879004368910) (lf 828753600431046670) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 8523735147) (lf 3391869))) (node (node (node (lf 13355786375) (lf 136347495456832) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 2056219) (lf 64324987412501) (lf 64324987412501)) (node (lf 16644776136) (lf 13288996934) (lf 16644776136) (lf 16644776136)) (lf 140204444672215)) (node (node (lf 14161436819) (lf 810743593928343568) (lf 14161436819) (lf 14161436819)) (node (lf 2056363) (lf 2056376) (lf 2056363) (lf 2056363)) (lf 7852630117) (lf 115457101795695841518534718)) (node (node (lf 8412490009117514285188) (lf 810740298346299432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 9076680864566774104072) (lf 7047159881) (lf 7047159881)) (lf 9150634525732254580904) (lf 3178821)) (node (node (lf 59926403964941) (lf 7896107282434980642868) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583899665) (lf 9002983966861419020308) (lf 7583899665) (lf 7583899665)) (lf 1974385) (lf 98966985670672)))) (node (node (node (node (lf 1335429) (lf 918826688060915747) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 1080963973644025910) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106488855) (lf 7969741127546529169444) (lf 48934106488855) (lf 48934106488855)) (lf 16577880243)) (node (node (lf 109962438189188) (lf 117660831187030) (lf 109962438189188) (lf 109962438189188)) (node (lf 1098979476296204436) (lf 1130481581190922252) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321741) (lf 15570763880) (lf 6510321741) (lf 6510321741)) (lf 66528440295513)) (node (node (lf 118209782145159) (lf 1080963973643681808) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 1130537662458789992) (lf 565315) (lf 565315)) (lf 7986864231) (lf 3195149)) (node (node (lf 8486322024707362447522) (lf 9298077839840896450600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 90169349013516) (lf 15772262603) (lf 15772262603)) (lf 110016824881924623630630956) (lf 3318163))) (node (node (node (lf 2483134469) (lf 107214061436974) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 9298077857433082495048) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 108862657576996) (lf 135804116066455) (lf 135804116066455)) (lf 139104933028069)) (node (node (lf 9887797121270329483268) (lf 139646433230915) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135801968418967) (lf 1130534357884059662) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 135254426697816) (lf 1827031) (lf 1827031)) (lf 1121531563521933496)) (node (node (lf 1826967) (lf 1135017065582231568) (lf 1826967) (lf 1826967)) (node (lf 1026932878448541828) (lf 8781289765007005958152) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9076870068535266164902) (lf 3211559)) (node (node (lf 128105521160359) (lf 819749696624312364) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886822541) (lf 7305586271203111387150) (lf 130305886822541) (lf 130305886822541)) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 1105927) (lf 1135007172595253302) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 9372026965513663807564) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 127555698294888) (lf 8120967257) (lf 8120967257)) (lf 69827109511223)) (node (node (lf 95667109314694) (lf 92365419511824) (lf 95667109314694) (lf 95667109314694)) (node (lf 499763) (lf 16845832368) (lf 499763) (lf 499763)) (lf 1990891) (lf 114852565098911132447113276)) (node (node (lf 88255274414894044026257412) (lf 139646433230864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973286983) (lf 101166882029576) (lf 5973286983) (lf 5973286983)) (lf 136905372803301) (lf 3359031)) (node (node (lf 3154485291) (lf 918829986595995694) (lf 3154485291) (lf 3154485291)) (node (lf 794697) (lf 972878684111962126) (lf 794697) (lf 794697)) (lf 132507192090799) (lf 3506557))) (node (node (node (lf 11208417415) (lf 139646432993344) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950764785684) (lf 1130485978969063432) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 778323) (lf 14496956504) (lf 778323) (lf 778323)) (lf 136905775308983)) (node (node (lf 172037) (lf 963865983540641808) (lf 172037) (lf 172037)) (node (lf 8389140541) (lf 1130533261996294212) (lf 8389140541) (lf 8389140541)) (lf 15906709733) (lf 140204511707358)) (node (node (lf 30239724216359) (lf 8855256902879259574312) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 9076689871766028861448) (lf 119310502125765) (lf 119310502125765)) (lf 15906726091) (lf 3162439)) (node (node (lf 11068532857727317475340) (lf 963869282746941492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 90170020102166) (lf 14430134419) (lf 14430134419)) (lf 7584194665) (lf 112163272884240)))) (node (node (node (node (lf 1335431) (lf 1080956277062172707) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852390) (lf 109957605818432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103366625961301253300994070) (lf 1044931881579905060) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727597867123)) (node (node (lf 13624254603) (lf 131952334995552) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258007) (lf 138001058463756) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369933) (lf 16510287990) (lf 8389369933) (lf 8389369933)) (lf 1693419988130267224)) (node (node (lf 5972877321) (lf 109955995140112) (lf 5972877321) (lf 5972877321)) (node (lf 1614019) (lf 1130537662727225452) (lf 1614019) (lf 1614019)) (lf 7986798631) (lf 3490065)) (node (node (lf 1384489) (lf 1116985074618466344) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 972874285931233292) (lf 1679437) (lf 1679437)) (lf 132507057873069) (lf 3473761))) (node (node (node (lf 4630814725) (lf 98960543318068) (lf 4630814725) (lf 4630814725)) (node (lf 1071953480082866318) (lf 9371909869724328706120) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9076770979996205891734) (lf 118758262374436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1135043461982863588)) (node (node (lf 11610988677) (lf 1144046257687216240) (lf 11610988677) (lf 11610988677)) (node (lf 1107986675685277846) (lf 1130531059751780372) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 876647) (lf 1121530463204868280)) (node (node (lf 303139) (lf 1080976068271767568) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 828744803935240200) (lf 127008023060679) (lf 127008023060679)) (lf 108807751488355205487820872) (lf 3457321)) (node (node (lf 101716168319113) (lf 900814489917128748) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472097464460) (lf 828752500919402510) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 4764803079) (lf 112161125400640) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 1135024762163822678) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 135252279689334) (lf 6510288969) (lf 6510288969)) (lf 69826975162455)) (node (node (lf 1140957193) (lf 783720896249823248) (lf 1140957193) (lf 1140957193)) (node (lf 516147) (lf 138004682637422) (lf 516147) (lf 516147)) (lf 1990819) (lf 1139548161054703836)) (node (node (lf 99517145063557) (lf 1135043453861691408) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964745) (lf 11812274184) (lf 48933166964745) (lf 48933166964745)) (lf 136904835899561) (lf 3391803)) (node (node (lf 11611234443) (lf 963865984212058158) (lf 11611234443) (lf 11611234443)) (node (lf 794641) (lf 8560181040999756775438) (lf 794641) (lf 794641)) (lf 140203773485231) (lf 3408255))) (node (node (node (lf 1122313) (lf 963882476215304259) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 882780298318929928) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810643) (lf 1071986465498316908) (lf 1810643) (lf 1810643)) (lf 140204310323415)) (node (node (lf 98966046916740) (lf 1135002771930857488) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592311) (lf 13153894427) (lf 4362592311) (lf 4362592311)) (lf 16443613413) (lf 3195139)) (node (node (lf 88859811120682653817520134) (lf 92365419708456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 118756383326216) (lf 119310502125705) (lf 119310502125705)) (lf 15772246187) (lf 3359055)) (node (node (lf 130304007577771) (lf 1144013269855109172) (lf 130304007577771) (lf 130304007577771)) (node (lf 7852499033) (lf 1107982275423682582) (lf 7852499033) (lf 7852499033)) (lf 132507057856689) (lf 6442999824)))) (node (node (node (node (lf 1597579) (lf 1135001675037114412) (lf 1597579) (lf 1597579)) (node (lf 97318524510375) (lf 1144026463994478656) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110881991) (lf 7305793448880598712356) (lf 122610110881991) (lf 122610110881991)) (lf 68727597867061)) (node (node (lf 909820592747806859) (lf 136347495694403) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437512784544503578646) (lf 1130533258238197772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 9076770969544670511172) (lf 1826911) (lf 1826911)) (lf 136905775456473)) (node (node (lf 153937533648916) (lf 131948912050192) (lf 153937533648916) (lf 153937533648916)) (node (lf 1613893) (lf 16846274670) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3490073)) (node (node (lf 57727112224777) (lf 9372026945722454507560) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 12349177868) (lf 5167947789) (lf 5167947789)) (lf 139104396091621) (lf 3162467))) (node (node (node (lf 13221568645) (lf 107214464090164) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 1144024264971386952) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288983) (lf 101166882275366) (lf 6510288983) (lf 6510288983)) (lf 1135041812513980596)) (node (node (lf 918828891447050372) (lf 1144050657881211000) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614297269) (lf 16845553686) (lf 136901614297269) (lf 136901614297269)) (lf 1925349) (lf 2072827)) (node (node (lf 1400995) (lf 117654187327504) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 792723703497785352) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 108807751488355205487591464) (lf 3457325)) (node (node (lf 128105521160329) (lf 963864884700430380) (lf 128105521160329) (lf 128105521160329)) (node (lf 581647) (lf 8781388847497343172622) (lf 581647) (lf 581647)) (lf 1957999) (lf 3539321))) (node (node (node (lf 4765048839) (lf 6442999872) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 1144046255204073568) (lf 16308920467) (lf 16308920467)) (node (lf 14564376776) (lf 1044942877501489220) (lf 14564376776) (lf 14564376776)) (lf 140204444672243)) (node (node (lf 12013707411) (lf 94564442800144) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 2056368) (lf 417835) (lf 417835)) (lf 7315726437) (lf 14093884496544902529118)) (node (node (lf 125906229502117) (lf 7379472340983537303592) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899512329) (lf 12349145096) (lf 4899512329) (lf 4899512329)) (lf 132506789159081) (lf 3440961)) (node (node (lf 8633859947400709554314) (lf 1144009971320225838) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7584096333) (lf 7305649324896429572116) (lf 7584096333) (lf 7584096333)) (lf 1080995317913796782) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 1117004870861127756) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716973625493) (lf 1130522262853320712) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 16510222454) (lf 1827019) (lf 1827019)) (lf 9372063017957968363734)) (node (node (lf 5838921751) (lf 1080962874132037648) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 16845946950) (lf 8523341879) (lf 8523341879)) (lf 16443547813) (lf 3449251)) (node (node (lf 127005338443943) (lf 900812290893873192) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595131529) (lf 130851011411976) (lf 128106595131529) (lf 128106595131529)) (lf 68726792478765) (lf 3539285)) (node (node (lf 97318390243469) (lf 7896107283534492270646) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852302357) (lf 7969876227838769135638) (lf 7852302357) (lf 7852302357)) (lf 132507124990128) (lf 136350381572112))))) (node (node (node (node (node (lf 1106053) (lf 139651063988240) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907620) (lf 9371864823832450269238) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262711091220) (lf 792724804888477732) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 16443662547)) (node (node (lf 109960357789828) (lf 1144026468625399884) (lf 109960357789828) (lf 109960357789828)) (node (lf 1098979476296319140) (lf 1130538755527983112) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967398977738) (lf 13289062470) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 9372058511608756486326)) (node (node (lf 12282159239) (lf 900819985864507408) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028284) (lf 16846094424) (lf 175926223028284) (lf 175926223028284)) (lf 7986815079) (lf 3227913)) (node (node (lf 127005338427527) (lf 918826689403387944) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560262138234951729288) (lf 828744804203675660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68726792429613) (lf 3391835))) (node (node (node (lf 872488965) (lf 95663954444323) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 139646433230912) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211661586583) (lf 8707755005684329529380) (lf 118211661586583) (lf 118211661586583)) (lf 139104933028083)) (node (node (lf 9887797105876965343236) (lf 138551552344160) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107859607) (lf 1130511268139532302) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 9003074076237361938520) (lf 8523604055) (lf 8523604055)) (lf 136905641107641)) (node (node (lf 1810573) (lf 109957605818384) (lf 1810573) (lf 1810573)) (node (lf 1026932878649893058) (lf 76974940848136) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16577781959) (lf 3309861)) (node (node (lf 97318121824393) (lf 810742497369554988) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871693) (lf 6051198666989325418510) (lf 130305886871693) (lf 130305886871693)) (lf 132507057627309) (lf 3309929))) (node (node (node (lf 13221666949) (lf 100066497658934) (lf 13221666949) (lf 13221666949)) (node (lf 131953275027624) (lf 1117004865827766348) (lf 131953275027624) (lf 131953275027624)) (node (lf 66526426882121) (lf 8560262118987189125158) (lf 66526426882121) (lf 66526426882121)) (lf 66528440377399)) (node (node (lf 9961448974183116652550) (lf 92363272028176) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 136351858475176) (lf 1130533259983028262) (lf 136351858475176) (lf 136351858475176)) (lf 1990887) (lf 14020088513050675347516)) (node (node (lf 88255274414894044227608610) (lf 131948912312336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964805) (lf 828753600028393480) (lf 48933166964805) (lf 48933166964805)) (lf 136904835915977) (lf 3391797)) (node (node (lf 8560118009301034123400) (lf 810743596881182766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 794701) (lf 8560036925811680657422) (lf 794701) (lf 794701)) (lf 69826438324271) (lf 3416479))) (node (node (node (lf 10134610055) (lf 138549404860480) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 1130480481410842632) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 1044953872617767000) (lf 778333) (lf 778333)) (lf 140204444672183)) (node (node (lf 945853788350218387) (lf 819750793317302288) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16778674346) (lf 891820483057057819) (lf 16778674346) (lf 16778674346)) (lf 7315693637) (lf 140204310388959)) (node (node (lf 8412526037914533249156) (lf 7379517376979811090472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286921) (lf 107761266884616) (lf 5973286921) (lf 5973286921)) (lf 1925227) (lf 3195205)) (node (node (lf 59926403915789) (lf 900818887963639860) (lf 59926403915789) (lf 59926403915789)) (node (lf 7584096273) (lf 118757188632596) (lf 7584096273) (lf 7584096273)) (lf 62129856946281) (lf 10939269136)))) (node (node (node (node (lf 1597573) (lf 918841537642201128) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1116992771199860790) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 91270471270436) (lf 65426915254295) (lf 65426915254295)) (lf 16309182643)) (node (node (lf 1006739467) (lf 1080981565829988419) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 1130484879725854732) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 15839199340) (lf 8389402717) (lf 8389402717)) (lf 66528306077785)) (node (node (lf 963870385950048390) (lf 1116992771199516688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 1130538761970434152) (lf 581699) (lf 581699)) (lf 7449927751) (lf 3244301)) (node (node (lf 8486285992611741450374) (lf 9371864816135868874792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 792724803277864972) (lf 13758980235) (lf 13758980235)) (lf 110016382146554406048989228) (lf 3375457))) (node (node (node (lf 4630618117) (lf 1116988376039227438) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 963880277863219272) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 8560262117887677497380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104933028021)) (node (node (lf 11610988683) (lf 139651063988320) (lf 11610988683) (lf 11610988683)) (node (lf 135801968320663) (lf 1130537656418992142) (lf 135801968320663) (lf 135801968320663)) (node (lf 2089183) (lf 135255768875116) (lf 2089183) (lf 2089183)) (lf 1121531563521802424)) (node (node (lf 1826959) (lf 1144024264971190288) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 9076437670186895654920) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3260711)) (node (node (lf 128104447402121) (lf 918828887084367916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097464516) (lf 8559964868217642598414) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104127393965) (lf 3482023))) (node (node (node (lf 1006706695) (lf 1144014371850010678) (lf 1006706695) (lf 1006706695)) (node (lf 3557187603) (lf 9372081008709192351820) (lf 3557187603) (lf 3557187603)) (node (lf 794713) (lf 129754721550444) (lf 794713) (lf 794713)) (lf 66528440148023)) (node (node (lf 9346855575561) (lf 1080956277062172688) (lf 9346855575561) (lf 9346855575561)) (node (lf 499755) (lf 138001864065092) (lf 499755) (lf 499755)) (lf 1925315) (lf 139105000128748)) (node (node (lf 99517413531813) (lf 1117024657037197328) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 891809492369981448) (lf 7047028807) (lf 7047028807)) (lf 132506789388489) (lf 3424567)) (node (node (lf 7181017131) (lf 95663954591790) (lf 7181017131) (lf 7181017131)) (node (lf 925769) (lf 1098979473678565390) (lf 925769) (lf 925769)) (lf 140203907735783) (lf 3539325))) (node (node (node (lf 13355901063) (lf 109962102308936) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764670996) (lf 1130494775062216712) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 778267) (lf 1062977067220303976) (lf 778267) (lf 778267)) (lf 140204310421719)) (node (node (lf 434197) (lf 95663954444304) (lf 434197) (lf 434197)) (node (lf 4094074925) (lf 1130534361507938372) (lf 4094074925) (lf 4094074925)) (lf 16443580645) (lf 1148555360443678942)) (node (node (lf 56628540203047) (lf 9297978760649094119464) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 108860778528776) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3211591)) (node (node (lf 11068532865973856059404) (lf 1080962874132398132) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1089988771729391762) (lf 9076545764274534137878) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 132507192107241) (lf 117653516083216)))) (node (node (node (node (lf 1597575) (lf 107213926957100) (lf 1597575) (lf 1597575)) (node (lf 11142328842320922066958) (lf 112156629106752) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 103367511432038939215151126) (lf 11812503588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566579)) (node (node (lf 11476787339) (lf 131948912312387) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 1130511268005314572) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353229) (lf 8560181070686570725444) (lf 16980353229) (lf 16980353229)) (lf 136905775554793)) (node (node (lf 5972860937) (lf 112155286831120) (lf 5972860937) (lf 5972860937)) (node (lf 1630403) (lf 16846258284) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 3277079)) (node (node (lf 22542605918217) (lf 1134999473396383784) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996997) (lf 11812306956) (lf 5167996997) (lf 5167996997)) (lf 139104127639757) (lf 3490145))) (node (node (node (lf 9463472261) (lf 98962489376803) (lf 9463472261) (lf 9463472261)) (node (lf 1071953480082833550) (lf 1080973869248675912) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076798002144061472918) (lf 8781695104366632828964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9298276040563618513076)) (node (node (lf 13758472325) (lf 1144046255204073539) (lf 13758472325) (lf 13758472325)) (node (lf 1107986675685179542) (lf 1130533258775068692) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 942183) (lf 2056315)) (node (node (lf 319523) (lf 1117004865827602448) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 8781325793804024987656) (lf 118210990497927) (lf 118210990497927)) (lf 108807751488355205487820840) (lf 3375405)) (node (node (lf 101716705222793) (lf 918828888426643500) (lf 101716705222793) (lf 101716705222793)) (node (lf 8707854107422429315212) (lf 7231862345302922264590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368015970476) (lf 3375481))) (node (node (node (lf 2617368583) (lf 112163272884288) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 1144031961552781398) (lf 16308936883) (lf 16308936883)) (node (lf 8120967257) (lf 1507504) (lf 8120967257) (lf 8120967257)) (lf 69826975162423)) (node (node (lf 1224988445433233416) (lf 810742494416699408) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516139) (lf 138005085290612) (lf 516139) (lf 516139)) (lf 1597603) (lf 2089087)) (node (node (lf 125906229469349) (lf 1144050653250650128) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 972878683709308936) (lf 57729259986953) (lf 57729259986953)) (lf 128108474212521) (lf 3350935)) (node (node (lf 15772000427) (lf 1080959575597514798) (lf 15772000427) (lf 15772000427)) (node (lf 925713) (lf 8560262105793049591822) (lf 925713) (lf 925713)) (lf 140203773452463) (lf 3441023))) (node (node (node (lf 1140924421) (lf 112161125564492) (lf 1140924421) (lf 1140924421)) (node (lf 99517816152213) (lf 1130511267736879112) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 15839133804) (lf 1810635) (lf 1810635)) (lf 140204310323383)) (node (node (lf 1237015) (lf 1144009971319816208) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 13154345028) (lf 4362592303) (lf 4362592303)) (lf 15906676933) (lf 3219847)) (node (node (lf 88859811120685952352403462) (lf 1080956277062369320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 127552476479496) (lf 128106595147913) (lf 128106595147913)) (lf 9224444023324234301610) (lf 3375445)) (node (node (lf 95119232770189) (lf 9298239976024551850036) (lf 95119232770189) (lf 95119232770189)) (node (lf 7852466245) (lf 11812388886) (lf 7852466245) (lf 7852466245)) (lf 132507124990184) (lf 13087014928)))) (node (node (node (node (lf 1335443) (lf 819750800632234030) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 117654187327552) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804250415303) (lf 7969876235535350530084) (lf 135804250415303) (lf 135804250415303)) (lf 8121131061)) (node (node (lf 1155085) (lf 136352529055840) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 1130537656284774412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338135) (lf 118760409858116) (lf 6510338135) (lf 6510338135)) (lf 136905775456441)) (node (node (lf 153937533648904) (lf 136347495432208) (lf 153937533648904) (lf 153937533648904)) (node (lf 5167980613) (lf 1130538762775740532) (lf 5167980613) (lf 5167980613)) (lf 15638257831) (lf 3178789)) (node (node (lf 1333088032240467976) (lf 9372062974519473537064) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7315496973) (lf 108861046964236) (lf 7315496973) (lf 7315496973)) (lf 132507057823949) (lf 3195235))) (node (node (node (lf 10000375941) (lf 1144013272338382900) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849705) (lf 9372081006510169096264) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120901719) (lf 882802295128490022) (lf 8120901719) (lf 8120901719)) (lf 1135043461982748852)) (node (node (lf 1171471) (lf 1144052854756982908) (lf 1171471) (lf 1171471)) (node (lf 136901614297257) (lf 16845668388) (lf 136901614297257) (lf 136901614297257)) (lf 1990885) (lf 2089211)) (node (node (lf 1466531) (lf 1080981565829988368) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 828752500516749320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 108807751488355205353373736) (lf 3359023)) (node (node (lf 6789194545579406164104) (lf 1080958476085887020) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 909327) (lf 9002749776382260445198) (lf 909327) (lf 909327)) (lf 8523751535) (lf 3187075))) (node (node (node (lf 9597689991) (lf 13087014976) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 1135043453861691488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16644776150) (lf 13154779204) (lf 16644776150) (lf 16644776150)) (lf 136905775538391)) (node (node (lf 14161191059) (lf 1080958476085461008) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 138001864130628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852597349) (lf 14093884496544902529086)) (node (node (lf 125906229436549) (lf 774711501327269928) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 7305793433487435923464) (lf 57730333745221) (lf 57730333745221)) (lf 136904835670185) (lf 3473729)) (node (node (lf 1417261) (lf 819754094670823476) (lf 1417261) (lf 1417261)) (node (lf 6510190609) (lf 8781388850795878055956) (lf 6510190609) (lf 6510190609)) (lf 1144046262788374702) (lf 112161125400643))) (node (node (node (lf 79791760605864921497911300) (lf 1135019267223158860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702591025317) (lf 1130531058946473992) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 972885284000301124) (lf 2056415) (lf 2056415)) (lf 9372063017957968363702)) (node (node (lf 10256777044238822162438) (lf 1116991671687872528) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 1130531064315183192) (lf 8523341871) (lf 8523341871)) (lf 15369543845) (lf 3514795)) (node (node (lf 100616656707719) (lf 9150485872852442087464) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906121) (lf 134149546344456) (lf 128107668906121) (lf 128107668906121)) (lf 68727060930637) (lf 3359063)) (node (node (lf 130304007577765) (lf 900819987475267638) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262711205956) (lf 8560181045397803286550) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 132507124957360) (lf 138549404860432))))))
set_option maxRecDepth 524288 in
private def p26785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x385e25586ee9c2b0c543028db90baa1a1a68ccd7f0a750abe09d82af1a31384e09d82a90a5206320c8c13b0322063c1518d249bb304ec6ec4e118f221de63e387789c0f0c3c70340e38c0e121c07183ee9c1f1a9c2304e0d826e05d2705c0cf00fd064e036813b055e064a704c4df0d1e368a703c40d066537662948dd883f707ec1734e0580e2343a6f1ccb71b4510ae2158de29c071ccc25c87570f4136be0378dae9c030c5c037842d067d1c463df87109b9b13c46e64dff807a021a3a9c7d30ea60b7a6fec22105cd16d6276856b0bde16d26fdc4cd0bb937e601c80869a0f04ec6834df78cda0ada6fac66d08690cae18a832a9be700e40424df18a3615826f7c48108fa10ba6f6c2e1046137ae01b80849bd300dc0434de785560b1a6f2c27305cd163e2b4858e9b5f147418b83731b5d34e61118d389b6f0c3c14b8db71b9e1cc639887709bc710942434de1841e03326efc65d09b11e7e3e0879f0971357e6af85b49bbb04ec0c847b38f7e1eca6edc0910199376615481909baf15ac2ee4dd58bde14642ee4dd388123746147810e9b9b0c546e64dbb9b7616c26c0c1db05cd1d9e6c087669b9b011c6e64dcf826e145c0ba4d418a3e35026e6c3790655372e18781370a2e05d4199828f08121a0a289c30f0a26102c1994dc9836e022a32dc6030cb5371e14080f48e631e343984dc588fa0eba6e1c2210bed370626685da9b7f14ec6decd6f0f4536ee26686349af3253c2df8956886f0c5c1b88d78886b10d423d84369a3701c468d4db98c0a13ec26c4cc5862a33126d6c2971b5936de289841106651c263c687089b6b01840444db3806e1a126d8c4ef0d4a15926d6c1371b5936be210833e9b5b142c02c81748f5b181434d868286730c5c19c47178f5a1c5a6d5c1bd06fe022a19ec06b0679341e0388d0693530bb417482eb135136a623c84730dd5369e01b8085002202f231fc6670dd118e609c804102c116ee31f84bf0c7116de2dd84bd0b6d369635c8495014a353c2c481ef0f971f2c39ec7af0e79368e284853a9b43073410c4d9f89f618da6cec10101c20a2c1624cc184321aec6604d9b81b603d2342c09101791a0634084c70d09366609d81938a52064a6cbc0cd03aa02441054d95853a1f5c3a7c7bb0e9d364e33f867d055e10c26c8c13d03aa008a6c7c4e90291363600a84d8829300a40a44d8b861e017419947b18f5a1ec26c4c25305cd361e09d852509b136162f087029b07187c30d8900829304d41a8819700a60524390c07f0e4236063e087049aff17843d14d7d87fe35ee3e4877b8f761dea6bcc03d065535de26c86c10c16121a6bac135005a138c0a647c585ee0c0a37dc7c50df61e4425847b98f921a4437ec6fd0f7135ce17686c686430c341904d718e3e35be3df876c9adb04d40a446c78d721b1a6b5c061010d35a60e081c902f6021a6b3c6b905e21b1a303c6c10c0d359618684e106b60c826b1c70f0e45358666885dc9abf07d417346078c0e121a6aec4e106be14ea6adc4af0dd935666a684b09aaf1afc25586790dd535562ac86009aa70bdc6984d518d76192c36e4d4f85e616243654d4d860e1b4e3cb87990ec1023624b86d280071af436886d30c0a13d426c4001800600041ce80a681170234003808a9a97018404546f7808e0ca237ac0050dee1bd26a4c5710725351e00c8095021e10a4243434180de0d026a2c6bf0cba1bac23d86109a871f443c7471b8f761c6a1a0c317085a149c1a04d4182760a9c0d681909a7f138c0a44d3d8276069415381909a7717742b5820a9a7304ec28f81a9031d34de12d82e69a6b094c1594d33808e03d2698c2ed060d34be3df87a29a5b036c08746ef8d7e1bba695cd290f491dae3c6876a9a531f043904d278a3a348a394c0dd05cd1be637c87289a4b0874173433b862e0cea691c3170679347e09d8d1e9a370c5c68d4d2184f213f4304863c9a3f064428f852b070d347635f81930a4a14a43774d1b8a560cf268cc5290321345e09d81929a2b074c11d82349a27133431b4d11862e0d02687c3170a560d023dac13b0a56064a387c7b50e1d1dd63e987748f571ed43d54d0d8c0a18d23a5c74b14b6169c4e1474b8b4616bc4df47018e021d2a685c6bd0da534263e087669a0f14ac0c84d058f1e1dfe3e9877e8e731f1c39c4d0399761e42680c55d07151e063cc878099ff1dac3c687268dd31afc3744cb78ece1f043d247a9897232dc3d44cfd8c3a0bc43644cfb8ad616ca67cc7490f761f2267bc1d3046533d625d867e99e7131c26685d899e312ec25e85d899df148433f4ced859a0a72675c2b905c208e2674c13d027e0b9a673c1d3041132d635d85bf196933961c7848699c71af42d786d499c30bd46634715999a0c0a37fc6ff0e29337e0a7820499bb09b466dc75b0e8f1f1c3a34cd986320c6c2434cd787d2105a66ac27119a1334e1298cd183a60b9a667c6b90c3a0c0c3638ccd99761d6a665c20b199308240a78246998f093414e4cc589f60caa661c71f0bc31efc39545df8bbe13142f0479d86061d8e38087628de71bcc3ce84b8998332f43714cbf843232f63ec87438f5e1d0a39fc7d30e7d32ee3e387c48fa31f4c3e84cb989721e8c65bc7bf0f3932d617c84a90dc60c2e18383098fa21f4c3ac42cb86160b2c1844cb3871a0eba658c2f50611) (q (ReplayFast.packedGroup 6 0x391606e825e974f01a45d34e2980d638a25c5c0691715390e3a9873703dd37ee2638dfa9c8301040b24dd389fe374a3b6c4eb0ed938fe304825e9c7b063c6698ddc9c77011427e828302cd38de1b6832a9c1713fc024832c9a9302546a44e0983ba0b9a703c57303b9378e26684bd0c753786013804f1c15374e024832a883b107420c84869ba308441dc4cc5808e33126e3c27d02cd36760378d269b0b13ac1904c318a22009c0678c309a1f13ac7044577871a15da61dc51d0ac506460388190986f144402980d31863084403f8d8502e530b6295818e985707cc1734c299c3a021a613c40908c530961908cb70a71308e6958da29843094c15a4c1f88e610ca60ec4bb02c930662798164981713fc0b34beb89fe05925eec1fd02c92f0601d8160977f00ec0424bbd803203d25ddc22701991db601a876d02950ee6285819b02e50ece1d9847707712ee62f08bb91b9e00646e84bb98a2e01742f08de102e52ede2d385fa975313846f18db6974f08bc2928d16971708bc6ce4b8980b6381a054c62709b100065e083bd01520ef400040938ade024a378c4b10de21e424a0c0db1a651586294818e8a7b048c14640019c6e38fc000853d0356018c71b856101091c4622289408a7b14f460c470b83b613622b0c03d1a1e0e0229ec00100c6343a1bfc5730127024c0ee40018002305a063c51909da17bc2b04001978200041de80a99c6e0ddc6164001877a303c71b80a91c820dfc00080c7184a0dd461740c78e16015c5c5837517d63064388853d17ba048c5c480d1018d14f6285830d00ae04dc06c80330a7a2e246058d650eca178400280c302ed2e2e611806518410006717800101a22e2c1ba8b8886ff30b4032837e8f7f0194042431d87363592000c70b063a01843df8375171200bc00047bf9842308a385c70b06ea390a385cc2306e2307a1bfc3bf186e344434685270a4630ea054ce411c6e1efc1bf837d01522ee45db870b1752044c5d38039010a004c5da83f71b8e2efa385cdd900720fe45d340a99c6e1efc1bb8bbd077a38dc3df837706fe308c72080a91c5e2fac0898bba815338dc3df837706fa307402b8e4117120344047802f073a30a42f98249048e077c10780a91c7a1c2a388c28f052e0b1c3508c2a818f023c6db802f073a1d943b487110e1e031c054820f03be090a605c3950736369c1008c268a7b0c3402b81370a791efe3df8bc097bf33cc3434bbd877a302a3dfc7bf1c752eee0918bdc970713742f685348f7f303c71b837100ca0d0c5ef8bbb176e142c2708bb50f7e2e0c6db8d090f4a14d42f58bbd0a4634425efce3700ca0dd460d8bdf18430efc688852318612f7e61080651ba601941df8d110a460fe45ef4c219c6e0dc40328c209c4f13847134e4386f63072720cc17036e306a71fc375185930de1df8d110a4630da610c3bf1a22148c610453d811e00bc29e4db7805e36da71ec711018d38de5e0808b182e38dc0db83bd183138ee1de8c2c9b970954073453f84b2039a29ecdcb1b6d12ce29f84b30a7938e63d1853498530efc1de8c289c6f019419d4d5f80ca357a71ac4af026138ce1c7809c9c2b0b8415c4e09873a0c82000c3bd184a2e2460e8c0b011e0c346db813700ae1d943b480050e1e00026e5c0050ec936e627085388e631cc46e74db7873a35926d2c2251b3b14940c74d938a560cfa6afc51d067d354602e8dca9a9f13d46af4d4781b6367269fc0111a8d038e66c80e29a3b14a46c94cfd8a4238520c8c1a503211f4e1798da48f8f04ec68e47c18d86121a3dfc0371c411eee02f8e208f5f0d4c70447a1862a36e23ccc05d1b6d1e5e09a8d3e8f1b1ae46a7478b894e3542366c6b90d99051e09a8146829b04d40a64145826a05120a5c135029505de09b817686670c3c1994173826e05ca0b8c13702e11b7e35d86de8dcb1aec37246e18d761b8236ec6bb0db91e2635c8cfc8d931ae436446cb8d721b2a371c6bb0dc51d563cc87548f0f1e643cb471d8f321c723b8c78d0ee11cd63d787348e271ebc38947498f761d22378c7c70de10b7e3e382de8f0b1f4c3c2474d8fa61d32386c7c10e1900163df800489731e8425c44718f1211c23c2c78508e11d563c584708de31e1c23842df8eaa0b7a002c6f1000938c626685b29c5f01846f54dcf80ba373a19ec3170679352618c8d48811b1af404646f7862a1bda69ec06d1a791846360861083bb04f40ee46eb8d7e1baa376c6bf0dd9063e09d818e831b04ec0c6439386320e4a0b4c13902d1059e09c816682c704e40b14165827205920c5c13b03150ca618a8328865b0c5419645778d8615da368c6bd0da11b3e35e86ce867f0c5c19f425f827e097a1f7c31b07dd058609c81608dab1af436a4327862a0c9a157c06d055d38062938e009a8301b46a04d3980d234e26adc6bf1ab51ed603887b499c7125c6714d4b85c20aca68cc1b71a9505d628581371a3205d2716c5e70a69196e345865a9c5701946914e298a46348a713c5071a3236b2711c56b0b6134be0318e228e5714243958d2f1b45376603080849ba706dc6f9476d84c203d23abc06303563762399c7570e651cae09b830f0e561db40ba8dd3066538961c783b485470a8c1734e23834e0212710c1b70109387e0428e1d801203326bfcd7f0a71386e01e837b1b693866087800b0109) (ReplayFast.packedGroup 6 0x1e408f4f6d8cc219ac26c4f6b81fa047a7b4c0a503dd3d9e36182530ae60b9a7b0cf61133201e4180875d0e36048408f80e901fa0a241298a129ec7048c1424f61848218027afc8af11563d742fb429b8ab2289c17682c1057a2664509807905ea0c043ad875d19761c6c08f80fd14ae116c14d85791ebe1aac32f86691ec13d7e30986c68537116c51382ed057a284c17a83010eb21d3439f82c10ab23d7c35586410cbe19a414d4f5f944e0bb415e8a1305ea0c043af87131ebd1b3621d8559144e0bb436686b50d560b0415e83010c82284c3ac873f0e9a110452b865f0cd20a6c7b0c8af11563c1c7b2429b93323d844ee816d05360b7406082129ec3156445788ab1ec213642ac8f631ecb0f2c5254f6386460e041d9838b066e37aa79fc23d02ba074c10346cd8876156451382ed115e22ac30986310c5211042498a5706021d643ad875f0e7e32ec38986cd0af23d7c35986690cda13645098f6113ba17dc2de85730182086c10c816d039a26644e282411e7d3d862e685f69ebf18a43188559115e22ac1608281133204a403c809f01ae17dc7ae80c113b93d762e685d109b13c762858f1c9e0b0bb478241918a5606425d4c34f175130c602b8c309dcb13ec7724e9385fe3a4a7a5c23d1e953d1e24f8f469c5b14147164f2d89be3cb2795c4e91e553b8e1788ee2998312a4660456589e215926e8c0531ba1343e0168d0e9cbf0bf472f4d85806a36122b1c1a90ac5392602e8e488f03124c3c04e37808e38da667c2ed199d38fe13d8e3e9e6713ec7994beb80922faa7adc49b0da1364e0388d929eb305e41584e5f894e397a7abc6610cd63c1a7aac4a705f2192c76782ca9ea70bac1804ee5864e12647724f51894612c27a7cf4b09b21b0412b8cd09e9b074c35f85d319a239c612a8e709e9705f42e88cf69e9311e40944a998ba6356a237ca99090d0a4e3e886e30dbe11bc14987529a8712c46a186e09e8f10f466b4f45895e1baa7a1c62f0d9d3d061708f3f829e081a738c233046a02447384f3d85da39a279dc0691b313a2e0238e8a8b5f16bc0464f398ba61ba26efc6631bbd3cde2578d5b0dd6173c6ef4f35850a0ea60788d90874700ec0d9870685ab0e8c1d48486854313d4788429f85420b5414f4e3f81ba38fa1dcc05307711db6694876c9e67011c1964e2d89ba38b2696c0611a593cc622c8457089628ba797c56b0a4617626ddc4f51b753cb6283868b0a753cae133814a9e53116c3594f2783620a226bfcd7f02e537c60dc8df099ff13ac01a8cfe9e4b0e744844d8d802e363267fc32119fe35b2791c4e106413c860208f208ac717d428f85629e4313e410181649be31a7c6f84c3b8bea13b461d4f1f8a421772383c1ff1d85029e053870f0e0d330e6618d6c8e4313ac01a87211ad93c7626e819b0a7130b60388c2c9e371d6c180473d8e7a1d7a78cc2b9058d158e27685629e2f33fc1904ee381de3b8a6eac56b1ba93c5631386109a27344c2d94f1380aa0cca788c56b1b0d3c3e283868d0a753c360ad82049e1713142dc4f098df212e22b2c3790d521592783c5930b3e136218dc31b062e10c2782c48f1d093c0e256866d021610ca780c49b0da2342c3138ef09dff0c1477ec74f0eb93bee3618571090d3be6081810900453bde23284349deb076411a4ef3862a0c641d74ef18b3a164426c4eef8c5618cc26c4eed894639646a184b0998307340608cc09dd7131c25d863a99830bfc2e48cc09dd302c40114e5985fa3962773c543066a0e02772c4fb198a0cac0f8c0b7025107b60f882cf03d93b8e24986230d9a35ec770c3e90882100a6a4cd49090d3b7e24d8d0a9dbb0bac7584edb89fa05a276cc66509561baa76bc5a3075d3b560bc82b69da7352c1194ed18b920862181c3031d9f0c243704cbf8b9232fc372418d8a520632766c1cd0fa53b2e1f680e69d93092c1734ec780d2062a751cea30f913b16177814304dd3b0e27c81649b83131c6e04ec1892a1b2a75fc60d1c893af63488e630dc13aee60b8c771d7313e40b14eb78cce1baa75ac5c10dbd3ace27e84f90da939662518e589d6307340f7478d892a1e32757c2eb1d521d6c18182d705aa07bc13687490e753aa639c87471d513ab616a826c9d57124c3644ea983de0b741364ea78c5e1b42752c64105713a8e3bd84029d43060c1584e9f8b7632aa74ec6710cee3a6e2d0859509b139e62538e789d330be43704e7b895239ea3c0c2f10c461b2220bc781082d3a5e2bc820a9d2b2e2c15b4e938b821b8a748c25305113a3e23e83b49d1b16ec6444ccd999a1b22745c4f706553a2638a86c89d0f05fc15847db89261a443ed86c89d0b0c0c66686ca99f30bc467c86c89d0714940c64e818ba608cc03482349cff1f443714c41832e310273ec7630f7939ee2df86e29cf3192c3704e778af21b2a73ac14f050d39ce0b6829a9ce301a40114bdf8a422f7a737c527067139b62e486e299f333e41364e6b8faa32ec3c44e698926186c3644e678952396a732c6911cc71bf43eb4e618ef60ffa72fc6590dc1397607e829c9cb70bf472cc64d0dc1395e67885190ac51f6e37e87c88f031e043ed4e5589fa058a729c7c90dfa1a52728c393090d393e02281609c9b05e41184e4b89e6058a19dc06f0675357e01d816486ef0ddc6af4e498a2e05ca723cd890c75))) (q (q (ReplayFast.packedGroup 6 0x7721c6c38d071e07723e0c2e10aee4002266c5270cea117c1c44425898a133437787c10d06106c2128388a017401c24c8ef30486157435f85cb0b9e400c804cce920020b9a803c24305760b047fc4d3f817a1a1469f81309fff076411c470b99d21c2c1734ffb85363d847af8cd51ffe3fea802c2e720070dfc0ee809b0769400613a827104ae1b3426c4fff8aba18027b4c9d91382291c0e68f689ff73fec6aa82c69ffb03044e44f7d85ee3df27fdc2bd1f593fe67fb8f7905963f745234ff785da27047ef89ac9feb01a46ee4ff38796285a6a3c14f0385335666a8d471fe317c46ad4fe98ab217fa7bec2f51391351e6a38d5a9bcf00740664d479efa173c2e985ef0d7e3d146748fe91c6a0aac6f383410326053c0e180811fe20e0421187ad1a8e043a7f8c2ab0b2a0c543d08e9b1a8e19bc0874fe99e8a173c2e985ef0b423fa45d382c7029e070c04080cd012e024466f4fe184ae0b9a7bec5cf0bde1afc7a28ce90cba1a8474d8315062e0e0266acf7d19aa3f827c1cf8305153fb62938ce905ce082c12b8255016a02bc3418337004533566ad824119aa17cc35f84af1e8a30ac6f381311fb60b1c6ab845e9fc333547be8fe10bf6153c2ae85431fd93fbe1738ce903ae13627f6c4af0dde379c0988fe9058d3fae1e58a469fd31afc129867105ce07540eb8fe79b1a03327f2c0c110593f8e03c89949fc333542e785cb0d7e12bc7a286010a9e15747d98de703aa04c40668d8d0ce20b1a7efc2f5060a3f763ad8cbb1e79335635f823d03a633541034f7d8ab218042ac8f7d05821afc7a28c2b0d423f6c71a834107120e0401e8dd89fb7365c7eb806b07113f666ec8e349faf017c6cb4c2b84e230aa7eac04306593f4e00c810e9fa309cc0944f5f9ebe3f2a7e7c16d18853f3651083e1142d3f2e1eb8a209f7712647dd4fc987160e040328d109f8f018c0c54f9f80be38d27afc2ed1ebe3e7a7dfc0f307513e2e2bc8f8a9f7704a41398cd09f6b02ec5224f9f85da3e7c7da82cb0eb632ec7df82451f753efe7df82bb1f6a0b2c3ad8cbb05da1afc7dd81b7037212bc7a28d5b0442089c0988fc58682148417382570d06108c1c44fbb98ee3eec2c08e6913813efe7da8fad9f5a1afc1638253095e3d146ad82e71bce15cc0988fb9812e07727d6c6bf058e094c2578f451ab60b9c6f38fac9f6b0b2c3ad8cbb1f6a3ee40a78fbd1f7e3f0e05d820b03ae3f067a28f1f1ab53efe176857f1cd2291a7dec2ed1f7739a452c4fb78a423eda7dcc6bf058e094c7a28d5b05ce19dc7dbc1d70bb93ed635f81d319a63ecc11d82c69f67081c7d4c27105cd3e7e7cf82c104923ea463b85811e8a199435089bd088231b27d8c57f136e3ebe2c08f8a9f530b0412482cb0eba1c6c3af8713057a3ea45064fad845a04c27d4c99300f23e9c24c8fa9025203a47a281190cca3eae07e8a509f53264c03c809f01ae02fc1de84af1e8a04c41a08e2f169d3e9e1e58a449f3f0b0415e82ed05961d6c65d8f9f048e3e8424c80bb025209f41064fa185961d7c39a87590e7e3e845228987140a274c03c82f502da06840cf8141040e072c2f582149f430b2c3af87350eb632ec17684950afe1b244c98a0d13ae184c03c816d033e0504106820705c2048c1454f9f8d7e3e847cf8fa29f4b175c26c4fa387ae29127d0c57f0d7e0f2c5228f9f83a602ec6688f9b84e2082a7cac67109b13d864f189f305363e544f989e305da3d847cd4f698b123da27b0ca99138e278c7b083011e8a1d6432086650cce1cfc3a689ed13be03f414e82dd1f0d3e760eb85769f370f5c4f74f998d6a1abc2a98dde9f2f0bd438a4f959d8227c27c9c0bb04113e462ea85769f13199c7a24f879ab616f47b34f7d8ba608f42fc4f6185ee2a644e3429b93ea3d8414d4f7985da1e343e987cf05ae1e727b0c4991ec90a6e531829b1ec12f760208bdc9ecf030410c4f61944e2984760c2ed059639de3ad8cbb1cd115fe2bf8ec08537298c51382ed1cee0a6c7afc579092612ce7ba86ca85370a6c2594a5782ae0722454c0bf0192032c06b8023013e03cc09444b3944e3d7c2ac85e50d120bb445688a906861ab435a864108b6295c7b089c51ef23d9c5098cb101fa1d646468c93191e1d3426e84b30c2e15f414f87a50a161e7a7b3c5591ebe1ab412986b51ef2266445788ab050e055c7b68f670bed3de621d807905962d74649875d06f61c6c64183fd02413d8621d8f6105ee277411e8c569ebf156417686310c523aac3e787631aa63d7c4ee46cd8646140214dca27057a284c17a86cd053539de5318a2705da39dc7bc85791f123df47c88253050e13e47c385b29efb15e451382ed1efa3e465098f8f99623e363ad8cbb1f17124c3654f8985da22bc45586310c523aac3e787631aa60c1c4ee82f51426094c7c08f878d8615bc1734f8189b23db40c282b29ef329747bc8f81138a3e162c08c8e9f0329745728c8f18ae15fc52580bb02523e041238e75029e3e0e170820a9f03074c6688f7f84ee082a7bec2531cea2b9462b8cd3048d3dee30b879e9ef3289c7bbc2ed1d563dd63e7876305953dce2c08c769cef289c17682c105961d6c65d84931cee297451382ed09263dcc365858113893dce52e8a2705da124c365857f149602ec094827d1ee3083410581d3048d3aae3098eaa9edf) (ReplayFast.packedGroup 6 0x39cc16e8212875702d4011433785363d841bf83ab084a410419b8d5b0a7a379c25786bf0b9634fc17381dd0022006404b809b0262043c24384291e89379e24c8ff89a7f095c2578ba70b9e172c29e86bf1e8a34fc6f38c570be23fe4774c3230765379e67490210c1613647bc88789a7f095412b8ce9024e336426c854f0982315c12181c5010602047748d3e8a7b1afc6ad85cb0a7a006412a8e088a7b12bc6ad8ba71a8a156435f8ce91bce18c435a84c118ae090c2f881c506f61402260c1570486315a19bc53d1fca356c2e786bf05ce07dc0eb81d519d212bc7a290350f4218147b184c10b42153c0ae828501e2049407983b300460e4c19b5035850e07cc62b4f638c6a40d20fbc1f71ec53f966ad85cf0b96095c17086bf19d23d143419047208a363426c801d1fca03345e850478b9e172c12b86bf19d212bc09380b5015e352466c8ef90836136474d8e350a9e05747ed453d8d7e33a42578d451ab6172c2e7853d206a18c479b80211bcd14f66a286bf19d20b8412a8de70c62057429e90449bcf3d143328d5b0b9e172c2578d8d1bce043c09850458b4205741054de79ab6173c2e58f371b1a379a6a4c12701763522820d0411ab5410e1da83af02460c8c31a8288a083410425785cf0b963e2412986bf19d20b9c0ee801d012e04c4085845f1e8a3e542a78c570486055c7e484fb2029410625785cf0b96094c17686bf19d23d1433890350c261e847ba86790d7e33a425785cf0b963e24364848919b23e542a7845f1f9140ee07880f3004540e631a828c9d0308f42e986e9095e1afc0e98cd119ee33a474082570a5238f466f8f411d36049c66c5037804603cc0af8284a063094c7e1c6bf19a11b9e2bc86c6884b0eac54c829a87570dfc7b0829b084a0eac6ad8f45207240bc35f8c57206e1b9c290903b04ae091c0a786bf19d20bb47be83070eb632ec2bf86bf207e3f0c24c856b0b5a40c281fcf3d148d40f61708277040940ee1768f7d060e1d6c65d8fbca0733d1435f902f04a640de7db82e6a06b0a1c144815d024a40c666c84d8a03f29644eb8fdd9fba354a1d5c29b0756356a3e3c1930f8e01a471a500f829e07040e480810f8d0eae14d8f6106fe10941d54ba7974e1f1c03681309f3303f408e43ab8756130426184bd0aa618c48078f990cca199c21d902f1efa0bb41a1815d202a0a34074901f060e1d6c65d857f18ae091c0ca9030a06716b4366503183be306c0918cff041613dc641501f93ae29445068d5301fa407a1d5c3ab205f091462b502d843240ae3a1875f1ea50eae1d5855f19fb091c62b4cc982da30f21d5c4af1e8a35141d58f450cca14846a284af0d7e375c2ee81d70ae20b9c12a83ef090e04940938cc905190eae33285210d7e33a417686130d320eac26c882d19b2354c2448ccc87571afc2b581d70ae20b9c67e825504f20fbc105848707563f22212c4251ab60a6a813c3231f914076170870aa03305ec04081c4a02b0b841434ce58192008a212c29b1ec20dfc21285d7202a40747a286e7203212fc26084c32056409c341902d09f213b41468c570492089c11281c501061afc098812519c940b662b824902ae155c366502784a61afc813502b8986130425f86e70bae1afc27e84ef18ae092411382250442071404190290d0604c424c8ce59df210a467250298d7e362280cc5d50bae1afc80c8257204f37f462b461184ae184280ec29b1ec20dfc80e5025850e0a240228164a0470bd418350219032206c26c501d8baa109480e85b309ea13e427686b5051a403c22d866718ae09241138225038a34b471a4f8f85da3e3c506501f823a1c743b0501d9a8a40542ea85d7084a40642a986310d9a055c80dc24918ad40661eb9017912a226426c5015884a0f5c52250138b0226da522ca451ef226fa6a2c2570c523512212c4251ab540463328e1699fb3f243e0832c99ab09540114425884a1afc66a85ad19f9335624c8cd499fb074c24c80bb19a2082c13b812899ab17542eb86bf095e336480344258baa335411d8227084a16c40ff84f509ee13b414680f3095e3d1409883411bb20e12212c42503a633f4808815d09de14f410550118baa175c35f900699fb3354113823b19f9403e31886aca00f3344674825709b133f62578f4502621afc668825504ae0d046748cd30baa175c0e990070982057410581231c5e02d4057828d070a3be467e50079b1a1364087831508460e0266ac5d50bae074c35f8cd50b6213d40ae828d0246081219bc6bf0dd6121c1f7833708360e0266ac1d3040e04e40ae8cd104ae1364212c89907c221e21bfcf6105363d7c66a84251532356c4e789b10b9e172c7668a1710be1afc7f4859f0a9e0c8c1d9837f20113fa635f8fe89ed3114c348442585363d847af8cd5084a3fc454c8f69200e356a806c4990251401e2cf85930d7e173c7f4c4af1e8a182e24c8ce919b2136412b860b05ce0e342434f6995320bb48038fe905961d6c39c8cbb1e7a3da2805c09f0251401e2f7856b0b7213dc8038fad05763fe2803cf450cca198c3508fc8a0031c6c08f4f958cee3e527fdc1d900453bce1d6838a8f833f24003803d1a220e22266c2331fea08d2212c29b1ec23d7c66a8ffb1532401c12182bb036e0b042ae900b09323bcc35f8ce9095e1bbc26687c105ce0e341da84250162)) (q (ReplayFast.packedGroup 6 0x1a246088c4d09c6051c39187251a521eac3d887a50a6e12d425b85030a0e14142c686251a2e31546288c4f18a619841505077856203dc085811f0882295266bc44119ad35d627180c107a2035c29a8d2b1ae9416e2e490769fcb06343e789db05ee0b2c3ac87d11fca416c53150938cda421e08582b4a0b739b44ed4fe5932e01e47f282bd210d3f9639f89db2006356c2de90768f9f063452f89db05ee17940ef826105961d643ae87d10e363f940ca814f04821f3c62b82bb1422193436f909300f6416c0d6909aa12716f45aa81bd0bfd1f3e1208a630f9e0aec62b47cf8482053c25787c70f9e416e03a807b0386157451d4fe5831a265c03c8a5f05961d7438d87cf88a604840748ce50dcf0f2c524418d85da06340a782410f9e0be47f282c10ab61f6c0e480630e2a04ec12090930dce345c07980f10992008c6c8905a9fcb1f3c17c82ed0e2a1f3c17c818d0482053c0ca82ed0bca077c13090931fca0c141a1855d0eb21f4484dcc1718e6138c0a38d290f4a14e428385050dbd1f3e0c68241029e098419b87cf0582156c3ed81c900c6021c84cc0b50072337c83cc2e105091f3e1308337031a41e415d814f04a60a1407482ed21261f243e7871b0ec6354c4e8909780f642562288120a1270aec848c2531d5639d2847c0bb20a541e613083371fcb06347be82ed060a1d6c65d82410c2d3cc6798811e8c2f11945a7845118d906360c686171fca41e415e82ed05f20c1c3ae871b0ebe1cd43ad8cbb04a63aac1438289028203a403c819f023205ac07b82b0a0f33f9417682f920f14236176908b85f220aa843c25316ba2b9462b82e703e60a140798d2f1bb20ac27f2c617031a098419b808b1fca0af483a4fe585961d6c65d8261066e0f445a7cf3d1471185e0c682ed12c20bdc30b882b860e209e3ac87d11cd9185e408881304a6266435f82e703ae185c15e863f1bce173c6a284d88c2f0bb4180875b197610a20c6c2ed1efa0c043ac875b0ebe1d743e88cbb0e6a1c6c5a78fe5058e063403c86171cda2744228812101d233941ed89d28c2f01e434485e503be09841a18e6d104e20ac4e484930d961b24272861709521b8437186570b8a12e40d090850df20a5c0d1814d01da046271cc495073e1b2a0d0c1a1033e138c71c50858ca6195c71cc6f31c7106367be83010eb21f440c64fe5969e3df417683010eb632ec3ac87d11fca01e484290872113022c5ae50878ab239b44e48e5f13aa116c843864120a1421e75586b0a10b3df4176907986021d6c65d87590fa239b4839cf3d13b13f967be82ed06021d643e88b4f031b39b44b0418b831a1ed40c5806d08692d3e130833701163df417683010eb241cc84182c720f241fc03c84af0dda1bac2e786410d3e1a843328b5316a20ce47f28b4f06a62742841c08b169a420603c807b12f941ce1308337011641cc83c807921013f961e880c11fc9420683e907f87a228f283ec6bf2082356c6158b4b0be641ee5a1819916ed41e61e8897ca0ef030410d507384c20cdc045907320eb01e45ae507392fa01ec5ae505d84a6379c66986c120b941c60e9814f057605e41038cf70bde070214fc0fd0cb20a7a837c039050941b6834810ea0d712bc3e3506984aa036c1425003a0062842833c29b00f628f2832c2ed0d91418e33c86eea0c318bc7ad505f8b4a3d0a75ac64d1d6941761298cd30d863e0282dc0af19bd41662908686a0af32d452d5055819e2d72829c14f04820832828c4a90dc1413e04f80a50252126452450058e7e356c2de9004a09b18c40ab828c9e6f356c2e58f369e373b7417587391e35412e2988694a0933364001504787ae296a821c15505092e9e2eb82330a521ba23e3c7c7174e1ba2820c4af1d061f1c37450318d7e1af4531500f8b460232806c9c3205640164ed89c3039a3d9a801c99702da276a7f4ccb5141939b62548e6c9fcb3df44ff89d1084a25f27edc55f0d6939c61708e709faf374c7b1c47509020eda7b0c13f19a93ce60e985d31e7213342948cf69e83264c2bf89869d3b32d44c94e8f88e63a3a740c6c303ae0b9a6f3c15d0c620a1a6edc499207d0a4e14982148dcf09040a786e699cb02ec8064bf38c823d125e6c15d0c620a32552c55b04851b9e142828d1e82184c37344258e9a1cfc0b684248fb7156c120814f038119de12a8cd08983032c672438d866e0dfc7b0829b179a130454c89b1139e3b3450b82530d7e0e342e585cf09320b9c801859f1fd10e364d889cf1d9a285c7c4825310b6217c35f86e90cee19c4783849905ce0e3482144c1866e0a6c7b0837f179a2a6426047418c36114c3ed41f181e607c2260c9b1139e3b3450b89fb05f6073417986b90d7e030424c84c11ab616f42e582190e822a945e482df0be2092c80244c19362273c25789fb025603046f382fb039a0bcc35c8d5b0b7a2e9c10c874109822b2c5f98c3d05220b7a260c5cf0b9615744e789b11d9a285c2f88fe909821b3427d81c5076602046ed4de7939e27ec4ba824302da2f247638c3c979b379c81889cf0182094c35f82e703ae3e24511885b10be3d1433c8e9d1f2a287c2a7815d0896117c7ed8bcc9bcf3a046f384af0aba09048074de793f6273c06084af12ea05b403c8d5b174e2f1461e8b470be23f5c02f8d3f82b6021229ec069019910a679e8994884b) (ReplayFast.packedGroup 6 0x289c7a28d5b1f6e2d3c07c8a270d7e3d146ad8fb705ce095c0a78075038a1484344885b10be06540ef826100f601dc50a8c45183605142ab871f09b217846b7856b1aa23fb46434b4f81f2289c6ad8f450a420904510885b10be053c5ae81bb191a14c450a8081010612dc6eb8cca951303e451246258c4a0212439cee10e331de438c486f80c23862392c18504651c8e11a82310a4a1c3e0318ddc8c4b37ac7864617896a17342e88f5d0d82401a25bc123015e335414243ab99be02bc1d5429184a639d46f3862905210a4e25a862485233a0426c8f6d03020aca0fbc1071d0d06361f2853a81f3063407c904683430f8452440f981f2074c17681f705f212dc18287590eb61f4465d8291029e08ec16082bb040e06842bc8c54852307dc17684b7031a03e414982bd196a0be417683050eb21f440e98993141a01e472f8a51095a0a4423c8add1516185c0948f8f04fa3a5a30bc0b51c5e1eec09844b783ee0be407c82ed096e1c5411d814f18a112de14982ed03ee0be40c683070eb632ec3ac87d101f22b946698cb513263aac50680791926397c5ae8a510116116c35a8c8b06fa0fdc641429385da07dc17c818d0e1d07de07c81d303ee053c11d872483ef07dc130833701f20bb40c6808b05961d6c3ae8cbb0e360a4c2bf8bb700f212dc5258a8b01763eea25bc57f0d7e33441398ce51f450a4e52e86bf052333441398ce51f4d07de130833701f2074c0c681f7029e08ec1038cdf017602d46b484ed0b621b0c26784d10ad639c466841f79eea0634130833701160bb4165875d0e3641d45db40f985da063407c82f9060e1d6c65d81f705220b0430b429183ee0bb407c818d05f20c1c3ae871b0eb632ec3ac873f0d72091c39182bd10de0a4403c84b712c225ac0e585c105250a46437857f15b61ae45aa8fc7188621cc67281a101d237cc0e5811900be1d4c5e582911ff921ce7a089d302da2812437c99313ae28343d8c07902da2d547e38c428e4703e40c6872283ef0bb407c818d05f20c1c3ad8cbb19fa42440c680f919fa053c17682f9060e1d643e881df04c2306c391868903ee1ec403d8e6d13a11ec662b819516ba06ec0d38c8d188a138c28581471a521e9429d83e50a6d07de3448c1b032a0d0c2af81f7038a32343da84e3190e308c0a3472385da0be4387c3070eb632ec30bccb51f7907de1a18c57032a0bb417c83070eb632ec0dd81a7191a3114271850b028e34a43d28f3d0a7507460798d9081f3347c07c825305763ddc73a40f99efa0bb4180875b1976347c130833701f2315c160861681f33df417683010eb632ec68f814f032a098419b81d1058206e40db81a503ee063417683010eb632ec3ae871b0ebe1c4c3ac8261066e1ae40ef87b116ee2a2c5448b431696138c71c850b028e1c7c39185e10e1e03e40e5875305222d3c3e3c451023d07467be818d05da0c043ae871b0eb632ec68f814f04c20cdc0e88f4d1e7201d4833807b0d7e28dc43788730afe12bc51487c705ce02ec0e28257199615542a4859b09b13ce60a78f389e9b3aac80a4f399d562d7414681bb01d23ce435a47b1941a27fc2bf8a050f62339279fc0e91e7310ec09041d19efa0bb4180875b1976098419b81d103ef01ec5a741d1831a3df417683010eb632ec68f814f18362b94571875f0e261d640ca8261066e077c5ae81bb034e323462284e30a16051c38f87230bc21c3c0e88e391ab63d1407c852119d20b840eb903503ee07d480f87a10afe0ecc81f4e3994ba29842988a3c81f31d3435c8f450c820b9c12580f90ea5074650689ff0a62283a07cc29d01ee03e471a8173017e074406b802d1c7202aa68fc18d05961d7438d875b1976098419b808b048e0bb45db807916a92ede7a0897d19ca01ec3d8c0e9212912de0c6824705961d6c65d82ed03423e2c7d041a199ca02ec13e8204831b06340e9823d096e228c45384b50342053c10386258b2a3d3a25ac5a11e7d068625b89970f620be445388a3031a08f40e982cb0eb21d7c3e88735096a1a240d086251421068603c88a51142179425486e10dc6194c32b85bd0b8a08cc0b583d103411ec625b88a71146063411e81d314c61ec466f80b51e991ec60c684b72062334c11e8f3914c512de0c6823d03a6098417684b7029e337c05a8bb70582156c6b4833705f21c540a787b0976f06340e9823d096e053c103857919be02ec83882ed176e0be418287590eb61f4465d8c558d96119c24a86e1140a19345234bb7831a08f425b907103a6337c05a814f176e0bd417687150f612ede11e8849108e3d34509472585da0b2c3ad8cbb0f61189615e905c896f063411e84b70c4a334c15e8acc8c4b063425b82ed05961d643ad875f0fa232ec38987350c4a0be43928079047a074c62a814102b62edc0cf8b4d02d60214065823098ab08f4628c1d30f612ede0e9814104fa09c40cf8cd102d611e453882310252032c6f547b19f16081a392c23d03a625ac72f89910f621c9411a8233099a01d403d80cb097615044be845b176e347c705832d0f9f02d410247b18b7a12a43714725847a074c11a84cd017e150406b8e39176e261a312c18d047a2a64130833720ce16360458b54896f08f425ac2a115ba334a150c2c718ad06362f281df04c2063445387cf1fca06540a782410582156c3ed81c900c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a420fdc6bd09363d6c76f828104ea07ec09444b7850204a21d5cb3d03322d12167c15b0f9d0a7e26484cf0bb10a4e2d786bd09363d6c76f85990402353c13d81288523170464841d18c260a0425b869082df196407e829f17de1d4434d871d051603a408c40f987d6197c3148610804b03e401282cf0526074442f885b0d7e05bc668817b0755074632b8293059e03e401281d303a20aec0c1862512ea2e0466941d18cae0a4c16780f910b6217c01281d303a2149414886170bb1074607c80250526074c167885b10be0f5c51081d1099a147c2ff47d78cb203f459c46578526315a1d4c47f02610b3e07c885f10b600941498cf70c2e3f2a149c0f9004a08f47e542918d8615ac7d941d183a6053c149820682df074c35f8ba719a638f47fa806d1c6901de12982b0804b03e403b8291004a273c0e882c10576288c4fd906b144e19340b782cf00d204c425680c117090b3e6cc8c7c82df064c63e407d88ea04a2012c0f9139e0a4403b8a8904c205bc0ca802514460b3c1bf8a27142a01f4163808b08b2355c2318b50859f310c0b689fb0e86190451182ff0c361f5a012c19503be098415e89fb00f21dac32b8d3f004905be07c89cf052201dc544826112ea0b0415d89fb02de0b3c1bf8a27142a21645d842cf9446053c1678a21178e288c030805f010204c450a84ad08b203042318bd882df03e44ba82910582053c4e7885b10be01dc5448261075605bc1bf8a27142a1afc7a28d5b00f60b9c2908b55010e0ea401b8ce5051608343028e9b1b7505be4ba82bb13f60b04511814f059e28840b78bc7838615745e1ca15176301ec5aa416f92ea0aec4fd82c11446053c0de816e8faf39b43eb86fd1ed10ea601c83a882df077c1308c4318e6305c0b784e3028e34a43d28539068611645d6c46518d921660308f9e87570b8412a83aa8f6b2d5402f8bca8ed701e40b6865700be03045e1472797c204445fb402582da195c603808b1bd602141a18b8f004a00f461f84eb029a1c9c3b58d0e8caf05b45a244b7822a044c599429180ee03e442f885b10b21ed40a7829104a605fc14280f3096d0a4607c89cf13f60bec03b88590f6a053c0b5906b0cae289c0e4851f1a2e01a40368131095a287c32c8290970b1a045ed47b5970a094c4e7816b0f6a01a40368e35056a289c32082ff05211ed6129885b10be063c29487b505692e164e78ec71709216607c8bad13f6094c158885b10be21625d6c0f9139e01dc5d8814f037e195e32b80f910b6217c25b805f010201940308131142a12b450f80c1066203f45d644b7829e12da5d8c0f9139e01dc6648974970b03045e444b7896e337c1708f3496572cac06a8b84964b2cac0688b248fb301e45a646ff85c2081232bc14f213101de07c80770cae06940e8ce13139e07447a28a2683a305ac17f81d08caf01dc07c86570576273c123897500f21bfc3ec85f31ab6289c2e48b7c8fb330ac07c82bb12ea01e43a2d07b16951bfe32b807701f20af415d824715120984045838d0dfe1d0e51182530572042c50f844b0c96117c65646ff939e0bfc129864105563144098847f093a030417381cb197d195e03b8743058e1d0c61180f900ee195c03c89cf13f605b4123907d0fb2289a32bc07718561d0c61180f900f21a244e789fb02da0bec12385e51512077c130808b071a156462880c120b60a445e38bb10e8a195c37f8d74985730ac0fe827d1e91314602f8e1d0f751f6617d81d08e8701dc54480f904c209040dc81b70582273c4fd8a2114460b3c1bf8a1500f614c45bb42cf85f6170475a87d50fb232ec3a18e69059e3d9a611c0f912e9301617384850139300e28d867e978b0fbc2434bb785fe39e25c0c07915152d6683a896a969f09dc1734b2d9bae365a148c5c90521074682d8cbd1cd901de07c807712ea273c42d885f00f207445a782531d022d645c082b50a52063c0348e35144e178c2e480c116592e06129885896b334bc0ad906e969f273c74190411f8e2d642e48a2683a303e442d885f03a2094c1588859820e1ed608086651b22008c17380af090a04ac04e466582b603cc14241d181f201dc4e7897500f227ec0a281d10acf017c70f41d192ea27ec0d4c16d01822f120a2c16d168d01de03b81a7035203e41208a21139e217c0a7819503a2289c2e0814504a605fc0c082851d02176c58e8fbf05cd051651089cf144e170442e885903be09844fd87b5028a1994359856700f6285422d8a1f0cb203f4602806d20d9159e5bb8b7d16862dbc5c084e30a4a176c2848653028e159c7844665939e0bfc0b5864105231b7c3ec874320b505164fd8a21139e289c2e08a230c9a324464a85250289074642d885f20d60a445118d57143e117c2258c8a80ef03e442d885f029e01dc1298291056207dc1428a230202042c50f845f08962c1c0e882e680ef090403b86d701f228844e785c10bbe324203bc0770cc912de05a84b68ccb03e451389cf14463d143328a1f13f6053c07e8bb7038a2d3c2af8bf180f628525dbc14f032a077c13081bb176e2fb68348bba976f2fc40b78bb6977701840874bb79ab638d46018bed00be138c0a38d290f4a14ec1a1808700122eea5a7c1c50abe1a7450a844916e901de07c89cf13f60904510868900ee1b5c32685c1192a324429081459b8219fa03bc24101f2) (ReplayFast.packedGroup 6 0x1f447178a0517ee07c47648085141212a403286e108223192768cc5705820094049826115ba2d54674808b06fe38bc5fb80fd1da23b741798ecb196a22645288ec914893b764d889bf05da32d2768c08b0ab23b42717c2c1025638bc5e580d1172d3b4617e8bf701fa3b2c65887590fa231062548c410dc53b2e049885f143e3fcc764c4ad0262032c06481f11d06008c0788eca980b008c26081d918093ad60838ea09d2f0f4451b4e8789ea16ca741c25505c604fc1ca81f11a3e13020afc0f302be0a3270fc2f91c3d39de17989fb144e288c32687409c3f12a4703c30b0dc537766e080f301e2130477a8237030e008a6e0c13d027608ca6c0c3cb130d313e6278c1103ce2e4a6bac2851a9e059265ec4f90b653146592828702ae405a59cc17d046d2cae12986310c523e02592c6c31b0127660838101004527564d1806d0461265630d899493931b047f049a3846a08c42928ddc92c33c5c0a5476b98460dfc8404617812e381a305c07912e90fd603c895e852701e44b5409385261af46668293004a1af430583f504a6024c17345c1964a034c59544b7938a27044af8f5500f226f406b80bf16a1024e24d8edf1eb6024c25b43f587ea1dac30b8b390526126c012860b1dbe3d6c2bc862b050204a404f8f1b144627ec5138ccb0c9a09145108c7d0b8233bc63c476b87ea009470f4617a0c20a4a1fac29310520fd4266c49b1dbe185c2b58d5a87eb00944d189cf05d60a4c24d86bd0c16277417c83010ebe1c4c1fa825305760af44b089d905ce01e47aa89d516a202fc04b80d703ba027c05285750ade0ed44e943f58c1600944d189cf05d6277417c83010eba1bf414989c907ea0b044ec84cd1eb50fd6305829320c20b1a149c60b004a0fd415d82bd0ed6270c4ed8a25132e297c17b82eb00f20c043af875d0e261c6c149476b804a182c1fa82bb057a3eb4012860b07ea0aec12182bd04c2195c165875b197641cc3b58c5116aa33048334c51857609840458cc106fd1dae41389c487eb0fd43b58025138628941758f7d060240143ac4aa5828209f482781e885270a4c06080d6852700944e1904f01d20a4a3b5c60b0ed60fd436b826106fe35d46e081cd05e62a947be83010eb21cfc7c34b8f968a03cc01b8128954b0fd436b860b04c20dfc5524b4590b2021a0f8c49903e11dae1fa906b004a182c160824318a2270c4ed89972006284403c876b168a37cc6f5904f171d3146012860b0582090c1fa86d704c20dfc045908116a90fd61308cbf07ea31446608c51004a32f2628c9dd139e27644e487b185961d643e88e6687eb0fd4012860b058231443d88cc113311ec61fa80250c160b0462887b11982284a648cdf31bd604a23d8c0250c160b041fa82430f61314612189ad0f62257a1fac9dd139e272416587590fa2397c4ea860b139e276c01282cb0eb632ec4d182c112c201e4179824316aa022c22d8c6d19220fd436585791aaa314267ac60519ea18d2738ca230896287a72ec64f1cb9390e5118a1708a602945ca4e3d81e6410a70fc9c5104e26c270cc6131ed1133630984cc9c271c6c08e4dc1804a27047ee89b09b3339dc6a94d699c86024c7644d518c2603a47704d3f90ee21e40114d1f99b2126443c47cb9a9e39041424657939e26c46608a268b131e343e585888c17195c35f860b199b126c76f8d5b19d215ac30b460b804a40bc66686570d7e1b5c0128261095e356c7a285bd0b96173c68f8d5120d635a419b8d3f0932182c6cc855102ae071442c81f1010d366612190829aeb0f444e84d699efa40326a8cd5b0b9e172c35f8ce91e8a12bc1298d570ce20b9c0ee8019003a026c1f784d9090e04946a7c28509fa0a2269fcd3f039a0bdc2de902b1ecd34fe1e589d29a3f009413089c3066e0f444da4ccd8cae00946668d5b1e8a148412289b11bae28947b98a20999b289432b86d704c20e34552c3d11429195e0128aa51dbe15e432b8a2713ba271417b8f530eb61ce476e80a51496403c8174657804a40bc5528ccd1eb618ac31786131dbe009432b882785f2209c1654cfd8e7a07ba32bc2f9105220b44d189d91de23d4c7aa84530eba315c64589d50dfa090c2f885f508ca0cd434886570302190429640e3825a038a666c025205e332e8078ff2999301bc0874aa5954a098465fc29b20fd2a960128aa5198232f64d889c3211a2712552c9db13ba273c01289a305d6301c3ad8cbb20e62a947d789d6954b273c01289a305d6301c3ad8cbb0eb21f4417c84930d9615e425486e30b7a2a92648c9cf13b6268c4ee82eb180e124c6664c55850e0b9c0a081cb03d52d4e0ab904d0aaa03a45a94c5193b63dcc4eb4c418b7a17fa61fc28709f24092615c2f31cd11626052858903d9308e03c8996982b042c03b4c0785f20c1a5f7c07902412f6e02f8084978f12b40984bb180f204625d3c66705692a962fe8aa50bed2e1617f80c11da12e06129908696a7071403a811a96a312b4085813096730bec17f8a128ea3173c374429388a604820fdc3350869009601281fb004a1d441498c56951312bc66c4751804a1c762d28ede8caf195c4ec43ab875630546208b5287570eac0cd819d180d195e26689c88c4b061c11c41899dde008c0c4810700ed13364ee84530999185e35e8f451ab612bc2909048899f033c5a644cd8c9a)) (q (ReplayFast.packedGroup 6 0x2cc45a58b771686015c28584e302e61cb469481470296028c0188b2702462cca030c025024e024c0b7831b047e2fd4165875b19760a5417a87590fa209845ae8ae5034e06ec0d98ce9188a3234030833b1c5d01860f88395025604b4030433b97f60a5c82840618f8e01848348d1f00450a5617685b7052a29140db857f20262de218dc127012605bc18d82c716ba0cec0f880850196019464383bd17a10cee0128ff886370094124809315322fd20b7c12701260094130816f047e0cec18d89fb00f627fc1d183368637049c0b782c1012608fc19d831b05da0bd4183875b19763aac1f2839504c20fd483383370d7e12bc76c8f451ab633a468f85d51bbe11742aa86b487eb0bb417a83070eb21f4472f807b07ea04ac0698bd087eb2fec08a8cb51916294422d8a3687cb0bb40128fb114890cee093816f067627ec0128093047e283413083a3066e0f944ff43a3941a26b42c082ed1f1a301a19dc127067605ba0c8c21f03210cee18d82ed05ea0c1c3ad875d19761c6c75582c116ba06ec0d986b51e7e0a3218dc093047e3f2a14ac5b71f9a0bb452282f5060e1d6c65d857f1f0a26da0c8ce8305cd05be0498025024e092454c826102de0fd4149860b20ce0bcc60382f50eb21d6c3e88cbb09521b8c2de83a3210105be0498025024e092454c816f13f6284c17682cb09520be43ac875b0fa232ec37185bd07460f444ff416f824e0094124829501262a64130816f05da0b2c17a87590eb61d7c3ae87d119761c4c38d833b1ef20c6c65f809307f607c40c88dd9166212a41df86e2832312a437081910dc50fee0f8821f025e3a0c3dd8a8b05cd06462de813108fe0e8c0458b3b16620a5c1e18b4b03222dba1d1c5591f1617da18dc0931532292c2548e5f0dc22904320831b01ee047c1fd843b0ab23aac355431b90ee024c18d845b07a228a219dc093004a206c40c89c51cbe26f41e589b7093207c4764858d06631f1c77c416f90b625d41e58093004a092454c885f144e285c0f8816f025637643e38ef9143e19641d18a15067611241988b690d422db21d1c55910922a1c1d187d690930d0435083888faf2dec1df8b2e8f8f07640588e3282df0f2c50b81f1012600941248a99144e217c7658ec901fa1f1c0b7821f025e1eec7418a6d05cd05be098847f02dd1f1e0458a150fae11241988e6f0d422da20b7c0fd0ab20e8c0b78b29077e2cda0b7c0fd1c4234bc032816f0f8d0e8e2f882210b9a1744804416f8bee08e41d182e1000206640b747c797fe0ef45d743fb87f621241658f790eba28a438d87c687f700944d8895f136e0bb416584950eb61d7465d871b0d922ec41fd811e9093285c1ed8a148a6f02f409442958126009409382491532098429b829513f626b4423884905963de417c84a90eb21d7c50287d10e2612640f886e30b1a0efc5e8429581260a544ba88111026360416581f116ba1d646ec87d11d92397c4c845378536422214ac02501262a645528b5d15ca022c67485590a6e0b2c3ac875b0ebe1d7465d87350e360a5407b8dd91762047c01e83f919050a563e88ae305fa0bcc35c8bfb09521b843208297052a1ab40cf87530c26078c363453781260f2c50b81f11bb202140658536954b26c44e282f505962d74254875901161f442ac8e5f0dc226f43208f288a6f009476580fd166a2eac29b81f1010a01941de8bf88a6f285c6d380a5170d049e62b812705760af429b8c231fc63b043054537804a315c09382bb057a3eb462b8127004a0aec15e809304a6098456e8b5505ce022c0e5829b053a14dc393ca2514be3d5452a810b141114de15d8b5501261f4c29b82bb057a094c17c82cb0eb21d6c3e88cbb09521b84320903f03e237640428183057114de5aa8a1703e202143da8065077a319214ec9b113820be41658f5509521d644de87d116a2042c37082291d49049e09380d501a62e5c5e5812302561c9a0dac4a9141a396c52c41ab804a3fda093c09303562a64823829d03562d5436b8c57004a09841bf8b8f175a049c24c843b1ff2390c4d841ab853a06ac5088a2514be1ec453141ab84c2315c14e82c7032a2d540d581b5182e06f463984e315ba009465c8aa517ea0b2c3ac875b0ebe1f4465d87130a6e38be14d8e388a6f3de41798cb50a6d32e614e8c57058e2d540de8c73036a305c27181ab15ba065401285e5154a2fd41658f790eb21d6c3af87d119761c4c29b8c419e7a298229bcddb1886142c09b809319d20be429b8849140a12a40f886e30b1a16f411b453785f212a472d86e10dc6227429b86530b8a32e25fac0251cee2a964d889ad138a270417688a985f212a418283091cb5163605f84c101ae03c4805431b895a0c6c219813108ea0fb4454429d804a315c1608261053a0fd4611876b05e6182c17c8f530eb21f442c680791d391636840855918810a76049858d053a2a64823429d98ae00942c689c31422289417a8f530eba1c6c3ad87390eb21d341758a6320ae0b044cb829d01ee047c5d8843b01d20f441e58a3b1492156424c81f11aaa04a46ec8ef2853b0b044cb80251386282452a80fd0cb22ec45fa829d01d21a6c16e824b154a0a2a504c8a71146024c76486e68b1b315c160826114121b5c1bf858c9413009462b82c101263b444fd89ad108e212450982ed05f2301c3ac8b551ef2) (ReplayFast.packedGroup 6 0xb9c13a8be300ee320c018834309d625820c4c62f0d8a069c3a540bd9eb618cc3158edf047e403c0c4801d001e206c43c80bd014a2e5a0c4c23f0d7a33a424d8ef11eba05f42a28ddd046e04a46d9868502aa070a063c0611eb618cc315862f1dbe15e435e8ce9099a126c012829b1c8e072c0c48249018e0b2c62b875b0ebe0a0439c87130252027c25b829585d607ba063ca27144625d451085330b7e31cc0638c788313018435e8ce9099a403c7b2802500c23b7c2bc8f5b0c5e126c0c482810252027c14a86bd0c66024c315829b1c8e072c12982f9053a3d4c1758cfc8313024c03086bd1eb618cc315862f0536391c0ec8253164a009467484cd0936064414a812901e603c40d5818916a222bc44f8f5511190a6e0308f5b0c5e0094163901b004a01847ad862f058e0a5480786bd19d2133414d8feb1eca1ec45ce89ad014a281214dc0610d7a33a47ad80250c5e0b1c14a900f099a369c5ac8feb0f623d9214acccb00c10a4e14a82b283a30a240228286835704bc66c84c0834f27144d689c105fa193473d8e631c31064609187ca82df0f5c7d341478022001c05e4127973a41545e8407787ae3a5a030c093004a049c0308253028e01dc15d824902de40c40d58a6282df051c0308077057a1c9a03bc09300c2094c0a38b25114e228c0938eb502de1afc69282e700ee0acc0ec8101206e3e520b7c09300c2094c75a8147144a2c9445388a314c60be40b781791eb238f4159812b02160404602829502462cac144416f812601841298eb5028e289401289c305d6229c451812718460c043ae871b20ee34940c88a731be6353a0a3c09300c2094c093802502de0aec12481a7028e1afc0d5c4af0ba60b9c374821f055604c20d3c2a70525051e0a3806102de0aec0498127004a0cc40e8829b05961d643ad875f0fa232ec38981a7025604b4085810103563de41bf8ddb085240fc03c81f10f8e02140118a8b19b1069e0498253004a0ae432081a703563de46ed831b0262087c17389c9164219f44ca84c9207e01e40f884cb0b190c6e24e8e991881069e129828f041e10245a8821f044e0b9c5908abd163a2b244ca80590a2205dc397871701fe036403c81a715710a6e14d82ab06750a6e01289b105e6094c15c8641063507460a3806102de0744155810b06760a6c1bfc8ab11363d54444429b804a051c030816f03a2042c0d582f30c26024c15d82ab06760b2c3ad8cbb0d92119c7bc8ddb0eba1c6c3ac87d1020204b409580f7066209841bf876b14c20a6c798437f85f21b8c2de823905ca076466c802303e2291c7aa8a4086771d0c51341d182de0a043098331028e018415d825304c20ae4320833b05da0b2c3ac875b0eba1f4465d86fd0d92122423381291d3237ac3b58a6103a22cea19dc641004a26c4179831a866301840a3809304a60094065810716a204c415c81ab093a1904179831b05961d643e88e990e82298218dc741144505be049806104a63ad40a3812702de05e47ac8e3d056604ac085810103420a5614a84d5099619f214ac2950cfa134c7fd89c8852b13242908fff004506ae4d889c1138a3d544de416f824e01840a380250126094c75a829515ca3494173807703960764096810b0202117c0b78c8b0fa639c468f82cb00461d6c0f88cbb207d051e03082bd0126094c093802503563d6411f812d057a094c0bc82b30cc219ac5928147050e0a24628813902ae32f409284d9204233642c08b16828f0af412982b30cc219ac5928e870c62051c7c290208357024c15e82531d6a0a540d5800f1026021483a4295801a33a4408808500f229ca149c223075234920d5c09304a60af475a8025164a2cac812815f051203c40918c04834f37cc54541a18d7e37f46ad419184a62c940c2821d139213620b7c9c108a6322a0a3c899112a3e02030c1270126009403089c3144a0bac0a38c23047e296c0c881a1052a05ba0d0c0610126049c0a38c23047e068452d419180c2049c0a38093184608fc512802513860bac50882f506021d7438d88a711460b040d581f1034e1afc257819102621f1c07b8ef914aa0b0445388a30882356c7a282250baa2d4c6ef41ab94b6270c52485b70b06323a0a3ca25004a270c1758a1105ea0c043af87130eb21f440a39046834f296c512816f996a298a0a3ca11114e228c0498a990dce298c24c81f11cbe163452a87c71df22822030c127012609840b78061028e069c17682cb0eb21d6c3e88cbb03560a5483382931fd10a560f883950d7e12bc7a28d5b19d2347c0c882210bae38d43e389c91df21a0a149c12702de01840d3814705961d643e8826120ce0bb465a8e6714b106ae176802504c216dc522857f136e2814523858100f61b2c6478a2908ce396c1bf41a7804a051c03a80931362217c42d8bf1144216041e58a1717ea1afc2578f451ab63d7c0c882210baa175c6478e35139213642768fc4828f024c130823f05263f8c30582cb0eb21f44733838d21010186049816f024e098418d823f00c21b5c35f8f451ab633a411382210bae38d44e483410d06051c16583370eb606ac65d8f791bb62e3c59883bd16dd051e049885f1f9a07c4198406182de2fd4165875b1976018479e8a0e80c3049c049816f063608fc5fa82cb0eb632ec0ca820f004a098414a806107f606940dc81b70362))) (q (q (ReplayFast.packedGroup 6 0x17240bc82511885073e0d7808d05961d643e882f91cf6091410782cb0eb632ec3a387590fa200944d482f90d7627bc449889714b629644df8ccf0f12161c2be846708d6396c74c81e3141a19240e781790cd609440db81b90f4a312c5a5807b0a7102360d7829314ba1b9c1d483e513ba1f2c76f8f5b0c2600944fa82e9115622bc1f786270c5a1af418d826301190f961d48a5d004a27d417483e506021d6c39c87470c121f2e2d783e11495182676f85791eb618b4309849b115622bc4fa89c51d62027c0528129149603a4046826d04c6093450943a99eb6184c01289f505d20ea41f7c4cf0c12284a1d4c025075222ac45783ef1ec90ea67ad86131dbe126c4fa82e913ba09141f28201060204a43ad80e90e8e09b412683a914251b9e14981af004a27d4531829b859622343ad42938dce0a4c0d783d7141a00944f7824d05d23d6c30982f905351d2e02282048dcf06bc14986e70e6f0be416587590fa239ea373c02513de283417490230eb632ec01289ef0dbf1e0452d45cd85d20bac4d345b584b2227a18dc179057e098c18d901d0b6a08ca149c5cd057e06bc62b82cb0eb21f4415f84a905251b7617684c8839f00940e78c57047626a465a429382f20be474c86e30c8216f476a8293025608e20e7c179188a0a3c17c86bb004a27bc52d82e9060a1d643ad87d10a22083c0b8872d19761d1c44b813715c6315c11d89bf0cd6359c310861903d6073c128466b8b0e15f40f1879e8a23144428a86de84a304dc701817083c7094430c81e30ea5195e1748609849a0a6e180829b0eb517360d782f905961d643e88e7b0fa2151617c8e6d13ad0ea67ad86270c5a3b7c24d86bd057e09140ff81f5040216640948ce905ce096407a800f007213642a483a886630bb436541af9f9606bc19844598cbe0fac217429b8e8e0a6a198cccb004a28944fd874313c50ace1f680e705c6121a0f7c5271aed06be7e58ccb1f9607bc15981af144e00944f18a23144a18740bc83310aa215740de8a1517e22dfc22c86370c122dd43028e0f02160ae2198c179095200944f18a230c3a216c42f83310af2359c3e187c90fa21bf4373810b0a8a16f42e886dd0796190450b82b904b63c1a2a2c23f0bfd0cc611f860085af385411942b3835e05e411f885b10be0094159849b1eb63b7c80785a50b220c6c2a285b500063b4a159c1af144600944f18a250c3a05e411f8c9306620b5a0d7cccb035e195c4e783e5144e2894159855d037a2f0a159c02513c6288c30e82f10b9a273a0d7c657139e0f9451386bb004a278c0d786bd1dbe403c2bc85a5142e26c405282ef039a2b2c6b48b92835f195c4e783e5144e00944e7866b0aa2157450a89e31446289430e8bf108b2324c5ae8c8b0c6e18240d784630ce60aca335c9e31446289430e82f10b9b39b43ea8cbb0d8e15e430041ef9f96216c42f802513c6289c2ad82bf0b9a3d6c76f8f01201e18b42bc85a50cd6060450b82631362282435982b7014a17c417789cf087603dc29681cd065e10840f78a1f0e6e129c1f4877f0829173615f8fcb0ab6216c42f8025137a08fc0bc81c7038200ec50481d30f96054c11885cd01921d2a504c55b057e08fc0bc81c7038200ec0b484f90c0126f67e589bd144a00945078a17148a289415f855b10b6217c4f18a370af216542d08f6d0d5a282412d863c948b273c76689b0941f216c42f802513c628dc2d385930b3e098c26c825b141d28de2ad8600941f15e4504c2bf21263b8c50f49bd9f96195e1208656932b03bc770458d897616324b0c5a71f25227e15f8f58896f00245de448985ce096c31d43ef82f20afc7ad86271dbe126c35e84b7011a122408581010a920a4c1f786b308ba04b4095848705aa08e43e383a71e5e276409480390709098e15f85490302071c0e0803b02d107ae39c82df04c607aa44accf11c45223665d87809113181c31e46e78dce288a0ddc1bb18ad21e615f82b29093054c0e0481389f216c204cc09907251f5e00c801301991d0e12687428fa7112c7cc46098c1218da307c60f07da097a135c24d04d51f2e11d817919ed1dae17c8e0684bb1b0412e82e68e970afc7b689d91da91d0e311849301de33e2393c2e9180d1b9e7388a1f0c961a42330c123172d182e2af8d268b1b12f42f145838b9216fc4eb44d3819a04c214ec0fd0539133e17a82f914250c6e0e0831b038d12de15f84b68993278c65a89ee896f3b54244c66b011902a631686d4811b125c04686d10b2e16a4054442983020ada1fdc51d09b10fd600380cc87cb0bdc17f8a26875306040e243a38abe071a1c6c38d1c99078e0f1826a871b0b847ac437f85ea3d4a19dc22d0c2d0cc630286370aa213f40e0431b80763b6a16bc1791a963b540958e4c853b0bf432c8d951cbd0a6e077826c852b13d46894293843a352a10dcb970c72305a10bc21b05ae085a0d5ceff19c1069e0248c0a8313002c009808481a339ec4df40c785f239ea05ec2eb03d5024e793828a80ef2e4c2678bc880c317547d2402580c21af40498ce91eb6133431780c7004a094c15d81f71eb205e408581011c7a04ac1494025804a024c03080c7017a1af467484cd1eb63b7c24d8fcb032a0b2c3ad873902de07c40c4807702520a040788b9d035603445e84077872a15e4130809f02460eb40f682950396) (ReplayFast.packedGroup 6 0x17721b7c36f06ce0d44651436f96ea0d345b741bb8d3e1a5c1b78b5d06fa06ec045436f8d3a1a7c6458a6d0d2e1a7c5718c8706de3802571c69f15c529b608a8bfa8d2f1a5c34f8a6c95c70ef40958bd08a2f145c6c54adb85f2129c76787d494db1a745364acb82863042552c69d0d2e1a7c2788a6d9916320c1fb8c9294c3053c7c14a5d85c23e6a14ec24d053929661768d4d1ea11ee63dc906494a3165c2bb4a4585d20c12221c49f088612c251bc7810c463a8a510c2ff0e2d1f6e16087da941f076c7c84a0d85fe39b2504c0311e551cae02e872a93df019c5dc49dd85de3aa24ebd03b1ec20a2a495c4a3125612c219fc421067d272e17c82f705ea272a4dfcb6106b62dc24dec2f30d910cfe037833e936714ac26c4617875a185a4d4c2af085d1406318850086530124194450182ba14024c9c4bb067d24ae73f878e913f128c74c48998da60b2a449c385062a0c8c26c43e380d20f8a22ac45508ae24aa40ecdd303fa0eca1d4c58707511f561768c068f9f13e42dc4337a0763d8419b45619b7232dc79143e39d8e158461043a987c60ea446447cb89de13cc143473789163bb22c1c2f907e9012602485828e5f3bbc36a47178946350a373c2550dcd1c462ce85a306591b9e171825717891b7e7b08289050e04e481d46dd89320eba36bc4f91abd1b1e25d8f0a8cd7123c24689388cc3115c388432789ee0c9a30bc4f71fa90e861d089b281cf04ac0734609991a18240cc819d168d182659f819b18110f8e1f183d91195161e2c38609033206745a446099682066c6064587985e2dc40cb8c468b07010c0238f828a8b141429c4511987a2d340cd8c4c89930bac176881c891333a466a82e687eb0bb474443ef9e7a0bb438a43e599761e321f0cb9503ce304a1d4c3df12f10cee17d8e72866f04a4011847501cd0c6e17582ed11c50c2e24f8412854b00447e9425185f207ae1858e7882a7054c09841e597d63ae431c83b283c313b467d41ab89fa18da0d0c61b0c3e27ca0c9c123076505c627e863c82a7094417340e585824132046c08d0342009407281cf1f120782072c0250342054c0b8819301c905460a887ce832702340d08d5b1e8a07ac62b415382a6023476c8f8903422fdc1eb848882a7023476c8f8901ca009411581a11e8a356c2908641095e1afc36b80f704a23a0417381d303260a9418d83a902a615540e081c30d3621646968bbb19ca002c0438c1718f62f841fa826703560cdc4f140e5804a02340d08d5b1e8a039462b81e50589063622f8c6c82df1a8463640e5811a3e246ad818d1c6a0cec7a2865d1db21afc25781a1054a009467482e70436037400c801301ca2fdc24480cd00c205bc2aa849918e604a424383a70bda31da115c6bf1999063604683e11db23e2434480251e8a094407b81a1032a356c2908641095e1afc67484cd05ce0a9418d85730752136c2aa81dd041e08ac1a08c73188631942858e490bc21e8c0c643e18022006413241a1811a12bc6ad8f450d7e0684123824903a6089c1738131004a0942152cd1f07c22262132cf891db2043a0d0c08d034208ec6ad8f45004a09941f28e351e3e0fbc7404265811a068411d8d5b1e8a13241528264899302347a28d5b034208ec01283e51c6a14842648b9d0a2206cc06a8b5c8a2308ec28882b105c234ea288c23b02fe2cb2264c0bb02dd12267d58a0c87eb0f84502431b863628320d5c9f313b6289417b82e903550c6e5108a5b05da0c6a1f7c7d704350f961288264855b0aac16241a1811a09142578d5b044e04c47a28025034209461568250875319746ef8d8d003e043a18dca2113de0b7e17a81aa84db00241fa41eb854a07ac132ce811e3d098e2d5862d0d9d0946070821a83cb07ac0f2421b8c1a097a0f5c6bf054a0aac173822d1c69079635f82a505560b9c30b8e34835f050c4ba40ff89ea18f2068c30b1cbd02360d7802501a227bc04680ff0b5e0f844f440ff804a03444f986dd13c5034604680ff01a1078e0cd8c4283c30b0c62b41cf8592315a068c3d714420a6c52d408d804a073c04689a705d61322046c08d039e092401282e901a232d40f08c171caa3d6a0f0c993028626fa068c2e905f20c1c3ad8cbb0eb21f4412486bb004a1b7c0688adb03c2265c0a18c171d76086c72a8e4f03ca31ec5f0826505bd078665d8adb0b023aec363826703d62f840f08660839f00944f1808d004a25d41248a211362050c75d85790b023b7c51241b59be600e400980f4811b02340d7c3d714b902360ca81cf01fe02320b8c2c518ad03fe2d7816e81b30ba4136408d87ae06bc04682cb0eb61d1c3ac87d1039e3b7c7ad84f50c261af417c802513de29641748e7914a206d4131820f18ae0b1414781790216310c5fb851102e20164397871701fe093c06c826c836b091416587590fa206d417c82cb0eb21f4452c8e7914a200945a8821f0911073e0d7808d039e078c39b825085271d643e880c684c7177c2c18c7884a30be401289ef14b629641748c070c3a1d643ad87d119761e243638467092a15e43718fb519ce160a0f1c2f905961d643e88e7b05961d643e8823b0a89073e0d7808d05961d643e881cf018e2b6c165875b19761d1c3ac87d1004a26a417c86bb13de225c52d8a59137e1e2466784670afa161c0f18e5b1d321b8c50686490b06)) (q (ReplayFast.packedGroup 6 0x9f42c544e7863a05c4576839d153a190c1fd8b09026e00ac56f827f033630dc555868515a50c760b88adf16823c84279857b15be139a0b8cadf0d1e190c1fd8adf0c2a04dc01580750c860fec18e838b15be09fc5a086bf09c235943b28d090bc21e940b8898f0c7216c438385e50a8918e627081710c8604dc13f8639158e142c0298b271c1a0a3c3268b31195d18e627081710c8609fc09c89b309fa2c547968caf168e2b820b8c643026e2b7c13f8b4103de066c2798ae1158e05c45a380711b4a2c546578b130a0e1a2c2f58534863b190c1fd813715be09fc5a0897903de13cc584819b1a362b1a0f7c64307f604dc09c8ad115a6066c27c89b3158104de18e813707f62bf209bc64315be04dc31c81ef150213cc538458b87fa2a3a0f7c1ef0de6162c3838b0102721b0436183171626148c26c84fd16f51c1e18b8adf0d861b0409c84f909e62b5426c46f3862e1b0c360813915da2bbc27c852309b107be56f81ef0d1f2bb4273c4f3159d07be13f85050bd613842c581ef0a6a1e946848db700ca2b7c5a08b6d1e4213cc54941ef862e2b7c36081390d122bc40f7868f0d1a2c5458f85b109ce149c74d41ef862e1b0c242847f08f204e45808b0309f21a2c0f78b048b17019401d8b410b1518e609b8adf0c2b2c242798ad0826f2d0409b803b0f7d162e1ba8088826f04dc18b827f16821b0c360813914fe2a0c53b852309b213f4542858b0c2a299c1fe8a6b14e207f431c827d14e518562f684dd1b6e34243d285350a1629bc0388da514e1162e345868f150e29f45a38a72826f09fc5a085690bd21c1c53f8a7709ba14141cd8a710f9e299c6db87650ed234243d587a50b162e0c1df8a69026e29bc1118c2c826f29dc18681370de629cc30a817115091f3e56f8685077e29a2383c0651029194e0cd805315c5190e18e8afc8be70ff455b827d15c1139e36186bd0f9d11be0318084863b1b0c35f8643063a14642ec85f315b90c7657c831d073a2d045bf846f15f20c741cd8ad288df2be418e839b073a2b7c5a084f3153a07f45ee863909fa2b8413e8b58863b190c237831d15a21afc27382270bbd139e1de8aa8863b11bc56f832f04fe2d042738a2b070a00ec5ed846f09ce190c18e8b410d7e33c45ee83bd0e0e2a32273c46f15be16c42f68b16863b11bc321831d0d860b9435f85d90bbe1494118446f8c862b7c5a0865308de3c842798a9b077a2a3418ecb4117162b0418e8b410336139c538446f8ca6190c18e8adf0d861afc300880b16220ef440686851522066c533846f152920365a08aa3151a066c4b18a688ca71794329860116221c1e35f86c30c86202c57c83bd1b6e34243d287069017089429285e28e0f2b9457c84e10a1209fc559846f16c1194e56f84f315b9190e1dd8b1c8b631b0c35e88128af70e7454944f38d861af427c81ff0b71139e02f8bbe88df00ec3dd431d95f22b7c187827f16821b0c36086bd0d7e04e4383803308de139c18e84f3073625e44c6880f101a263c19084d90eca140c2a385190a36150c4c589890bd215ec58d86430de50c762378707006609fc2d884fd0ca60c7465b8a9e8ca70ff458645b188de139c383803315be0c3c13f8b410d861b0435e86bf027216c4405839b131a203c406898f064226242bd84d90eca17a428185e116161bcc6c38521158a2c3c3298dce901716c42378adf16820e6c2f689888b6311bc383803304fe179458884e70a1214e43d28d09063911be3838adf04fe2d0409c8b87130e13f4578868908de0fe436186c10d7a2c0457f85b10a82156440584d888df2d04242847f08f2120c1fc8ba916023c842374987930e1c1a5c3c707170e261e4c380e908f2402a4c3c3fd130d2e1e36086bd09fa18d434486a316222ea458b8b4116fd2a7e28485ed1b71261e5a08b151e422a7a4b1c1fd1b4d1c1e55c898707360e74383896296ff3c845504707808a2d0427987071e422f74569470796822a743838a9292c70e741cd8963152a2d047908ae096db37ac54e4963968238ec197827f0d7a2d4c13e84f9162a258c5b68384930f2b7c5a088cb930e0f544654a8f96820e6c1ce8ab71e422a3a578c4fd15e12dee1fb8b14902b00ec5a080848cff17142df88151ef514a636086bf0a520aa433f4b6196c214e24b1c9810c46258a5b6c03b04fa062407a4b619516066c5644b5996422be41fe8ab896a701146e34b2f96221a2c5904af18d821af431a427f84fe2d4c1a18dd3165d2bae354846495bf2d04242847907623c841d7427f86862d04045416796820b940b0816709f208220d5c6890d821afc57581ab04fe2bca0d5c6890d162b7c0d58af096a72d4c1a18dd315f12d4e1ad8b5282ef1ccc0bb4b5396220fee09c84f307f52cc636086bf0a4e2cc25a5c02b063926ce36186c1062e26ca5a4c6c10d7e14a433e4b478d821afc350827e83571b0435e81aa84ff149c20f867c82e31b0435e827f02e12d0657281b115b906ae13f81aa96771b0435f867d0cfe10241478730966f192c59147318e62145a1fdc6c30d820c5c1fd4685808207f43424b35804e035403f4b31883e1a1a597cafd06972be41a58a8a965b1b0c35f85230bc52b562918ad4965309dc7224b278a1614ea571c50b1afd296617c848f14b129b6226869d89163d4234bc03109d205322eeccd11d02) (ReplayFast.packedGroup 6 0x2c443d28507184a3cb42f28e87164106ae07f8a8b00de01c455f8af909d600d408a8b2315ca06940dc8ac9162214541af83950056309455985eb03562c721afc11516462b940d28ac90a2a06e4588806f15f200fc58386c30d7a0d7c1cd8b1704021b1c2dc833f09ea2af45978e2686bf01c455f84eb006a1af467f8a2d184a077c2f285810b6e2c5a08bcaf9090a11e404f80d5073a0ec449240ff81fe2b92037caf915ca01bc588836302272a2c07fcdc915b901be01f8b0715d62b9201fc115164611fc1718483087601bc57c803f157a10cc2078d9315920ae414b89fd06be0d845888377151500fe0378115164600fc6ce8b10807f01c455f8af915ca1b0435e85070d1a0d7c1fb83f91aba2c8455c87a50502036c3b6803f01fe0e82037c1150ac614ac28e8b11022601bc1b58a8b007a35aa037c1150ac614ac28e81131592045c0378a8a82272c8c588868d159210ec23f82e309062af421982b9081e0a5c505811309fa1aaa2b1c43b022a2c8c0388abf08fe120c2b18b1109c616c478787a30bc2194c55e84331b5a364c5644653822a158c2d88ae500de2a2c08b8ac91a7a2b7208bc071157e2c8c58884e31e1e1e946948029029609843d185e10a0e10ec5728053022e383455c828f198a1aac162406f80de37fa2d8c56306ca2c422b1c6c30d8213c46c68d22822b149c08a8e2b151504567008abd15ca2d1c08a8b0689fb331455c44cd8d821afc601449d801e04ec36186c106a60d1c5888af90a3e13c426c41bb8a421b0435f8cef0d0e1024199835303762c421dbc00f032a01c455f86c30d822b740458a8b033a065c5888ac91a7204ec28f8563156613642788af9162e121423c83af01a60d741cd892487432be458b8071157e0b9424284791542082c1db81e70741013e0a181ec803b113c2208990802f285c52589e9148207ac523400f809e113c329800f0de6003c2d8849d113212c424684cd002e13f4443400f801e2264536400f8ca61a7438a801d0cfe201c00783e711711c5634e86f2803b007445e46f38cfe230c24788990639003e807800e8d3b226434e465b891e196a36ec5c9125513fe33684fe803b00746ad457b89463a4a29bc745032e067462542a384520a8a1cfc6fb0d950c6617286f2853f0d3c1b48b5e8043124c1f480ef146d007614f804e801f0084007801d0936418438e80f50a6d0a7e14f839e862b03d4094429f86320c5436e829f09fa15e42d387650af6123c38a86ca8ecb0a7c00b87c30fa21d941ea88068ecb16f425186e305f2194a38ac2ed05e6205a14fc04f0cfe0a7a345cc93191a1a2c64a46f380e2081a32dc2ed1ab11516174902289ff0afc76a44d7888a3562266c3d30a89005e00b84d7099a196c27f86f3078e21f4440844d1e7a1f343c3831c8c733ab418244ff89fe18e200bc021002e00742578a9904ca134a383c55d010d1bce247848d110119fe1cf865b893218e2329c3d50fd50e7e1e3839e8c731afc544404f90be013c33f800f0042194c807801d1dbe16943fb80171a7e206c0528f5b0c2615e431c865b1ea627743ad468f8b4a1b3a32dc65b0ca513f624b84fc8cff19fc027468582421c6c3ae83048cff194c42f865b0bc6229a32dc2f705f220b454c88ae8ca702343fb46439cfa1a520f5c2f903d518e6077804e8c2b125c75345f384a62e9a0f5c2e903d5178e17887150f0116c635e849b19b1162e17690228af70f54400456f85f21c5a2a2c3d50ff51416446879089ff217c24c885707be1faa27ec319062a3b5a279cc6306be31621a4c34918b5139e708840089bb156c206c23f0bf10fee11e8ce6873f0f543f6431d894212c2027c7f7004a20f2015c36909c200ac1908767009d0c5e2b5856f0469013e02780d306d201fa15ac4e30a7109fe30b8f33025107be24584b082e300944664167881a2af2038cb4100e22fac57284ff16a63394705416187aa233a09bc3bb15f901c613f8b41027204dc03a864307f605840b88c2d0a56341c03889b3051e13f40b38da50446346c688838b0812107c0f782b515de0efc55342b596961d9468487b30f4a0ad458c83bf155d0ad615a83bf1636141c32d42b5955a2ac43458e2c83df2c2c1df8aa882cf190c0b88b411a0e01c429583fb026e01d417181ef1a3634441c58421083e2aec15a8111156a011413e812302cd07be09c864302e226cc27e84db1682341c0b0813704fe17b45678b4b1a121e9456b8acd05522b64283868b0a6905c60b88acf02c209fc09b864307f605c456885ed169634243d28f1d158105c632183fb02e22c420d5c227165905c60b0813715be09fc5a086c30d7e17b426e81711586142c0cd80531e3a194c3d1820f0bc238340d5839f152e2f7434284bb154e37442f18aee83570a3c32183fb026e01d456f827f16821afc4bc898f071610ec59881ab15e6262c32c845b130905c613f813702c217b45a58d090f4a3c7456441618c860c5c5a086c30d8204e40b8831d15da0e7454e804103de2c4c29184d909fa2c5456981fd0be605820f7c31d15da190c1fd8b0909c20c3413f8b410d7a1afc09c85bd0bd614142738ac7136613f458a84f303de17ec6dc899d133619fc3d244f3863a2bb4321813909ce2b1c4d984fd162a0fdc58080711682341c2958171073a2a7402081fd02c23444210841f1842))))) (q (q (q (ReplayFast.packedGroup 6 0x29421f8c44509610f9624f81ee87730fb40818432876f0064009800e875f19d4337806e87431b4c258439f85da3a12029c4a309161bec3c040298052065c0298cc31c1907e60fc82e6835b02343f940cf8da211cc3758ce90359029e04780cf014e37820a5c4c5057a094c26384bb0295000e2908d0b0ad6000a1ccc56b0a4601ba1cbc2ed1fbd0dde17186bd00e20a1431e436b8d0640a433e40438086185c19684fb0da902562b680950725003e00786de86c7003c4eb435f801e3fba1aac00f0e5d0d2e0078f60866f003c19b433f801e1222199c00f20750ad600789d88557003c5954061801e0182154c00f09810a9e007870a852b003c80e41bd801e3cda0ddc00f1f2906b60078dde8357003c7ab4173801e3c420b3c00f1d35052e0078f80826f003c7ae4135801e3db208bc00f1df104560078f008227003c77840ff801e3c1a055c00f1ddd02260078d908007003c001406f801e1362011c00f0045019e4178821104a3d54419405d891e128c1cf405b892628da02acd63015500fe6878767166900d61f2875a80630edc01f8b1100622bf4572847f090600d402a869f0d52019c2178b0701120d541a38a8b15f206f401e8db480ab00d401f8b1100622bf4572847f0906016c28d84cd00aa0aac218805d01fd016e01a803f162200c457e8ae508fe120c037842f0872017402d8e1b06a22a2a07fc56500b5022655e8b2305c60d5424e8a8b15920ae40de829712d101be01a803115fa11841a68b0680b736ac1a540558d821afc28d867c806b00fc588803115fa2b9435f805b0812019c01a8ac9035a2d244c18b3712fd00d6572803f1622015401a40678d3e1aa4591840b160d00d6007803f1622019c58e851900b610240188afd15ca01c455f86c30d821af435f88091302260c6d884d91642136c2788af9006a1cb46e7828f0cb21a1c5914067806204da02ec03f16220154572405b807e2c440188afd15ca019c0378b1d0a1e016c3b9873301122b2402e817315ba06e435f85c91305022623f84831a8210e421886a10a51016e28b83331592016c6a08abc80df003c033803f162200c457e8ae500e22afc36186c108fe1af4241851900aa20244c08db109b22c8426d84f115f200d43b785171592350421c8aa50a5100d601a8d290c46052a033c03f16222b944bd805583722b7201fc03115fa0c3c5728071157e04d423f86bf0906138c02a8b0706a6022458e8067164610bc205868d146a28c401f897b057e16fc2e2908513f9019e5728071157e019c0cc819d15921d5c545406781122c740188afd00aa2c1c1a98ae50d7e019c2948ac9167612ec0378681051e0aac0b3873080df00c457e8089163a0154583835300e22afc56e850915ca11fc24184090862145c68c806f00522a2a033c3530a1201c455f84e30d121a6c29d8b210f4a1e8c6948d6f14122e241e18ab9157a2acc06d82ab00ce1cac0878ac908121d5c7898a8a811300c457e8055160e0d4c2848ae500e22afc360847f0d7e120c0448ac90a4a03fc68e82a90eae1a6c3438a8b164210240ce8f131b7a1eba07fc00f0d821b0c0188afd00aa2c1c0448ac91b0e0d4c2978ae508fe1af42418b23085e102c3468a3314621aac318861309f6279457c83f307f233e412683b713fa0afc4bd408986a601c455f84e3033201740448b231e1e36f4289408980ba01c455f819906a61424271852116761a2459381750f460a3c6b781ba80ab015407f8a8a80ab2b9402a86a10a522b2401f803115fa14240388abf00520d5c59d84bb0a422c740378c271e2501be0388abf0d861af43b787711a521e9c3cb82b503be17942f385b3162d015601f803115fa2b9423f8483164603fc545835700aa2af421c84110f3225ec0448ac880ab00c457e80ff15160d5c0388abf00522c8c01f850909c614bc18781350d7a1afc0378ac900aa368c3448b2f022a0a3c0898dcf0e622c5c39687330c96191469484b9147e15f43cb405586ae01540388abf005214243d187a70bc235bc38483b91e2601fc20480c113de2aca08ac03115fa0d5c0388abf0052142427186bf022a06ac32781171e2635c46b641ab8e62192c501411783be14bc597868906ae01c455f80290a12138c18781350d7a193c3238f130ede1dc4694879f0f4e052c2be82b504c22c5c2f28294822b1af435f8a3f0c9a2802089c6c10d7a13d431a406f80e22afc271803115fa2b9435f82a700de02260d28adc80df0d5c284898312ce19643268dbf1e2500fe5728071157e06740894031876e2b9401f8b0700de00c4588851d1b5e37342b28abd157206f40888a8a806301bc572803106d22a2c032803d011206dc56e403180e22afc271806f007e2c1c08a8b2315ca121423c8117157a06ac0188ab91c6e13dc37b8123076906ae38f8d290bc21e946d68f2d15922c8409d84fb136500c60388abf00621b0435e814b1412098459086a71b3d045e01f8b0700de04545918ae500e22afc19f84210976383c71b8b2115723cb46958a0880df2b7407f8a8b00de2be408a8b2314ca1b0c35b86bd0d7e045c55081ab1302260c1af897907320e6c1cb8b17040216e42db895d09ea17c43c68b21163a1f3436c83f10ea90d7e03780ff1516045c55081ab00e22afc57c84eb006a045459186c3090a11e435e8395075e36141008c3b1a12) (q (ReplayFast.packedGroup 6 0x104c268883510760bb424f81ef0de21e6c16c879c89a3158c24f84d103dd158e01287f489a30c4c18783110f1e1e6c3bf87850ec6105416c82d101ee03f418285f31089104e268849f082607ba268c85d09a22272209c4930d720c4c188878f0f221e6c3c287790ec60b6416884cb060a21921e2c313061e0c4445288c1093e07bc3c787750efe105420980f70c8238d437480bf0b7a0f1229bc50d093e08ac436889903dd143611588ac8a0f03bc28344cb861a0c4c26545078c3e101227ec627026d139618683130f02188c6be42df8c8203f416f44e3837206dc1c544df8ec61c0431c44d984a6424a26accb300dd134618683130c36124c6be8f3c88e3124c23844cb8c36124c1ff4471861a0c4c18886b90c3639842384405880a11a420344c982461d2c07a44c382e211b61ea88c6881705d409843f5804a252a1f9c253057638f40fb8022875f094c748828b057639021ccc1d304b2081c1fd804100450d8e2ac838a80b7113c3c0805b0f9a11b42b141a1834227c43118a5e86ab08ec7264337891e39ac72c43338816279a15acc49052e3002006c00d0d350ac60068644855b00341f942ab801a0e62154c00d075d000e0068002829700340a54291801a0d8a147c00d06a908460068892837b003419b41bb801a0cca0d6c00d056906ae00682aa80c300340304175801a0aa20b3c00d037904fe00681ba827b00340d5413b801a059a09bc00d026d04d60068134822f003408b4115801a0452089c00d022503fe00680fe815700340554139801a1e82037c00d00dd008e011800d801a13f2099c4571ab1019e2fa8ede8053311460d819716b9006e6468c450332306a00ac5370e8a303c0cd8c38801b019c09c800d0266200c25487d50ec21e1c28787f2801b04e409986ef001a005400d8029047e0214033813b027a04fc3ea82f909521d643e88e990dc60f5432085bd1022009411c807902562d7415c82c282730ab442d413380362a64014406789b2228c26c886700af12842b24029835a0f541e987f88037141c014813309b2006c421884f109a207c4258d530eb2211c3e8857a80371364099850709a2132c2ed81ad0272006c02b8831117e0a4445940578bc2123c1768f0507ea0c1c30987590fa2015c2518a59113e3964371843b0c8217a435788b080af0f54401401b8a0e04cc26c81ad02721784123801b03720b2c3ac875b0fa232ec03382ed1e0a15b42bc861302ea22d42bf8057110505d62518a59113e3964371843b0c8217a435588b0827304cc43083e70fcd019e41888bf0af622ca02bc0bb0db100a600d8ce909a2132c09985070bb60a3c0ef84d9098604ec0068015027e091c5648b1d00ae019c09582b9056237c4710856b0051019e5a884c90422019a02bc031068619f409d8ac9032a0a3c09f8689057e157c158812b16221324271805702e900a65458ac90cfa2c4459084df0a1600a2099c50700361364099886b106622fc2f08d530eb632ec09c8883092a0fd41cf86130af21b6409185b70f0220fa099c01b02661f9c09c885507be216a099c4d90036135409988a302720f7c43f41338036178409981398176169c36c41338faa1d6c65d87590fa20bb426a801b0bca077c0998139104621dc3ef848f113e15b42f7839f0a1a180c27285c70f52163a09cc7d50eb632ec09f8139092a160c1cf86130af21b64091828b07be1e0441c44d589b21ffc84687e289932acc674401b8036216c00d82ad87aa1f9a00dc2ad00360f543f142ad80360ab41ea87e0855b136426482f7060e1d6439f81cd21160ab400d824307aa18da156c7ff1f0e22fa00fc7d11419006e26c88a31052354c3ac873f1032073417b87f3004a005400d80cd0bc633044558e35043216f426a86e9003e0ab231bc7e305ee1b7a27ac44f14b1135626c84c3001a04f400a84d500361bbc35f84af067e0334098801f0c6e0f542f184f5179d007e00a801f04c91bbe1ea88aa8dbf0bb4183875b197604fc09c84930f023cf41fa87e50ffa184c16082868db304f409c820a8acb159416546c79a0e26a235bc4970da91a6e06580c900460ad42da46978ab608fc0e3803b0381063e09c802303b2022460e818e8d1b002c003810e89670bcc25945ef89461daa207c2e104b6103a155c2bd0555109617d842486ef1b041bb41f980e207e20f0c5ef03c10ee625683b8876f002c1db45f3857a17ca133c2670d2d02561d380948cff166c7ce467d80e22afa329c2f71e350ca6193832883ff07fc40e42df85d20b7a323c0711f510a56172829487e712ac37783f3075d191625583af0dd518860e989608c331af417345e7849a03622f1c0c11051178617c82f7106517163108619097116e637482271c6916de09f8139051514265f985088b670bb47cb86c88b63124c30d843f0f71110e68184428adb123c832456b8986135415d82bf0c6d15963b085638f0e143a226c44d03dd14ee3508f448a57123c294c44f0a2b12846ac45138946143e22781ee8a131a4473e82ca8a0f1afc67444fd827a04fc56e82e689f7126c09444f5913620e430e88a289d70be42f144d98d7a33a21d0c3a1059513362c886ed08e6342a260c6751c2d12762e986ee89130f341e9892888c325244a6864d1215103e11a81730461102e012892687f308d46e082a887ef094c75043f383b6) (ReplayFast.packedGroup 6 0x132401c804502a2088c1648029190633fc60d436183a6339405d8499095a0d841f680dd04ba0ee4384843105ce149c038806f0b5a082a1b0c1d319ca0e540ef80f51a66132401c804502a2088c164802919062d746458c1b06c233fa31ec48107da34cc1d8451d8db2074c38a80f50de60114113820b0cfe16b438583c51bea15ec037863d0a3a1aaa38acce5000e02ec25683ed01ba3c0c173870b00e2082a36cc0070fae1b62385c5ad0b360f14219843507d6182e31e86af0d56182c16147099df619fa380c1090256045c37dc0891c651bde05a8116860f0be43ea830705d20f4c4fb46f383a613246738205025207e423a86f30cda086a379c4390de610ca0a8c1d30476054237ac3ed095a0ee421c86f388b61bbe68d8e2919ed1b4e21c86d3086119de25680c90cee05d2371c03909f51b7e00386d99c3a03d2369c43b0d3719042b74695803219de1f68e508bb702bc2ed466785f2128c226466583a608f4102429982da0a6232fc93707ba253a322c9130e86240a31fc3c7122d004e48683dd1211001e009800701e918e60888be28c6f074c26480dd0c31188600c80dd1c11180e227845314a517ce09b85fc8bdf02942f3c0ef13b9178e30f86948b5705e415c406d80da08c2259c5ab09de403c2598415079629022f0c0ef1d5d176e05a802284c7098c6ad85db1e8916ae25985aa8bb7197403045c783b23ad400745c58b8636822d5c08d082916662d5859900dd0636227818c83ef0aec0a78253205241e40fb866503aa03c401140d98c3e03bc06c45b7897e38c22c7c241109115fe2ad86ac8af71b0469b456d817633941738b290415159653082470411011e02385c4800b011c0024563808e1e7a25cc047097114de02386f4896b07540d640b98b4e074c11e84b507f6272418c80b9026e19dc1fc450d8b4e02ec74744f58702149c7e444ef8966295450f8415004a0a6c4f644ed847a1882273c25902e90b4e24782d284ab0bec66340e7847a074c25a89c9059e04dc11a83f901e219dc12a848301cd13360f88253057a3a4475a83b70376132e0ba87c689670f5420a448d85ee073481644438942115c221433b849a0cea1b5c9c906d5054e74081530fae097a228c7c7004510de09d8398882b1054250893c882b24f420a845081c316ac030406d81c201b220ac437201e1052238c2f905d620aa20ac41508a30f4c49f4415882a11444764415882a2a644a2445192862464176848f05ee11362278d58882b10544a14437878e24c220ac4f51231043e7348d03089901b6036810e88271b4c3ea43ff85da0c2672d830920450d06293834087bf153c30043419a220d040358e348153199c75b847b07be36a431f85cf0b96044c054806e87bf096c78a40cf8d7a3d0c317859d0b22033a1e2c6690cbe01ba1d3c1d903590c361f5861085a3172c2664047808e0b44186845311390c36168885d0fea011c220888b074e22942288871061a10521d3c2d1004a0a6c41d4371894e1daa189c4ad022e04c2187ccdb0bcd0c36186830f201e0454021833519310c4627784ed0d9d0b4e2c084b285a3113c023c3c5008e0b442b2848f05a50b461b882d11122011c18888750626403c447431387ce1fba188c3df0fdd0b461e28047074e21a417c84a30d760c4c188848b0a1e1bc43cd82d10f390e9e1e28047074e03a42518436874f011c20983a710c60f9c3f443a7808e0f1423884fb09361af425186bb061a0c4c188848b09621bc43c88779074e1b3c30983fe874f0c3418783ad074e2ba420e8ae688e3104c0238471091a0f4c43d4413878a104c0234471878a011c169c4a305a5104e251900f0916010c2094437861a0c4c24584e703dd011e02383c5886e0f14238850d114911c624584708983173c2604471886e0f14265847110d1132e238822b10d911c625082d288870bd46ac43c588860f1443284cb0ef61f2473482d1094211c21e2c3c50885139633c8b80888722b444e885d0fea009441d861d059622743ae86fd17e61a4221bc3710886139421b8ed9112110de21b8ed90fdd10de1ea8025086e20ea272c37108862304456886d078b12841e2410387da040c0788dca8887110c76f822b110a168c45b88ad07ce2012221c443045622b41ee88b6888704541e3888b088622b2268c45b1dcd110e2e79010885b3d14211842d194510de24984e4882b0f5c44b43c5891e0bb41e242db891e110c3c442d389621e6c3b1831306220b4c37882d905a20c12169c2db05a60c12209c30d06260c4457b8af50de10f1618983111ab20b6416d86f086e30f141b88047808e22942b1885d09d620ea023c30d0ac6217441d82f905d203bc182875b0ef210143098f5a8087126c02184fb008e3ccc19684f70d9d100635386d086e30f142538409061a0c3c245841306e22ba4573845d06ea100453a4371878a104c24584a708120c3c1b8845d15f610dc2008a7a86e30f14209848b094e0c3c1b8840189620c34189830f0f1e1e443bf8779082a0444200437186e22bec1bd8a7886e30db41b88a7a886f01944c984368827122c25386bb06260c4437843c58a6e0f1420988ad093e124c189830f09ca13441f288410c821e3c3c8877f0ef2105426580f701fa22ec428856b857a30822b2c3d50fd11346189830f061634141f244138926139435c83130622))) (q (q (ReplayFast.packedGroup 6 0x7cc0098241034a17d46f981fe83f3122c06d864101e6017c0348197002607e425d854303ff0cb41c241f98276414c16381f306be0574026c029009907ce1708f7e834b057480a9044832f094c15c40138916036c01f80130c9a0bf46bc892a81b7036c491895912ae186c3dc40db8ade288447440118b5e0042056c5ad0b3601ba01cc6fb004500460d281f300222d4405d83d503f200e40568ce5000e348c26384bb0cd2182a056c01103e612b4210813080730f5405d801116a207cc0d281f919ca001c2568499066a116c5e380db0e02109c6998039008a1c241b185d9032e345c05686c6832f0d0c2278ba317b231245ba8c351952065c61841f983fe122c2dd82c5041a0be4227872d08ca10ec20f836d06e624ac1d9868b0b4e35e20f9c01103f206940f98ce507aa2f1c4a080bb0912169c1d941ff8c8a25620f9cce516a212b422d84591c8a02ec0ff80db03e61c020ffcce5000e116c5a884ad017609cc21883250e163d8a0fcc01116a20f540d282c503f211542328c8a83f307e400883d516a206941068ce50176122c01f81ff01b61c046998039070507fe25686d304e610d41f583ed18061bd20fcc01107aa2d440d2820d0876122c01f82f912563d443cd87630b9207d4276830683eb1c9c47241a5802212b467280bb03e203c43808130807f248c4ac8957072e244a008c5af002200fc0d281f500d6339410581f90db207fc377420b895a339409580bb0a3907e6008803f034a07d40358ce501760f5421d8df90db2349c68d80ad002a01320fac06b02560cd422d8ce50db207d40e980450e2a03d20fac4ad19ca02ec36c81d3041616b42cd870b0af601ba0d2c03f002204ac0fa8465034907d60fa81a5834a33920fac34319ca02ec24c836d0db20ec40e9871f090a1ca201fc03f19ca004405d81f5008a374c07a80dd03f20eca139c4ad062a10c2106c9231242247c482833711f107d6672812b002202ec24c81f50db212b40e9820b0c7a16b42cd83c5087107d601f8ce50256004423281a586c21b6201fcce50256004400381f5007e069403880dd05ce074c3eb41f5895a339405d845b086a37d421884591d7e0fb418a81f39d02154c37a403f8022339401f82c9034a03743eb81d315ca0b9a0d2c34319ca03d438f826c807f339405d803f01ea1f5c056c1d30476081201fc00902a20332008c03f0b5e004201fcce501e207c43b8401199ca03c40f884ad0256102c05d8499002201c4141814f02ba09dc13e873103f21dbc1f18c15011207cc02f85110eca0d7c26184350a360e22008cce5025602ec24c8011007e02b40dd838f0ed102b61ea812b002200fc07c8ce501e207c4256840b00be01a433f80ad079a2322056c01500521aa434f8434809b234c4638a5911a100fe07c84ad19ca03c40f8840b08b610d42188df50cd2120c139401199ca03c40f884ad0256102c05d849907aa00440dd80891b2e0e3c4e482050af2169c2d6859b00de1da412381950c6a177c0ef84090686152c01f852d0ece145c3dd848708360b3a01fc181034a3cec345891f12aa272c782401199ca03c40f884ad0256102c05f805f00d21db400882e307d6272421c867319ea0b1c80a4011895a1db41a18ce50176077c20480111392082c3b385ad0b36152c6c640118022339407883f3032a12b40f8804d0eda0d0c20580bb09320f5417082e5015a351c10685570a960d7c1f582d5009a1ed45cb8c17007e317a056c1df03ea09042ef819506860e541da8481087233d41dd80ad17222e945c68d8f173d0eee5b783bb16f902b659a80270e0a1c34056477180d61dc404489c88ecf06540e285171bc914462328dd31ec610c2261c43b076a120421c86410a361444261476587d60c3421886410876130c28883790765130e24584c30ade26844cf839712e1145e33e8aa115922bf4588802d0a2e35c43cb42e381761d9c21a843105c6120c3b285ad06463d8a3b3c06919ca02ec24c877308361c24171867b1b1a16b477442e399ea0b1c14382e30ecd1dce21c8481076a169c2d682470c6a40f478c82868edb339405d849908ca1db4218477183e2339405d849900d606ec044838f0e62082c2d6859b00de0cd43b4476f99ca02ec0ae827703f23a041e284350872116c7eb42738ede09cc71f8fdb0ecd1dbe740835f0aa618c4819467f80d2017c00882c10fb607142ef85550a9219fc7f3476d89021da61d88e8b07691d9e67280bb05c240f42b685a7048d1d96129867b06bd1d5e1208d46851b04a423c84fb01ce102c0a88cd302b60a347b847558c36100a3a5c0f300d60cd404489c90e6204ec1054745881605440ad808b00950ca677283288e670b04323824704091cc60388b4e8e5f384c3c9428d9b760b1c14642cf889e322a13ac1030dee11dc04e815b08ea042c25681d301ce054410586c7112a08e2084c15b025211e407c8335021218c4037835f03ae09d4167820b0d6616542af82468213056c145828d0d560b841608559048e0b3a04ec109022e022404e439181f2040c08486f7021603cc0dd8089013a12141c88de505ce38fc39783c5154a1ad2397cdef0d62154c69346f7815e1bda18ac47507da0c5237acd3300720e1a2a9c5470aa601ba379c4ad047a04c437a86f28e5b0b14645472b81de016a38fc1d319ca0e540ef80f51a66) (ReplayFast.packedGroup 6 0x66460b41a5991a2d740cd8c448293017c6144109840a2d4c10484f9040903860c1810d1bed036e241860f05cd02d62a8858e81670e0401e8388813b18c42a686b481130bd417b88e680fb0f1c49d405b892e0a3a029c0610559012e5e580d316a900fe1ab8ca4807300e4059802280230f4c1e38934801302d40088109001212ac35f8e35007e012c0298f4500b6119420d80891ab601f42e5806920a60aa424382c702ba41140929078811312ac24c80bb0e120ecc19182a880d7048c0d2405b80120044084804b1e8a014c073906b007e38d41ea844f03be356c62485cb0552136c0ae8d97186a21640358b750292328a025c3d5016a0024008871d0b76016c6c1804a80b7255439588fe8023002400881f500b601f625586bf1e8a356c20d8d4880b702d400481091c6a00440fa84650916113c06d849b008613ec04e807d00b61ba203ec00900fa13ec24d84ab0d7e01a4243841d07da022442c83850a3237540f985dc811313ec07980e901120b9c0f98dd5070a01d4070812081b700240848e35016a00440fa83d509561afc6ab8f451ab6106c0348487024a036c08182c50b76324c6c1865e81b719d425586bf01b60a342ee8f1f1bae0b8425e8d0d0ac9036e33786bf01b6097c74082a883eb042400481f5024602d47a28679089e30043968be70206176c088885916e907d60048109016a113c0fb81f4813b027436c41f79e8a19d433c84ab0d7e356c39680f3020617742058dd703e507d60048109016a3d1433a8679089e12ac35f8d5b0e5a040c14685dd1bae29746454109889e00240958f45085a108c1de8bd881b712ec06d40e18e361e4c18e40db897e12f412f8d60816b3b64004409d8256074c30c84ab0c6e089c2dc90631d7d01f608184ab00fa02d437b840a80fb074c4e486bf19a2126c27d805b03e6038437440698ae2026202dc66f0cea166414781f31d0100467a286750cde355c35f801103a60132029c4ab20c619e45a881f702162e2c0cb404d815a15b2025cd57058a324a01fc5950b420ac2008c6bf1ab63d146ab866f0cea3c7c05681d70ad900261ea8011007e24ec004871d07ba254a01fc44f0d3a0f54008891700121c741ee891c801300241ea8011007e24ec1ec892e807f002400883d5007e19ac227804b12720f64496404b88263d4201fc00900220f5448a83d9122d004e15e84d88013113c1ea80110cd600fc5a8804d007e2d4400483d5002219ac2518013096219043c8879b19761d8c025805305f234c4522890080a724843c088f88097116c5e386f7077212b41c8812908ea11dc217809d04ea042201fc00908b60f54008866b0096016c25184b10f361d8c01f866d1e06042c1dc84751bea01ac2ed81290db21bcc105403f87aa012c02d800908b6004433580130c820ee4256812b086a00fc219806b09060fac2ed825f02520b9c0e986d8809700241ea80110cd6012c320866d00260136491895912260bb417a85148097002408184ad08b604ac21a803f086601ac24185db025203cc3a5817501121ccc173827b0d5d004e38b856f05fa2412004c00907aa0044009403f88ea307a009c66b16a2113c01f84a309621e6c3b18013123e25542c5890e80273bb448287d5122100261ea844f0026119402983d50022113c0098465025612b4026806b02060ca42ed8c9f1746012c00480f30e8a0332025c66b089e1194095803100d605d40448d1b01b6362415a8f2480270f54227804b0026014e2dd805b04ee32aa009c01102560134256806b0206176c00980f3051a09b2009c04d00d60f54008866b089e040c2ed804b02562c1c25681750112036c6c48641002610cc3a5807c809701341ea844f002219ac20f8373009616ec02d84a309621e3c3cd87d10ec601a40298d830d160b2411d8c7a80d318fc50681f48097013403581030bb601341ba836d00d2056c079804a80d30f54008866b089e040c026837308420cd4256806b081602244e48069025211e46c4803f002618fc09d89cb0bee16f4495406987aa00442278103009a01ac04484ad0842102c20f87310e960814009824705763082026c04d07aa01a40fe404d88ca07e402683d503fb122c22785bb00b61cb4655810b1b0610d434d891e83f301341ea806980d202d41ea848b089e1bdc21a810302ea07fa034c48b095a04ac0818431086a11d4320812901e605d422780da809b00441ea81f9016a1bdc02681230876122c02d84a309621e6c3b184ad00d210e41f681750c7e0be436e81f480d3016c21d86410836036c2b781750a7e0832026c3d503f202bc09180b50022122c21d84ad0256040c0ba802301b6017c03486410872065c1f5803f002618fc17c892b0b7a09cc163804d0406168481c404d84e610ec02681fd0bf909ce2ae875683f30f5424581f904e604a423a84730256016c36989210e5623e202dc90301de016a13bcd8300a7255402988fe84e710ec1ea8011091607e4074805b094612c43cd8763024a12b413981d304ee0fec332823d0b2a01c434a84c884ef0f54074805b0022082e183820a80b7256402d890284e707e436c420b923a0f7448b41f987aa0044245843b03f204a423a84730256040c21c828d03ff190406d41f981e203cc1ea8011091610ec09584ad02ea036c320843909060fac0fc80891bca0b9c6c4903d04f6)) (q (ReplayFast.packedGroup 6 0x11a16cd00f008d0ad616c86c51f120b6c1ea88f7056223942518013056a13ba16dc2d91f12123c3628d530ec21e1c0ff851309de004c16842d985b23b6436284ef0267123c09942d993960b6417683050ec21e1c28983d512250b6617a844f0942196a168c3d512050ad6176848f09ad0ab675c8e4b0bf1078e63981e316a90a964df829986b20d941b38b6284b7068464942558882180a09fc13f059503ee2538254815702ac6ad825b0b9e03ea0c7c301028603bc0c7427788a6178a02dc44b04ed014e02d85970b52014c154862b0619016e24b86d5141e016c31985d705590a3e66e8a44851b37b415c404589363acc02242778c9639945db4275828625aa12dc4c104e9034617c80d084b30fa43aa420f8dda1bac6fd85211e3e1a0c20d8efa840710943ac87c4831f336c137417784ba0fe20a5c2c91b120b1a09fc5330c85046e641839d173903ee7a2818f0d05011e13b848b008d03867e18259023502ae1688d5b1e8a173c338813f0226096a02ec4570741007e22284a305fa196402e84690e2d0046008848b003d017672f80fd0155007e00c83c7003e290c0ff879b0ec60b2c50e401f803e011c25186bb078e006402e9061096611140ff878f0fa21dfc50c864b1cf21e2c16c83e90de20f04185405d803212cc0ff87910ef200641e384b31eb6184c4ca89e0803f007c023c0190405007e1e38a1d008e0f1c00c805d096611140ff878f0f221e4c3e8877919761c6c72f8a1b13f2094c15e891701c226bc4de86131d220a1c39881d1003e171c4e6401f83fe007c3c740e181c2052c4b9405d808e0f1c00c84b303fe1e3c3c887d11976286c50c8c2b176e26bc07389cc808f0f1c00c84b3051a27840ff878f0fa2397c4fc81ff0f1e1f4414c89af14361114178805d0afa07fc3c88cbb0d92245c429878f0fa2397c3c9871b0f2a1cd4147820f001a25cc0a180791ede067c0d180fb0a1605dc023428f83fe1e3c3e8828e853302bc147ca0d13990a361e389e1078e00642598a1905b6286a117d05f045d0a163bf8f46831f356c2e58a991e8a1afc302860d0d1e0b9c0ee8fb9031d097e0dd812884ab03f432c8cd6845f18bc7a182bd04a616742c88c3f026a15fa104c6231329041615e82531d2207441438e811bce1cc409a8104840704cc25941ff893e0fc20edcced204501b60368e3483ab0bdc522418f854a38d20b4c64119ad057e07e825482b70bec14c415983b236220a5c2530576053c1428d511ce904ce24f84450741046e0a881750569029e129861903aa3a040534105896a308205ec2e9028602f416e82688203094c15d8e3d035a3d62006c2bf047e05e434b800d1c9a0e9c1c640af83a608f4057857b0b4204ec09b8724815f08f40e983fb063202bc0ff82e70462032c1cc40e1857a094c6f38e81026a3084080810701ee34d40ca8079023603a4748828506ee056c0c78d888157196420b40a7857a18bc6f381d1026a06b4610407d8af604da020c6270d5500660208ed9078e09dc02080090032029c83081db00f9029e1e3800904ee029c00c807d891614a417c82f5140d0066004804104ee0f1c12f807d0032038417c80aa81c30384055c93b07ce293200cc25f008201f4004801909363d6c08a862d0ba215040c28b51021602ac0b18df70412032c6488401089e0ea200cc3c704ee002412f804100fa076c24586670031038625181db0916113203ec66d057a052c12980f90ad60384592806f020a06ac6a7815f00460a1c0ec873080830564115813308ae0f1c13b8041001201f40b482eb0e6e26aa0b4cc070eb21f4472c83d5121105661e3800904ee029c02083d50cd605a2099c3c7040501060048277078e097c5a8822f02b201f4101813305d6076c146804107ce26e2099c48b026508be0048277078e355c053820300fa04cc1ea866a84070f5449b41db85d60ba44d241699212110c49b41598256126c35f867903f2080c2dc85d5045a08bc33b90290af6086c1648061062205640e140ab821613fa034c06903b60e4a020cb510196032408584ad0206094c14781690376065c2058b25008219ec055828a8267128c17c8132865b17441964233830e08da0edc1db04650a3e35e825305ce0764592849b030a060c14780ab02d206ec2ce83ae866f394c3c44205840a2d72194c32907250cb62a185fe865315d417340a785d60bb44dd4027804e029a18ec3d5091100461ea8010862b10f41f2430788a6141a172c6c509dd0086220802085c70024259405f80be37aa15ac1d306a90ac617b82f911ed0a3600488da84eb0b4413a80ab08ea1b3c2ce81130552184212fc3c704ee097c146407d87aa01f212fced900120f54475825f00f90a361e3800904ee0f5425088eb11b624dc17b82eb04fb122c0994215889e1b72109c215077e084a13bc3d50c7d09d605586d084e70ba43b5425f88e20f5446d425b8c661b3a123c2eb0f8905a60dd84fa808b05a4022804109f5086e01b86e2841b14dc3d241ff83a607fa101c4ab20c619e4101420b833a305a104c3350a8e19a4296410999ca02ec08442058c722fea0ffc18303fe0b9a0fbc18503ed080e11782b683ff096c0c2843683fb11cc6e241f98956418a0fbc67b056d07d62ab832c803327ac3958a4e8017006400587d70625036e17380db043610ca0f9cc4318e6) (ReplayFast.packedGroup 6 0x6430a82610012040c0f880270026157c2a4855508ba0cac357868704ae16dc0c98288802700e4130800903e2009c1db81750f8e003c0bd8019020612cc222849f09321ad4356845d0c822f7c11c82e10512048c03980f7002607ba013c0190072009c2af831c804f00643188261001200e408184b3088a07c403180270192032c10f81bb06ee0cfa013c6290206009c3598bd90d0e41642938ca90786328a013c7c70c5218c40f881030c2a1a6422e802b02fa009a015c29500de1b0c592833f04f24062013c45d072a1314743802b007e0dec013402b8a060d0c0ca81c500e2348414182e7044214b41b6802b0065018e00c86290c6209840048039020612cc22281f100c60324065812b03760d2c0de837705ce0a9c0ae822d045237a46368699015b0dd42964063803218a413080090206018c359868720b22ce2031c2610012006430a81530c5218c424c810308ba018c0e081c902fa0dec26a406384c20024081845d0876006430a81530c5218c40388d21054e083c03a837b03fa04c407b848b0966127c0cb40398032098400481f100c6074c05d8ce513921cc40788f7102ea02b401c818703720582031c1f109320984004810300321854124805d00c6038c35681ff03c208d2071c091204a0b8412b90590469018e130800900ba12cc00c80630d4604b202ec0c9019606ec02e406384c2002400c863102ca0644314824901c604c423f816100c6061c153827b0409058600d8160832309242598261001203dc09589d5032241e20ffc2e10f9640920f0c51903c2395c5ef85d90d5e0de4659416187a605820dcc5471cae147c11c4073826201cc23e836d07610646074844509161cbc0ff418d8192032c0078291058205920a5cd21054d009e0fe8130803309840048027031a08fc00c814b04c200240c680190812117c2278b071b12087c1108bd9077e32a20a5c2c7048904b62228c8a82230cb407f83df0be504062e8823281c7268c17081d9032206f2049c4b10f1e1f441ea821480c7018c5df89a31be641e2013c04704c200240c68027043e032c06480190812117c2278b0703e20cfa013c027008d00a60d28c190051009e0c680190812098400480271ab63d1411085d706d5009e0c680190812098400487c7029604043408026807f06cc0db8bec80672ddc5998b7916ce17b4019402b97a232340158c82804f06543e381f1072a102422f844f17b200fc6008231079a009c0918be7191604440db8b74804f2e8c0de802700ca2dd201fcb070f8e040424c8395007e048c04983a5063a138c6454093825a1b9c0718092807f2f640ca8129174603c46968cc916ea328c6458027037200fa0a5c24903a6117c2278b070296322a122c40908be0b3a039c17b010201ca0c6c01908120632118c40908be113c118415b9c0a056c11b42319802328c2088cac80db0b84129806c842b231472f88d2841f05f42a581c683af17fc300822d139203fa0aec0cb019207240ae81c6832f12c4800879282bb08a40aa833e82b708c46798cf10a460a520a9c3171d0d04965ec83bd19450066130800909660064081c10303e205d43e38312812312fc25d8686806700cc2b040118122008a004c00900220f54474410f8d7e3f040eb8152819f1114636409d8cda10a2004c00900220272055cbf718ca104463e40a78052392c0d2409d87aa23e202ec34b1ae9016e16e815a8093153c8134013850a1e3a004c0a700220124009805b0012356c7a28f1f0a42075c1b5405b802609142578d5b1e8a3c7c290857306d640a400c844f0932083c636401380b6004c055830b008d016e02d844f05c6122c250809c8027033c0098445093e016c1ea8921123e011c2478ce5096203a402e40cf802602ae222849f00b6122c04ec4b10f2232ec1ea892111b230ac48f401380b613bc171801304860a82024c0a70022012404cc3d507a62472035c8c707ce25da024cf8920d601ac02483d5120901ae0b386310a9a12f47c48ed9095e0b040728157013a0edc14381250382071422e8bbb0dce3fc436680991c6901267c4906b00923f3c23640499e8a3e2483581670c62153476c805b09de3fc4121850102ba012403586a1088a02ac2c3846c81571eec7ec406b8c6201ac5e640a78022029c17f848b0429029e1ea892280bb384412c405b819e02aa009cb5103f2139433c810b032e0aec5c54011802600441ea88e48023004c1ea805b0022017405583d311e1017602e804705d616bc46a405d91ee128c158827d11e5016e1ea8013002223cc47a82ed0942043a009c0a700ba004415a83d50026011c23888d705c6338c309805a856b0f5447f405d87aa029c00882b505b601741e9894e85b702ac02e88e108e2255a15ac5af008d0176245805c814f00441ea82b505b6002405384ee85b7002433084ef093e0bdc32d8954856b0ad418d82f7094209f215ac31b05ee14ac4aa405d89420172053c49f09160172009c22b120500461e982b505b60f54009895111fa23c435e8f89057a094c31780a700221adc46f857905d6091c39e8c548027011c8078f89056223d44808959002613bc222848b0db90c2e2d3908e85b70ad41ea830b12a20b6c47e430b85b2022447a89110616256476c8f4509de190407e83150f1e1e6c0edc74d0ec6076a185c01f05c611c447142db8c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x6ee0048a548373002451241af8012285a0d2c009142906760048a228337002441b41998012269a0cbc00913d1064e00488fa832300244f1418d801227c20c3c00913e505f600489f482f7002446e416f801226b20b2c0091385058e00489b682c300244d8415f801227020aec00912c9056e004895e82af00244ba41558012265a0a9c0091331053600488cc829700244be41478012252209bc009129504ce00489d2825b00244e74125801228ea088c009144d043e0048a4a8213002453141018012253207fc009138903e60048a3c81e7002451440f1801228e2072c009124d038e00489e681a700244e840cf801226d205cc5bb17d102ae00489f50f02298a04ece7b0fba1d8c7a9409980123fca04ac2a505320da41ae8c9a81270024511861f13c5024600485bb04b5023e5a680d51725023600489b1035e278a044c0090b99021e00488fb0f02252a042c00913e628444cb82e90405020e004808c8103034c59f405789363d6c76f8eeb012a015a039c00907e90096004802480af181c0894029888e412a009c00904ea26b2004c44f00121a741ea805680130024014801305a101b60bc855f038a406404181ad0b6a008a02bc029002623e2014c057005101ae0d6818519d6139c15c404d80f2050c5a140298e56026416c806c801300a40268a9900110136009802907a60f5447e402d9f12098c7a2865d00d500a6014822b005a013454c8ed91f123d142598641026601ca026c72b07aa08ac026407387aa022447a8911148a3bf40af404d87a62542016c02d1db200a2016c4b304560f540168920805308ac395802907aa2552014c04d00da355c014824d0a8a1d6c3a380d8809b0134259406d87aa2482035c4af021d019615f810b0139018e2bd811280c3058c2c682ac80bb0d047a240558cc61d42026c49f0a1e122c30f8e11132900ae249802a80970ba413540498b3e0f7a023c493041100fe00489c680730f84634403385de050c1354031861e408a016c505062900ae31187811af6101a013c4bb0091007e0a384fa803b088c0c184508027004c023401986a23282009c019002618541308009003a156c160823f003e00c408181f108ba009c04380cb020205ec0e0815700561ad2013c1f10582295c0e481c702fa05ec013802b8c52052a00fc2610012004c00e823f00320b0400f80810106009c314811080530f544884027876e132c007401f847e0b042ad83a314ae083c0e4817b00e205540ae87c70696003c31482a6803b098400480130172006454c801f057a0074014808b0312156408181f109662eec5ed8d2f010a009c019844508160004032802b194a0664624402b88f6156435386a106f618440fe85f10a5a03fa014c01d0032007c15e82610012004c05c8a99005200c408181f109661174019844516ea00ac652854d0a821a9419c818d024900ae0cd819d189230d41388d248053007400c801f057a098400480130172185454c8559020613bc019849903e2009c00a8223044a381410e87c70bee0e144e480ff075a061c12f40278c8e3b0c6e1401d8032007c15e82610012004c05c8027011606242ac81111aaa0cb4360862901f21b5c3878bbb03e200b4042840b00ca11ec30886a103e60074092402784c2002408184b3004e1174067402783e2098400481030032007c15e80130172185454c85591aaa0cb40eb8ec3004e00fa00fc2610012004c05c80191532007c08181f1096600ac02e87c70072022c6978559005218c40b2801b006500e61308009020600e422e82ce807309840048019002602e400f81f100ba1f1c01581031532156401486310c5204dc2fb803901fe0694572821d030e0cfa01cc261001200640098a99020600ac01984b280531ab4007809102ca409480a8257026e1894343401f84c2002400980b900320134045803904c2002400c80130172013422e81f100ba00ac30a84ef153200fc0148d0700960dbc00f404d822235543148257187d00fe277849f09160074258878f0fa2012c10a403984c2040c0044033893e122c00e8092805b07c405c818d0072167c2fd401f920e007c49740138032004c7a28261001235146ad8061154a18c476c84af005a0b040ab80e50d6a03cc078845d08164064132402d802609840048d5b0bae00646a28f890d7e18540f88039005a0924110804c805b00647a28261001235146ad8061154a190476c8f890d7e01b40198cd1005900e606480cb045a0cfa019cf451c6a3f6415781e2805b13bc24f848b003a01ac258878f0efe3d1c07e895b12de0b4c4b6401384c2002400c80130057094c2668b250355004e1ca801904c2002400982c103e200ac12481df03a602ec67280f1050237940ba867d15662a84590808f005a13a402a814c80570984004810309660064009844500561aa4636402b8032004c16082610012040c2598039088a00cc0f8802b17b6009c0f182290c8d00e60e981088057004c015826100121f1c08184b303e20064160844500720a4401980271bb201940b780aa8067127c2458033096100e600c801304c20024081802b03e20b041388beb02ca3b0c59284bf09760244355845d03fa04c40ad886f042100ce3cd8763059601aa015c2610012040c25980190d4e033a013cc7304162d52009c261001200e400981d3047602ec66f40138072) (ReplayFast.packedGroup 6 0xa0a030c245009e03e41748cb503d1010634480e50082038c16482c505d2013c07c808303d61c9c0de87590fa2042c2548e1f141a09942de80d30c8205e411f82d6809f010411580e305360492020c02501c9007e34887b703b61ef200ac6c50bca00c47ad86131dbe169411780a900820054080817b032605340ff82f905de063a00acedf0b4608bc2d2801f093601046488f5b0c4e184c13f81150b3a164409a8579009e022400a80610332058c077849102b6137c03c877d16ca2d6c4ca831f0d4e12cc08680ce808308bc76f85a5003e04542a080450b3a164409a8041057e01940c086b300e6071404d845c80c33b7c2d2822f0af2168c08a8f5b0c26013c04480450936164405486bd0796043c0cb82f9148a03bc059875b0eba0a3c04f87390e8e1c6c1258129017a425c17384b7119603cc03681dc809f06440b081af05de124405280610e763ac4027812d001a055a030c0ef0e921dec762899502ae01942594015802a0182059ca450bce1d6a030cedf0b4a08bc04485a31eb6184c2bc80a91c3e018200acedf0b4a08bc04485a3003e3d6c3098115008a126c2ce8591026a15e405480610db600540cc8163148a03bc248875b0eba1de438d8995212e12cc067845b021607ea00acf530eb61d1c00a809f014a04a40cb80e91d8a0a3c465824b030221e200acf530eb6150432985e7007e00340c28c91002a0572030c17d01fe043c05285e0808301042a0811480833b7c36285e5006217c42d285a3008208bc03080430936011400f811508021494291807319220e12030c6c50bca00c42ce8591026a117424d81150802149408582b680831b142f28031045e02a40598edf0b3a168c2d285910be20c9c02081350d561acc3138169057e05cc030808b02760eac0a540b382de02cc1c087111dbd05be291811480831b142f280310b220aac09a8040827704ec279828482d318b427e403585f200d209dc32f050a0d1c1a98c5c82070bb4179816081cf1b1401281ff043a0bb417a83010eb21d6c3e8877f197604ec0b481011cbe13bc413821501ce040c0bd878d03e105a676c84ef1e8a03f4252816882770094056c1ff043a0bd41f78146814306bc17481968027004c0f7405981f203c40d288a903c1012e0258cdb0a8900c60f48059014207fc7ad86130456087417a80ad0476418438e8193011203bc01840ad8456040425480fb1d32051c3ee90610ec602b207dc4531d7902b65228192814301640f4871d03d202848078098814307a405081e9045602b2060c3cb03e502b611a8a450eb6403c76f8f5b0af2184c056816f0bde078a056cf5b0c2608d432b40a1804a06640f7822b02fa0dfc3ac877f01420454807819700860f6c07d824509a212ca050c025032207bc0c687b102f9026e10d8d2f0159021604d82e6803f403c003801e80e706fc0e0821b0e0d01660f481c9037201cc0c3820b0376021406081b9026e01cc0c382e9021212a4102824d05ea02840b2805906fe05543ac823f0ab61f441e8812508b617fc2de86e50c8203bc13e86aa814304dc0dc823d03a602840aa8f4b041a16f409d84dc840b04240dc8309040908360dc8109095201cc1398186814302841e58202818304240dc8827041d02160dc813700e63b641628d5b1e8a2a642de85cb0c82083c83582a90182021405a848d02c9082e14e810904130b7c7a241e98106082a0cfc49902ef02640ff40198426006413c8b6882d70bc46b386cb0c3a12540f941518b7609ea08ccc6f0bd231c2051c0ef08822fba050c0a107ae0822050c5a700f200940c384ed19ca02ec24c820f01d207543ae871b023203dc7478e25000e134a02cc3cb040600940c3814303be01e40ca81e500b2083c12180c1167a159c5d9405987ae08240128187028601e417482cb0eb61d7c39c87130e6a067c0b5805901ae07a405f81cb02a208e202cc079004a061c0a183d704120b2c3af8735033e068c3ae871b0eb61d1c39c83d10142028c54c810900b2081405387b103910166285814305d208c434480ef04d2046405e824f00b208345c140a7837200940c382e90106029c11f815107a204942ae85fe814f020c01281b9015e05940c38155028601e416482cb0ebe1cd40d1819f0a5e05ac05341518b7a174c70f8108827705440bb813a850b319c1a48c6083af06440dc874303ad0a0e07181a501f213ac092428180123a7a13ec613051d00d61758035060909ee0048c5280db0afc036427984260d3c5b8421380320d941a68b6a80330da41b3801880b705b417d873f0e9a016c109427184e20d6c14f427599020e745cd427184e20d741a28b6a84e32d8c1a88c96821b19b42a983350d6637d41c382bf021a3242135c43f094e192c75e426585f20c0a131c0210321098630d84930f71029e0538bc10035097e1e588ca84b700940c885af03723394276825704b30084172425796a2002c36f41a189e213dc300400980120682122c009066505c600481708477002423040178012005a11ac009099d08ce0048f7c84630024450422580121fc210ec0091215085600488ee841f00244ed420b8012251a104c00914b508160048a5e8407002452441ff8012246a0f9c009148d07c6004893283df00244ef41e3801228120f0c00913fd075e00489fa8393002450841c78012284a0dec009145d)) (q (ReplayFast.packedGroup 6 0xdc019802900ce2d3412181df079604cc041818b0289019e00285671f8e0f2c0d481328067019c002402980c206bc0288037032e0b2c3ad87470bca00c401481630c4600ca014c061004a12b4002807900a20b0c0ef823d03a6020c5668b4d0052062406d40618796001201bc05b0009009600280510bca00c436282c30966009404c823300c21d643e8805b000a397c031820900f500962f28031000a021c01b823d0049021e54c85e500621b1411a80610eb21f4402d8e5f00f500960b0808d0049021607f8153028605f2041c45b009500e62fd803903d1020630e833680330e0c0fa801880ff0214243407b8796043a025c1af009607ca031c3cb032d0186522830105da061a01bc157000a01e45668b4d00c202bc0e9872305ce00dc5ed40618322055c0b08bc11595016e1e581e2808f028c38c8046807700ec02d806117a900ee5e9806317ad00de01b803b0dfd01de2e080048097058c03b807b03c6003c17a82ed0d721a240cb861d049a0c142d9804b0eb21d6c233846b02821d343a98cbb07fe072c0b5810f0af20014103808304823d1411e88cb0c820cec099407b80ee058c00282ed00f63664099407b815e020a03bc163000a020c38e8202800300040408bb480e7083c506810880e30d0c29a406d868614e2034c343064101061ed804080cf0f44020406588920102031c34f008101861a6804080b70d94020405985d60942029c29b02b901460418004809f0ca4243404380f6010201cc1190bd617b463a402d812a0e2c02040298256275200cc38900320102012c589035d008e0cb810f08961874284400395321b142f28031002a003c35e849b201e008400186cf0052019c11f82c900462d4408580cb0192088c64882b7003e378c1c9842a804700142598017004a029413a839b1731000e0078021201e2a6400a802d002e000c11f82c90235000e2ce86c50bca00c435e80050046000c20782e703b2170410d81ac80471b142f280310256008c114818500c500b62ce859109361b142f28031002a1af45a884ad01920e4c24383eb0c763d6a014c4fb001e011436285e500621af4002802916a2042c01182a302f2313c0da87d902b500a6007804515320054259845f004a095401c40258332057c07f81eb02c1008e00180c90196005400786bd0936403c02284fb00d204bc24380df0046086c7ad86071dd618ec08983110756070c0ad82c9189d000e36285e500620054007813108e600941468003046d0096002818302f2324416480768043403c021401f870a09c4020400f804a0016007814703fe007c08082f9000a0fbc09b4005801e051c002802108a607fc00f810105f212a412986bd1b123d6c309826b1d7a12cc3208b510216025c61082b9054614f200fc00f028e114c115800f028e07fc09b8bf304c1003e0028f8903fe0404010800f0c2618bc09b84930b05003e0ff8101001e08540108005020a11c40bd400f8042001415e8253164a06ac0e88021000a0af4129828700e20564007810707ed00160ff8029082a013c3c18763000a007c09b4029805a3b64014404f80522fcc10e80fd094a335a016c005015a04da014c101005207a4002813701ce0082014c1ff0526001409b81ff003f162c10e4005843a1b1401880050202007c0a3802d005205ea016c1ff05fa0272014c0210c5e338c016401f820212a417e864d1eb6184c07d40058d8a00c410e8005003e0084830814703fe00a420a87d30e361d7465840298052008200fc0050d8a00c4010801f096600a6029802c803f00848308147043a07fc24d800501d2114c094809f05ea1af420480fd0c9e117c00f861307fa1b542bc86170052327463f8bfd1cba000c163812b0e9e34543ae8f5302f500a6010824b059a3344145902302f605043ad873903d9001610e86c500620084830814703fe0854835802901d2114c07680eb05961d7438d87590e7e08941e7804f017e03140618e35000a03dc381811f00b601fa027c2f50b8a05ec672802d879207c2014c49b004241840a381ff05961d7437e871b0eb21cfc17a86bd0b86114c08e812101ee01d471a80bf0b8a085c10c817b052e05b40e586930d2205c4173852f0c26053c6a386d5038a08047e8402183fe064c027802103d20a6c38e8136804307fc0c982e90042040417c83050042040414981fe8043064c0ff80ef009e077c1748021096600a43ad875d0e8e1de438d86fd1db2051c30f8453060e09dc09f812104de047429880510e4100a616581fe804317940c981ff01de013c0ef82e90042110409b802d028e187c09f814d0052408c0ea821d01c20852014c61f07d21d6c3ae87470ef21bf41378405080600a42488cfe809f07fc0c982e900b21054027810105f2094418281470eb21d6c3e88cbb010e005406381e880b3064c0ff80ef05d2013c08082f900b20184182875b0e8e1b140bd84a90ed609942df864103d200c400a810b028e187c06c8ec5049616ac0a64061809e04040ff819309d604da027c04f00c207a40bd81930c4616040ff8f751ae5018654c805982f608540ff82470eb21f44506810103fe091c3ad8cbb0456021a027c22b026d01060d2804f01f20be412282e9148a1d643e8806101e207ac02081bd00b22834254810b16a2034c37081f7067a190477b4061809e03940128061002a) (ReplayFast.packedGroup 5 0x402f82270446032c00f8d110a4e01ac16180310c12014a000c0130006001400d80170492403c24c8033000e048c05b80b10486008c2ac8025096600a454c81e5000206b4098847b03fa14fc09e85f1003a33aa009c01b0006001400b8249201e12640198007024602dc05882430046156401284b30052022454c81e506460eb41d28039000217dc110807c800302241618001010a0344009403986462a642ac812f043e089c1118175111209742bb806f05961d6c65d80ab09520994320852d00d60db416186b0804b12b422d8313022e102c02f82b3074a00b2011c0030036005c124900f0049005e001803300a2403c00b8023006b01240b340238592054200bc00300a2403c00d81e5000a305c0468089000e027c04282f9002e0c0403c875f0e26035c042808d01120efc70f4007800612640948051000600cc01a8007096e06d41928d9b01ea006c0028499201e00f474783b5090a01042e080cd0e5208b401c8559004501061218729043e04c201ec32501ea037c06e81b51b360c8c0028593004a00f423f812f0c4201dc69280410586049a020c135057100f600282d515160354550403581d2001400183b300a2167c0da803502ce3fc401140358006403c00d81e50066009401a855906c6116c60b801f1c0a023404283ab002d00d6001900f004a006c0f28033000a17d4016843b08b612cc014803501fe05f40268152806b022417c83010eba1c6c5f780168053055c0338190804b0b2404840238592023a00dc0030176006c1d985a700a1006e001803319ca0c946cd8d3300a213b428687d70261005e0ae84eb02a9000e0078025002e2d4408580610006043c76c81f90cf20b2474a4003800a01844658079002e02840d78197004a2d4405f82f9196a0c040f487590ebe1f4438980d7013e000c5068132800706bc057800309d6080a00bc005096600a403c80350592005c00d808b00ca118c5ab4017806a0b24002802900f212cc0128197035e012c0f9805903be050c00b8b4d167e090c0228022802f00a40cb80350096050c0ef81f3096600140d78059002e009442c8da71782305c6f9824309f6008e01180a6803700a401a82c9000a01e40e78b5d00820df401e81a708de006a020cc8302360e6c6d38201191d00d6002802900f212cc01280470322065c020805103361a242f280151f12061c0be849505da0be456d87d5006a194432a83710b060e7c3af85690b0a1cd425c85630df21e9422080710d0a099c0d14041832e0104002404780a20184002802909660054023820280cf011c0dc403785d20bc40dc4025804a00a612f8004804b0b0c0028079004a))) (q (q (ReplayFast.packedGroup 4 0x364229827704960484297800300ea007c20c802c802f0004007800504aa117c090828100ea010c0108d008027001c2f280310026005c2f287430061005e27581c68013423401f4007800e355c25780071d6e003c11585bb0012000422f82551912005c0c380ef17ca048c6358ba104823fc40d88165194e079c6194017896612bc0038eb7001e005c12c818d07de16c417b8641093a00fa00bc00f04c612ca003c00f0bca00c43628007002e00047a28167154a12f425f8a9920d6017402a84b3000a006c3098019016a1ad421d845d003a01d401180350b3e06cc36640238206026411983010eba1c6c7b5805a803b007c0e282111c1500660008f4502ce2a9402e8055153214ec00c804300ca00745ba401b801e179401886c5000e005c0008f4502ce2a9402e8055153212cc002801b0f5a14ec01180198f820e040138019036e0682011c04300ca2dcc00ec149168a1a3471a401b801e179401886c5000e005c7a28167154a12f454c805d00aa12cc64981390d3200b427a814900ca00ec1de8c84802f0b1422f825500123a32003c00f1db2001c009c00f0bca00c436281d6800f1794018829b031a0e5c0f7400380fe013a000c00f0006006c00b82490486403c2f28007016202dc09181e50066001424c80230ab2009425980290026) (ReplayFast.packedGroup 3 0x95c136817f002204a200ac0030026005c00a81b9000e188c24980ef0222001477087770e7e0264000800d025a001412d8161039a2e1200bc003001e024c07780190172403c27d81af0922005c2568056803300040ca8003033a114c007809301de001c08885e5024600641ca900f006e06e42dd8281092600ac3a08081174a1194270802f00d2192465b806c8033000c0bb40178006003c04980ef096621cc00b400380020a6c009800705961d643e88003002a0034039400385961d7438d87590fa203bc14d8013000a001c00b8003014e01ca001c4ad05961d7437e871b0eb61d1c07780050d7a403c010849b0182)) (q (ReplayFast.packedGroup 2 0x5f40c882f90002001401882ed0926002c182855b0eb632ec198908d1c3e15e401f85bd08190016002800f000600240c3900f00c5002600780030322001c0be82f90012002e0c883ef0319002600780030322001c0be8001001a0022001c00f0026000c00b819f00020afc00680150966042c5a88df70016) (ReplayFast.packedGroup 0 0xa2001c2f2800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26785 : (runProg 6 (evenMask 217) (s26785,get4 s26785 0) p26785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h40 h42 h64 h72 h76 h78 h79 h80 h94 h95 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26785 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4044 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,Z5670,Z1137,Z1137⟩,⟨(R u42 Z2158 42),(R (R Z7382 u64 64) u128 128),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨Z177,Z4616,Z177,Z177⟩,⟨Z1349,Z6012,Z1349,Z1349⟩,⟨(R u109 Z2322 109),(R Z7692 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3048⟩,⟨⟨(R u79 Z550 79),(R Z4836 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z6636,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,Z2574,Z3339⟩,⟨⟨Z971,Z5380,Z971,Z971⟩,⟨(R Z1865 u104 104),(R (R Z6883 u64 64) u128 128),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2749,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4378 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,(R (R Z5743 u96 96) u112 112),Z1178,Z1178⟩,⟨Z2224,Z7527,Z2224,Z2224⟩,Z2964⟩,⟨⟨Z250,(R Z4701 u112 112),Z250,Z250⟩,⟨(R Z1385 u28 28),(R (R Z6100 u64 64) u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7776,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3088⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4857 u72 72) u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1735,(R (R Z6708 u64 64) u128 128),Z1735,Z1735⟩,(R u113 Z2612 113),Z3489⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5417,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1943,Z7019,Z1943,Z1943⟩,Z2773,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1240,(R Z5802 u112 112),Z1240,Z1240⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z7572 u24 24),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z2999⟩,⟨⟨(R u39 Z310 39),Z4731,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1454,(R Z6404 u24 24),Z1454,Z1454⟩,(R u113 Z2509 113),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z883,(R Z4891 u72 72),Z883,Z883⟩,⟨(R Z1817 u103 103),Z6799,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2659,Z3538⟩,⟨⟨Z1037,(R Z5500 u112 112),Z1037,Z1037⟩,⟨(R u39 Z1989 39),(R (R Z7094 u64 64) u128 128),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2796,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4538 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R Z5867 u112 112),Z1307,Z1307⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7653 u24 24),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3029⟩,⟨⟨(R u65 Z446 65),(R Z4810 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z6516 u28 28),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),(R Z3234 u64 64)⟩,⟨⟨Z930,(R Z5335 u112 112),Z930,Z930⟩,⟨Z1833,Z6841,Z1833,Z1833⟩,Z2676,Z3618⟩,⟨⟨Z1101,(R Z5599 u96 96),Z1101,Z1101⟩,⟨(R u40 Z2046 40),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z2838 u103 103),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4274,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1145 u94 94),(R Z5693 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2189,(R Z7490 u28 28),Z2189,Z2189⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z191 u76 76),(R Z4674 u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1356 u94 94),(R (R Z6025 u64 64) u128 128),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2329,(R Z7715 u28 28),Z2329,Z2329⟩,Z3052⟩,⟨⟨(R u79 Z556 79),(R Z4840 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z6656,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u49 Z2578 49),Z3357⟩,⟨⟨Z982,Z5386,Z982,Z982⟩,⟨(R Z1869 u104 104),Z6950,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2754,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4402 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1186,(R Z5756 u112 112),Z1186,Z1186⟩,⟨Z2231,Z7535,Z2231,Z2231⟩,Z2976⟩,⟨⟨Z270,(R Z4705 u112 112),Z270,Z270⟩,⟨Z1395,Z6148,Z1395,Z1395⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7829 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3098⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4864 u72 72),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R Z1760 u106 106),Z6732,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2616 113),Z3496⟩,⟨⟨Z1022,Z5441,Z1022,Z1022⟩,⟨Z1967,Z7054,Z1967,Z1967⟩,Z2777,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4496 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5809 u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u12 Z2251 12),(R (R Z7617 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3004⟩,⟨⟨(R u79 Z340 79),(R Z4789 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z6448 u64 64) u128 128),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,(R u113 Z2513 113),(R Z3181 u64 64)⟩,⟨⟨Z906,(R (R Z4895 u72 72) u112 112),Z906,Z906⟩,⟨Z1821,Z6811,Z1821,Z1821⟩,Z2663,Z3566⟩,⟨⟨Z1041,(R Z5527 u112 112),Z1041,Z1041⟩,⟨(R u40 (R u39 Z2033 39) 40),(R (R Z7107 u24 24) u28 28),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,(R u39 Z2807 39),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4547 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1328 u28 28),Z5960,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2298 45),(R Z7668 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3033⟩,⟨⟨Z459,(R (R Z4815 u72 72) u96 96),Z459,Z459⟩,⟨(R u29 Z1501 29),Z6541,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2531 49),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z934,Z5357,Z934,Z934⟩,⟨(R u40 Z1837 40),Z6849,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u49 Z2682 49),Z3635⟩,⟨⟨(R Z1116 u24 24),(R Z5620 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7291 u64 64) u128 128),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R u40 Z2843 40),(R (R Z4007 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4294 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z5700 u112 112),Z1167,Z1167⟩,⟨Z2209,(R (R Z7501 u24 24) u28 28),Z2209,Z2209⟩,Z2942⟩,⟨⟨(R u65 Z221 65),Z4687,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,Z6052,Z1374,Z1374⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u12 Z567 12),(R Z4847 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6672 u64 64) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2588 49),Z3382⟩,⟨⟨Z986,(R Z5403 u112 112),Z986,Z986⟩,⟨(R u109 Z1917 109),(R (R Z6970 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2762,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4414,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1195 u95 95),Z5776,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2237,Z7548,Z2237,Z2237⟩,Z2987⟩,⟨⟨(R u78 Z282 78),Z4710,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1407 u95 95),Z6164,(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R (R Z2458 u16 16) u64 64),Z3102⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R Z4870 u72 72),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R u39 Z1770 39),(R (R Z6747 u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2645,Z3505⟩,⟨⟨Z1026,(R (R Z5459 u96 96) u112 112),Z1026,Z1026⟩,⟨(R Z1972 u104 104),Z7082,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2781,Z3847⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4511,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1261 29),(R Z5853 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z7639 u24 24) u28 28),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,Z3011⟩,⟨⟨(R u40 Z357 40),(R Z4797 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1471 29),(R Z6472 u24 24),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2517 113),(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z921,(R Z4899 u72 72),Z921,Z921⟩,⟨(R u40 Z1825 40),(R Z6822 u24 24),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2667,Z3578⟩,⟨⟨(R u29 Z1056 29),(R Z5546 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 (R u39 Z2037 39) 40),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,Z2820,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4571 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,(R Z5984 u24 24),Z1335,Z1335⟩,⟨(R u45 Z2312 45),(R Z7674 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3038⟩,⟨⟨(R u78 Z491 78),(R Z4822 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1507 29),Z6560,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2551 113),Z3317⟩,⟨⟨Z958,Z5362,Z958,Z958⟩,⟨Z1848,Z6863,Z1848,Z1848⟩,(R u113 Z2719 113),Z3649⟩,⟨⟨(R Z1121 u24 24),(R Z5644 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u42 Z2144 42),(R (R Z7331 u64 64) u128 128),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z2870,(R (R Z4029 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4350 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),(R Z5722 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2217,(R Z7513 u28 28),Z2217,Z2217⟩,Z2953⟩,⟨⟨(R u65 Z233 65),(R Z4696 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1381 u28 28),Z6076,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7740 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3081⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4853 u72 72) u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6692,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113),Z3433⟩,⟨⟨Z993,(R Z5411 u112 112),Z993,Z993⟩,⟨(R u40 Z1935 40),(R Z6982 u28 28),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z2769,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4450 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1200 u95 95),(R Z5780 u112 112),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2241,(R (R Z7556 u64 64) u128 128),Z2241,Z2241⟩,(R Z2995 u106 106)⟩,⟨⟨Z292,Z4720,Z292,Z292⟩,⟨(R Z1412 u95 95),(R (R Z6232 u64 64) u128 128),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u49 Z2505 49),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4874 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),Z6777,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2651,Z3528⟩,⟨⟨Z1033,Z5477,Z1033,Z1033⟩,⟨(R Z1976 u104 104),Z7088,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2785,Z3860⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4533 u96 96) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z5863 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2262 12),(R Z7643 u24 24),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3018⟩,⟨⟨(R u1 Z408 1),(R (R Z4802 u72 72) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R Z6488 u24 24),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2521 113),Z3228⟩,⟨⟨Z925,(R Z4903 u72 72),Z925,Z925⟩,⟨(R u40 Z1829 40),(R Z6835 u28 28),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2671,Z3614⟩,⟨⟨(R u93 Z1082 93),(R Z5578 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2041 40),(R (R Z7157 u64 64) u128 128),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R Z2834 u103 103),Z3884⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4604 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1342,Z5993,Z1342,Z1342⟩,⟨(R u109 Z2316 109),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3044⟩,⟨⟨(R u12 Z520 12),(R (R Z4827 u72 72) u96 96),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1557 29),(R (R Z6568 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2555 113),Z3328⟩,⟨⟨Z967,Z5373,Z967,Z967⟩,⟨Z1858,(R (R Z6877 u64 64) u128 128),Z1858,Z1858⟩,Z2734,Z3708⟩,⟨⟨Z1128,(R Z5654 u96 96),Z1128,Z1128⟩,⟨(R u42 Z2151 42),(R Z7344 u28 28),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R Z2888 u128 128),(R Z4034 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1140,Z5671,Z1140,Z1140⟩,⟨(R u42 Z2159 42),(R (R Z7387 u64 64) u128 128),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u49 Z2895 49)⟩,⟨⟨Z183,Z4618,Z183,Z183⟩,⟨Z1353,Z6016,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3049⟩,⟨⟨(R u79 Z551 79),(R Z4837 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z6644,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,Z2575,Z3351⟩,⟨⟨Z979,Z5381,Z979,Z979⟩,⟨(R Z1866 u104 104),Z6887,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2750,Z3724⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4386,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1180,(R (R Z5744 u96 96) u112 112),Z1180,Z1180⟩,⟨Z2225,Z7532,Z2225,Z2225⟩,(R u42 Z2965 42)⟩,⟨⟨Z259,(R Z4702 u112 112),Z259,Z259⟩,⟨Z1388,Z6120,Z1388,Z1388⟩,⟨(R u45 Z2385 45),(R (R Z7781 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3092⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4858 u72 72) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1750,(R (R Z6712 u64 64) u128 128),Z1750,Z1750⟩,(R u113 Z2613 113),Z3491⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5426 u112 112),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1956,(R (R Z7021 u64 64) u128 128),Z1956,Z1956⟩,Z2774,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4470 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5806,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2248,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2248,Z2248⟩,Z3000⟩,⟨⟨(R u39 Z316 39),Z4732,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R (R Z1460 u76 76) u96 96),Z6412,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,(R u113 Z2510 113),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z894,(R Z4892 u72 72),Z894,Z894⟩,⟨Z1818,(R (R Z6805 u64 64) u128 128),Z1818,Z1818⟩,Z2660,Z3540⟩,⟨⟨Z1038,(R Z5501 u112 112),Z1038,Z1038⟩,⟨(R u39 Z1996 39),(R Z7095 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u39 Z2797 39),Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4539 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,(R Z5868 u112 112),Z1316,Z1316⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7654 u24 24),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3030⟩,⟨⟨(R u65 Z447 65),(R Z4811 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),(R (R (R Z6529 u28 28) u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2526 49),(R Z3235 u64 64)⟩,⟨⟨Z931,Z5342,Z931,Z931⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,Z2677,Z3619⟩,⟨⟨Z1102,(R (R Z5603 u96 96) u112 112),Z1102,Z1102⟩,⟨(R u40 Z2048 40),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R Z2839 u103 103),(R Z3994 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4276,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1146 u94 94),Z5695,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2197,Z7492,Z2197,Z2197⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4675 u112 112),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1358 u94 94),(R (R Z6028 u64 64) u128 128),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3054⟩,⟨⟨(R u79 Z557 79),(R (R Z4844 u72 72) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6660,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u49 Z2579 49),Z3372⟩,⟨⟨Z983,Z5387,Z983,Z983⟩,⟨(R Z1870 u104 104),Z6952,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2755,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4403 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1187,Z5757,Z1187,Z1187⟩,⟨Z2232,Z7537,Z2232,Z2232⟩,Z2979⟩,⟨⟨(R Z272 u14 14),(R Z4706 u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1396,Z6152,Z1396,Z1396⟩,⟨(R u109 Z2420 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4865 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1762 u106 106),(R Z6736 u24 24),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2617 113),Z3498⟩,⟨⟨Z1023,Z5445,Z1023,Z1023⟩,⟨Z1968,(R Z7057 u28 28),Z1968,Z1968⟩,Z2778,Z3813⟩⟩,⟨⟨⟨Z87,Z4498,Z87,Z87⟩,⟨Z1254,(R Z5810 u112 112),Z1254,Z1254⟩,⟨(R u12 Z2252 12),(R (R Z7622 u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3005⟩,⟨⟨(R u79 Z343 79),(R Z4790 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1468 29),(R (R Z6449 u24 24) u28 28),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2514 113),(R Z3182 u64 64)⟩,⟨⟨Z907,(R (R Z4896 u72 72) u112 112),Z907,Z907⟩,⟨Z1822,(R (R Z6817 u64 64) u128 128),Z1822,Z1822⟩,Z2664,Z3570⟩,⟨⟨Z1042,Z5531,Z1042,Z1042⟩,⟨(R u40 (R u39 Z2034 39) 40),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,Z2815,Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4550 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1329 u28 28),Z5964,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2301 45),(R Z7670 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3034⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z4817 u72 72),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u29 Z1502 29),Z6544,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2532 49),(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z936,(R Z5358 u112 112),Z936,Z936⟩,⟨Z1838,Z6850,Z1838,Z1838⟩,(R u113 Z2708 113),Z3639⟩,⟨⟨(R Z1117 u24 24),Z5624,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2121 109),Z7311,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u40 Z2846 40),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4296 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u24 24),(R Z5701 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2210,(R Z7505 u24 24),Z2210,Z2210⟩,Z2946⟩,⟨⟨(R u65 Z226 65),(R Z4693 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,(R Z6056 u24 24),Z1375,Z1375⟩,⟨(R u45 (R u42 Z2335 42) 45),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u12 Z569 12),(R Z4848 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6676,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2589 49),Z3395⟩,⟨⟨Z988,(R Z5408 u112 112),Z988,Z988⟩,⟨(R Z1920 u103 103),(R (R Z6971 u24 24) u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2763,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4418,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u95 95),Z5777,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2238,Z7549,Z2238,Z2238⟩,Z2990⟩,⟨⟨Z283,Z4714,Z283,Z283⟩,⟨(R Z1408 u95 95),(R (R Z6168 u64 64) u128 128),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u49 Z2490 49),(R Z3103 u128 128)⟩,⟨⟨Z830,(R (R Z4871 u72 72) u112 112),Z830,Z830⟩,⟨Z1789,(R (R Z6763 u64 64) u128 128),Z1789,Z1789⟩,Z2646,Z3506⟩,⟨⟨Z1027,Z5464,Z1027,Z1027⟩,⟨(R Z1973 u104 104),(R Z7083 u24 24),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2782,Z3850⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4517 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R Z5854 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),(R (R Z7640 u24 24) u28 28),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3012⟩,⟨⟨(R u40 Z360 40),(R Z4798 u72 72),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1472 29),(R Z6476 u24 24),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2518 113),(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z922,(R Z4900 u72 72),Z922,Z922⟩,⟨Z1826,(R Z6823 u24 24),Z1826,Z1826⟩,Z2668,Z3589⟩,⟨⟨(R u93 Z1070 93),(R Z5554 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z7138,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2822,Z3881⟩⟩,⟨⟨⟨Z139,(R Z4572 u112 112),Z139,Z139⟩,⟨Z1336,(R Z5988 u28 28),Z1336,Z1336⟩,⟨(R u109 Z2313 109),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3041⟩,⟨⟨(R u78 Z502 78),(R Z4823 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1509 29),Z6564,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2552 113),Z3318⟩,⟨⟨Z959,(R Z5364 u96 96),Z959,Z959⟩,⟨Z1852,Z6866,Z1852,Z1852⟩,(R u113 Z2720 113),Z3651⟩,⟨⟨Z1122,(R Z5645 u112 112),Z1122,Z1122⟩,⟨(R u42 Z2147 42),(R (R Z7332 u24 24) u28 28),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z2873,(R (R Z4030 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4352 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1173 u24 24),(R Z5723 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2218,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2218,Z2218⟩,(R u42 Z2958 42)⟩,⟨⟨(R u65 Z239 65),(R Z4698 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1382 u28 28),Z6080,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7748,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3082⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R Z4854 u72 72) u96 96) u112 112),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6696,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z3434⟩,⟨⟨Z999,Z5413,Z999,Z999⟩,⟨(R u40 Z1936 40),(R Z6987 u28 28),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2770,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4451 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1228,(R Z5781 u112 112),Z1228,Z1228⟩,⟨Z2242,Z7562,Z2242,Z2242⟩,(R Z2996 u106 106)⟩,⟨⟨(R u78 Z293 78),Z4727,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1441,Z6272,Z1441,Z1441⟩,(R u113 Z2506 113),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z6778 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2652,Z3530⟩,⟨⟨Z1034,Z5479,Z1034,Z1034⟩,⟨(R u40 (R u39 Z1983 39) 40),Z7089,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2786,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4534 u96 96) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R Z5864 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2276,(R Z7645 u24 24),Z2276,Z2276⟩,Z3023⟩,⟨⟨(R u65 Z434 65),(R Z4804 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1476 29),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2522,Z3229⟩,⟨⟨Z926,Z5315,Z926,Z926⟩,⟨(R u40 Z1830 40),(R Z6837 u28 28),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2672,Z3615⟩,⟨⟨(R u93 Z1083 93),(R Z5579 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2043 40),(R (R Z7172 u64 64) u128 128),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2835,Z3885⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4607,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1343,Z6001,Z1343,Z1343⟩,⟨(R u109 Z2318 109),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3045⟩,⟨⟨(R u12 Z521 12),(R (R Z4833 u72 72) u112 112),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1564 29),Z6573,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2556 113),Z3331⟩,⟨⟨Z968,Z5376,Z968,Z968⟩,⟨Z1859,Z6879,Z1859,Z1859⟩,Z2736,Z3710⟩,⟨⟨Z1131,(R (R Z5658 u96 96) u112 112),Z1131,Z1131⟩,⟨(R u42 Z2152 42),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R Z2889 u104 104),(R Z4036 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4047 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u94 94),(R Z5675 u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u42 Z2160 42),(R (R Z7397 u64 64) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4619,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1354 u94 94),Z6020,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2325 109),(R Z7698 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3050⟩,⟨⟨Z554,(R (R Z4838 u72 72) u96 96),Z554,Z554⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6648,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2576 49),Z3352⟩,⟨⟨Z980,Z5384,Z980,Z980⟩,⟨(R Z1867 u104 104),(R Z6889 u24 24),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2751,Z3733⟩⟩,⟨⟨⟨Z35,Z4398,Z35,Z35⟩,⟨Z1181,(R (R Z5745 u96 96) u112 112),Z1181,Z1181⟩,⟨Z2229,Z7533,Z2229,Z2229⟩,Z2968⟩,⟨⟨Z263,(R Z4703 u112 112),Z263,Z263⟩,⟨Z1390,(R Z6125 u28 28),Z1390,Z1390⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7822 u64 64) u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3093⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4859 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1751,(R Z6719 u24 24),Z1751,Z1751⟩,(R u113 Z2614 113),Z3493⟩,⟨⟨Z1020,Z5434,Z1020,Z1020⟩,⟨Z1957,(R (R Z7035 u64 64) u128 128),Z1957,Z1957⟩,Z2775,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4471 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5807 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u12 Z2249 12),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3002⟩,⟨⟨(R u39 Z319 39),(R Z4787 u72 72),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R (R Z1462 u76 76) u96 96),Z6428,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,(R u113 Z2511 113),Z3158⟩,⟨⟨Z904,(R Z4893 u72 72),Z904,Z904⟩,⟨(R u40 Z1819 40),(R Z6806 u24 24),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2661,Z3542⟩,⟨⟨Z1039,(R Z5502 u112 112),Z1039,Z1039⟩,⟨(R u39 Z2003 39),(R Z7096 u28 28),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u39 Z2801 39),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4543 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R (R Z5950 u64 64) u128 128),Z1317,Z1317⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z7659 u24 24) u64 64) u128 128),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3031⟩,⟨⟨(R u65 Z452 65),(R Z4813 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1497 93),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2527 49),Z3237⟩,⟨⟨Z932,(R Z5347 u112 112),Z932,Z932⟩,⟨(R u40 Z1835 40),Z6846,(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2678,Z3632⟩,⟨⟨Z1105,Z5611,Z1105,Z1105⟩,⟨(R u40 Z2049 40),Z7275,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2840,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4277,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1147 u94 94),(R Z5698 u112 112),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2198,Z7494,Z2198,Z2198⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4676 u112 112),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1359 u94 94),Z6032,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2331 45),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3060⟩,⟨⟨Z558,(R Z4845 u72 72),Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6664,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2586 49),Z3373⟩,⟨⟨Z984,Z5388,Z984,Z984⟩,⟨(R u109 Z1905 109),(R (R Z6958 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2756,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4404 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,Z5759,Z1190,Z1190⟩,⟨Z2235,(R (R Z7538 u64 64) u128 128),Z2235,Z2235⟩,Z2983⟩,⟨⟨(R Z273 u14 14),(R Z4707 u112 112),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1402,Z6156,Z1402,Z1402⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7832 u64 64) u128 128),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4866 u72 72),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R Z1763 u106 106),Z6744,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2626,Z3500⟩,⟨⟨Z1024,(R Z5449 u112 112),Z1024,Z1024⟩,⟨Z1969,Z7059,Z1969,Z1969⟩,Z2779,Z3823⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨(R u29 Z1255 29),Z5813,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2254 42),(R (R Z7637 u24 24) u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3006⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4794 u72 72) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1469 29),(R (R Z6452 u24 24) u28 28),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2515 113),Z3183⟩,⟨⟨Z908,(R (R Z4897 u72 72) u112 112),Z908,Z908⟩,⟨(R u40 Z1823 40),(R (R Z6818 u24 24) u28 28),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2665,Z3572⟩,⟨⟨(R u29 Z1044 29),(R Z5533 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z7121 u28 28),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,Z2817,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4551 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1330 u28 28),Z5968,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2302 45),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3035⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4820 u72 72),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u29 Z1504 29),Z6552,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2549 113),(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z941,Z5359,Z941,Z941⟩,⟨Z1846,Z6854,Z1846,Z1846⟩,(R u113 Z2713 113),Z3642⟩,⟨⟨(R Z1118 u24 24),(R Z5638 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z7319 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u40 Z2852 40),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4297,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1170 u24 24),(R (R Z5712 u96 96) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2211,(R Z7506 u24 24),Z2211,Z2211⟩,Z2947⟩,⟨⟨(R u65 Z227 65),(R Z4694 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R Z6060 u28 28),Z1376,Z1376⟩,⟨(R u45 Z2337 45),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u12 Z574 12),(R (R Z4849 u72 72) u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6680,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2590 49),Z3397⟩,⟨⟨Z989,(R Z5409 u112 112),Z989,Z989⟩,⟨Z1924,(R Z6975 u24 24),Z1924,Z1924⟩,Z2764,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4427 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u95 95),Z5778,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2239,(R (R Z7551 u64 64) u128 128),Z2239,Z2239⟩,(R Z2993 u106 106)⟩,⟨⟨(R u78 Z290 78),Z4718,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1409 u95 95),Z6212,(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u49 Z2495 49),(R Z3104 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4872 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R Z6768 u28 28),Z1799,Z1799⟩,Z2649,Z3512⟩,⟨⟨Z1029,(R Z5468 u112 112),Z1029,Z1029⟩,⟨(R Z1974 u104 104),(R Z7084 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2783,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4518 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R Z5855 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2260 12),(R (R Z7641 u24 24) u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3016⟩,⟨⟨(R u40 Z366 40),(R Z4799 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1473 29),(R Z6480 u24 24),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2519 113),(R Z3209 u94 94)⟩,⟨⟨Z923,(R Z4901 u72 72),Z923,Z923⟩,⟨Z1827,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1827,Z1827⟩,Z2669,Z3591⟩,⟨⟨(R u93 Z1076 93),(R Z5572 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z7139,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2828,Z3882⟩⟩,⟨⟨⟨Z141,Z4599,Z141,Z141⟩,⟨Z1337,Z5989,Z1337,Z1337⟩,⟨(R u109 Z2314 109),(R Z7678 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3042⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4824 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1554 29),(R (R Z6565 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2553 113),Z3319⟩,⟨⟨Z960,(R (R Z5368 u96 96) u112 112),Z960,Z960⟩,⟨Z1853,(R (R Z6868 u64 64) u128 128),Z1853,Z1853⟩,(R u113 Z2726 113),Z3680⟩,⟨⟨Z1125,(R Z5646 u112 112),Z1125,Z1125⟩,⟨(R u42 Z2148 42),(R Z7341 u24 24),(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z2879,(R (R Z4031 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1175,(R Z5724 u96 96),Z1175,Z1175⟩,⟨Z2220,Z7522,Z2220,Z2220⟩,Z2959⟩,⟨⟨(R Z244 u77 77),(R Z4699 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1383 u28 28),Z6084,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2382,Z7752,Z2382,Z2382⟩,Z3086⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4855 u72 72) u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1712,(R (R Z6700 u64 64) u128 128),Z1712,Z1712⟩,(R u113 Z2604 113),Z3437⟩,⟨⟨Z1005,Z5414,Z1005,Z1005⟩,⟨(R u40 Z1937 40),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2771,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4452 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1231,(R Z5782 u112 112),Z1231,Z1231⟩,⟨(R u42 Z2243 42),(R (R Z7567 u24 24) u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z296 u72 72),Z4728,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1443,(R (R Z6292 u64 64) u128 128),Z1443,Z1443⟩,(R u113 Z2507 113),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4889 u72 72) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R Z6794 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2653,Z3531⟩,⟨⟨Z1035,(R Z5494 u112 112),Z1035,Z1035⟩,⟨(R u40 (R u39 Z1984 39) 40),Z7091,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2787,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4535 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R Z5865 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7646 u24 24),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3026⟩,⟨⟨(R u65 Z440 65),(R (R Z4808 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2523 49),(R Z3232 u64 64)⟩,⟨⟨Z927,Z5317,Z927,Z927⟩,⟨(R u40 Z1831 40),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2673,Z3616⟩,⟨⟨Z1091,(R Z5580 u112 112),Z1091,Z1091⟩,⟨(R u40 Z2044 40),Z7206,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2836 u103 103),Z3886⟩⟩,⟨⟨⟨Z160,Z4612,Z160,Z160⟩,⟨Z1347,Z6004,Z1347,Z1347⟩,⟨(R u109 Z2319 109),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3046⟩,⟨⟨(R u12 Z522 12),(R Z4834 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1566 29),(R (R Z6600 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2557 113),Z3333⟩,⟨⟨Z969,(R Z5377 u112 112),Z969,Z969⟩,⟨Z1860,(R (R Z6880 u64 64) u128 128),Z1860,Z1860⟩,Z2743,Z3715⟩,⟨⟨Z1133,Z5666,Z1133,Z1133⟩,⟨(R u42 Z2156 42),Z7355,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R (R Z2890 u104 104) u128 128),(R Z4038 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4048 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u94 94),Z5679,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u42 Z2162 42),(R Z7489 u24 24),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4620,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1355 u94 94),Z6024,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3051⟩,⟨⟨(R u79 Z555 79),(R Z4839 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6652 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2577 49),Z3353⟩,⟨⟨Z981,(R Z5385 u112 112),Z981,Z981⟩,⟨Z1868,(R Z6921 u28 28),Z1868,Z1868⟩,Z2752,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4401 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R (R Z5746 u96 96) u112 112),Z1184,Z1184⟩,⟨Z2230,Z7534,Z2230,Z2230⟩,Z2973⟩,⟨⟨(R Z269 u14 14),(R Z4704 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1394,Z6132,Z1394,Z1394⟩,⟨(R u45 Z2394 45),Z7824,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3094⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4863 u72 72) u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1759 u106 106),(R (R Z6730 u64 64) u128 128),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2615 113),Z3495⟩,⟨⟨Z1021,(R Z5438 u112 112),Z1021,Z1021⟩,⟨Z1960,Z7039,Z1960,Z1960⟩,Z2776,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4494 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5808 u112 112),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2250,Z7612,Z2250,Z2250⟩,Z3003⟩,⟨⟨(R Z321 u15 15),(R (R Z4788 u72 72) u96 96),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R (R Z1464 u76 76) u96 96),Z6432,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,(R u113 Z2512 113),(R Z3180 u64 64)⟩,⟨⟨Z905,(R (R Z4894 u72 72) u112 112),Z905,Z905⟩,⟨Z1820,(R Z6807 u28 28),Z1820,Z1820⟩,Z2662,Z3564⟩,⟨⟨Z1040,(R Z5516 u112 112),Z1040,Z1040⟩,⟨(R u40 (R u39 Z2032 39) 40),Z7101,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,Z2802,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4546 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,Z5956,Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R Z7667 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3032⟩,⟨⟨(R Z455 u77 77),(R Z4814 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),Z6533,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95)⟩,(R u49 Z2528 49),Z3254⟩,⟨⟨Z933,Z5353,Z933,Z933⟩,⟨(R u40 Z1836 40),(R (R Z6847 u64 64) u128 128),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2681,Z3633⟩,⟨⟨Z1114,(R Z5612 u112 112),Z1114,Z1114⟩,⟨(R u40 Z2050 40),(R (R Z7277 u64 64) u128 128),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2841,(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4280,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,(R Z5699 u112 112),Z1148,Z1148⟩,⟨Z2199,(R (R Z7500 u64 64) u128 128),Z2199,Z2199⟩,(R u113 Z2939 113)⟩,⟨⟨(R u1 Z195 1),Z4679,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z6036,Z1360,Z1360⟩,⟨(R u45 Z2332 45),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3066⟩,⟨⟨(R Z562 u76 76),(R Z4846 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6668,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2587 49),Z3375⟩,⟨⟨Z985,Z5389,Z985,Z985⟩,⟨(R u109 Z1906 109),(R Z6959 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2757,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4410,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,(R Z5774 u112 112),Z1193,Z1193⟩,⟨Z2236,Z7546,Z2236,Z2236⟩,Z2985⟩,⟨⟨(R u78 Z281 78),(R Z4708 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1406,Z6160,Z1406,Z1406⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7848 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4867 u72 72),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,Z2628,Z3503⟩,⟨⟨Z1025,(R Z5455 u96 96),Z1025,Z1025⟩,⟨(R Z1971 u104 104),Z7062,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2780,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4510,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1260 29),Z5816,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R (R Z7638 u24 24) u28 28),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,Z3009⟩,⟨⟨Z354,(R Z4795 u72 72),Z354,Z354⟩,⟨(R u29 Z1470 29),(R Z6456 u24 24),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2516 113),(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z920,(R Z4898 u72 72),Z920,Z920⟩,⟨(R u40 Z1824 40),(R Z6820 u24 24),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2666,Z3575⟩,⟨⟨(R u29 Z1051 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R Z7125 u28 28),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z2818,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4570 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1333 u28 28),Z5980,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2305 45),(R Z7673 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3037⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z4821 u72 72) u112 112),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u29 Z1505 29),Z6556,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2550 113),(R Z3263 u95 95)⟩,⟨⟨Z954,Z5361,Z954,Z954⟩,⟨Z1847,(R (R Z6855 u64 64) u128 128),Z1847,Z1847⟩,(R u113 Z2714 113),Z3644⟩,⟨⟨(R Z1119 u24 24),(R Z5643 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z2133 u106 106),Z7330,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2867,(R Z4027 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4328 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1171 u24 24),(R (R Z5720 u96 96) u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2212,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2212,Z2212⟩,(R u42 Z2952 42)⟩,⟨⟨(R u65 Z232 65),(R Z4695 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,Z6064,Z1380,Z1380⟩,⟨(R u109 Z2363 109),Z7735,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3080⟩,⟨⟨(R u12 Z580 12),(R (R Z4850 u72 72) u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6688 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2591 49),Z3427⟩,⟨⟨Z992,(R Z5410 u112 112),Z992,Z992⟩,⟨(R u40 Z1925 40),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2768,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4449 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u95 95),(R Z5779 u112 112),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2240,Z7553,Z2240,Z2240⟩,Z2994⟩,⟨⟨(R u78 Z291 78),Z4719,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1411 u95 95),Z6216,(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u49 Z2496 49),Z3105⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4873 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,Z6775,Z1800,Z1800⟩,Z2650,Z3527⟩,⟨⟨Z1032,(R Z5476 u112 112),Z1032,Z1032⟩,⟨Z1975,Z7085,Z1975,Z1975⟩,Z2784,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4520 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z5856 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2261 12),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3017⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4800 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R Z6484 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2520 113),Z3211⟩,⟨⟨Z924,(R Z4902 u72 72),Z924,Z924⟩,⟨Z1828,(R Z6832 u28 28),Z1828,Z1828⟩,Z2670,Z3613⟩,⟨⟨(R u93 Z1077 93),(R Z5577 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z7152,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2831,Z3883⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4602 u112 112),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1341,Z5992,Z1341,Z1341⟩,⟨(R u109 Z2315 109),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3043⟩,⟨⟨Z512,(R Z4825 u72 72),Z512,Z512⟩,⟨(R u29 Z1555 29),(R (R Z6567 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2554 113),Z3320⟩,⟨⟨Z962,(R Z5369 u96 96),Z962,Z962⟩,⟨Z1854,(R (R Z6873 u64 64) u128 128),Z1854,Z1854⟩,Z2731,Z3707⟩,⟨⟨Z1127,Z5648,Z1127,Z1127⟩,⟨(R u42 Z2150 42),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R (R Z2887 u104 104) u128 128),(R (R Z4032 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4374,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1177,(R (R Z5738 u96 96) u112 112),Z1177,Z1177⟩,⟨Z2223,Z7524,Z2223,Z2223⟩,(R u42 Z2962 42)⟩,⟨⟨Z247,(R Z4700 u112 112),Z247,Z247⟩,⟨(R Z1384 u28 28),Z6092,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2383 45),(R (R Z7753 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3087⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4856 u72 72) u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u42 Z1723 42),Z6704,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u113 Z2605 113),Z3488⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5416,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u40 Z1940 40),(R (R Z7008 u64 64) u128 128),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2772,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4466,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1234,Z5788,Z1234,Z1234⟩,⟨(R u42 Z2245 42),(R Z7568 u24 24),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z2998 u106 106)⟩,⟨⟨Z300,Z4730,Z300,Z300⟩,⟨Z1448,(R (R Z6400 u64 64) u128 128),Z1448,Z1448⟩,(R u113 Z2508 113),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4890 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R Z6795 u28 28),Z1815,Z1815⟩,Z2654,Z3536⟩,⟨⟨Z1036,(R Z5499 u112 112),Z1036,Z1036⟩,⟨(R u40 (R u39 Z1987 39) 40),Z7092,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,(R u39 Z2795 39),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4536 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,(R Z5866 u112 112),Z1304,Z1304⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z7651 u24 24) u64 64) u128 128),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3028⟩,⟨⟨(R u65 Z441 65),(R Z4809 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),(R Z6496 u28 28),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2524 49),(R Z3233 u64 64)⟩,⟨⟨Z929,(R Z5322 u112 112),Z929,Z929⟩,⟨Z1832,Z6839,Z1832,Z1832⟩,Z2674,Z3617⟩,⟨⟨Z1095,(R Z5593 u112 112),Z1095,Z1095⟩,⟨(R u40 Z2045 40),Z7211,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R Z2837 u103 103),Z3939⟩⟩,⟨⟨⟨Z164,Z4614,Z164,Z164⟩,⟨Z1348,Z6008,Z1348,Z1348⟩,⟨(R u109 Z2320 109),(R Z7690 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3047⟩,⟨⟨(R Z538 u15 15),(R Z4835 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1568 29),Z6632,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2558 113),Z3337⟩,⟨⟨Z970,Z5379,Z970,Z970⟩,⟨Z1864,(R (R Z6882 u64 64) u128 128),Z1864,Z1864⟩,Z2748,Z3716⟩,⟨⟨Z1134,(R Z5667 u112 112),Z1134,Z1134⟩,⟨(R u42 Z2157 42),Z7364,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R (R Z2891 u104 104) u128 128),(R Z4042 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26785 ok26785)
