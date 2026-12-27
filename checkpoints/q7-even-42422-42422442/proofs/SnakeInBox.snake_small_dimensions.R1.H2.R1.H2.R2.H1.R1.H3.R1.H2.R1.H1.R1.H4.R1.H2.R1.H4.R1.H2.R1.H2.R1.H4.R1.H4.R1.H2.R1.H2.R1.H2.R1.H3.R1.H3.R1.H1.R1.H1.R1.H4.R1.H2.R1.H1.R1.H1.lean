import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 8781587019075087368230) (lf 57349)) (node (lf 999886538786652302) (lf 13422952520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907571875973) (lf 7896161336625625464904) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 6789032397843495747592) (lf 15369543845) (lf 15369543845))) (node (node (lf 13355901063) (lf 1597584) (lf 1153051260267364422) (lf 13355901063)) (node (lf 59926672416805) (lf 7822320290746845429784) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315529803) (lf 698139315632504846) (lf 7315529803) (lf 7315529803)) (node (lf 17114718439) (lf 6051207673089068548108) (lf 17114718439) (lf 17114718439))) (node (node (lf 6420178585566483398790) (lf 1144021518340046878) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460881) (lf 8264916051025648255006) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 13288824902) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323415) (lf 1153018271696814102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47830836371463) (lf 963880277192015939) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056363) (lf 9371909854331165917228) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 1130531061630828592) (lf 8523620447) (lf 8523620447)) (node (lf 3178773) (lf 15972810840) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3342691) (lf 9076626843361478115376) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 6346382606463792283672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 738675560167014408) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 17180983304) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609030) (lf 10200834072) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739076749) (lf 9371657643955939688476) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845521) (lf 1130485979774369812) (lf 16040845521) (lf 16040845521)) (node (lf 17248919761) (lf 1153030365653811212) (lf 17248919761) (lf 17248919761))) (node (node (lf 936845489248239752) (lf 1144008871808360492) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864357) (lf 109961766567966) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 16846340214) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753864818872) (lf 114360350015526) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1253401) (lf 711652313672171544) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 9371810776238875213870) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 1130537659237564472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 6494001601647080685604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3228023) (lf 9076843016143592292400) (lf 4630618117)) (node (lf 3825524773) (lf 6420241640352802766872) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 1062934733338279944) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908937) (lf 6789194527430081380360) (lf 1908937) (lf 1908937))) (node (node (lf 86321394720907) (lf 878296495806578716) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 9371729701549977747484) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 1130533258775068692) (lf 6510223433) (lf 6510223433)) (node (lf 7986896947) (lf 8560081961807954444302) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190542357) (lf 963869282075697204) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 140748495478820) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099197104318) (lf 134152230699056) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101715094446217) (lf 900805697045331996) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1107993270875504708) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 1153022670682914852) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 936856480538820676) (lf 2617319431)) (node (lf 7046897713) (lf 7379508360984463310872) (lf 7046897713) (lf 7046897713)) (node (lf 128107132035269) (lf 792718755963994124) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 1215988393071165446) (lf 783715955963707422) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8781505959783715618958) (lf 8265006121918684200988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309182611) (lf 1130537656955863062) (lf 16309182611) (lf 16309182611)) (node (lf 16443547861) (lf 6493992585651732906004) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525703317) (lf 17046986878) (lf 117108525703317) (lf 117108525703317)) (node (lf 516147) (lf 109962706092076) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1071947981182058534) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 17181474884) (lf 3293443) (lf 3293443))) (node (node (lf 1279055281468424212) (lf 900814493138354220) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1153027620231151792) (lf 123158724870216) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315726437) (lf 138004279394392) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 8560081975002093977638) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 8707908129171172032550) (lf 155655)) (node (lf 1335331) (lf 17046831230) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 9371954912317672259668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 90169080578056) (lf 7986815079) (lf 7986815079))) (node (node (lf 4899151881) (lf 109964250185800) (lf 1153049061915164752) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 9371900836136794882072) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436383245) (lf 792718756098211854) (lf 5436383245) (lf 5436383245)) (node (lf 16040960233) (lf 101164465455116) (lf 16040960233) (lf 16040960233))) (node (node (lf 97316511015049) (lf 810742495423397932) (lf 97316511015049) (lf 97316511015049)) (node (lf 7717953587) (lf 7379481342685233922078) (lf 7717953587) (lf 7717953587)) (node (lf 990909030104334484) (lf 720923) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896633) (lf 101166076067876) (lf 16577896633) (lf 16577896633))) (node (node (lf 118207768879251) (lf 1144024269602144328) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1130537658700693552) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 129757942218856) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3162479) (lf 1153029268558086192) (lf 1204363)) (node (lf 1026919682631049378) (lf 7084252369413516525592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 792718755695558664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 738665111585325064) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 864774695835664408) (lf 5033287691) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 7084324429206577840156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 1130493676355878932) (lf 13624729743) (lf 13624729743)) (node (lf 17248886961) (lf 91268994875406) (lf 17248886961) (lf 17248886961))) (node (node (lf 3422740499) (lf 864786796906020910) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 747687708499165220) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 25502318652) (lf 130853024677926) (lf 25502318652) (lf 25502318652))) (node (node (lf 48929945346057) (lf 10201727000) (lf 48929945346057) (lf 48929945346057)) (node (lf 864795044384964764) (lf 8265096203806836424750) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490641) (lf 1130512371275055172) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522847) (lf 8781397866791225835556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 882806687940509752) (lf 10000343173)) (node (lf 3288653833) (lf 7379472332187444281368) (lf 3288653833) (lf 3288653833)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 792708307113869320) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155303) (lf 7822230220953321111580) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206673) (lf 140754333892628) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 1153035863346249742) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 1144013269854871604) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7379481350381815316524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210438565912) (lf 1130504672680280102) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249067201) (lf 114361557975096) (lf 17249067201) (lf 17249067201))) (node (node (lf 828746454143238280) (lf 783713206245113886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568176) (lf 9371846808334429126708) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 108862053744710) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 891802892078989348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 83572547936280) (lf 1044942872669519940) (lf 4764852231)) (node (lf 10920940896786848202788) (lf 9371756720948718764056) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1044949476249747652) (lf 882790748511567884) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114718443) (lf 7674737322161552801800) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365063) (lf 13087522846) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622125) (lf 9371846795140289593372) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158293) (lf 11007123492) (lf 64327135158293) (lf 64327135158293)) (node (lf 1103514964915290292) (lf 1153055654958497812) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626117) (lf 900825483422752832) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 139649520484396) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 140748629696550) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 134153707094086) (lf 3514795) (lf 3514795))) (node (node (lf 846763051944411276) (lf 810743600102408238) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 7674674288259443916838) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 7231952435987167510576) (lf 286739)) (node (lf 417827) (lf 1144019868133081152) (lf 417827) (lf 417827)) (node (lf 12027736550504451858498) (lf 698136016694919176) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 107761266884616) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187370119) (lf 139648916652158) (lf 1153051262549065832) (lf 110511187370119)) (node (lf 97318390292621) (lf 6420178592157042720796) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061718728716) (lf 85221681332238) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16040927441) (lf 135249326424076) (lf 16040927441) (lf 16040927441))) (node (node (lf 114908697043081) (lf 864785690951942188) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 9371729702649489375262) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 15570526312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985321) (lf 11006574628) (lf 17248985321) (lf 17248985321))) (node (node (lf 118208171532435) (lf 1008922871206674467) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 116559910174766) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 882806692436803640) (lf 1827031) (lf 1827031)) (node (lf 3408153) (lf 130857722298476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3285391) (lf 936845485422542896) (lf 1597587)) (node (lf 3154436103) (lf 8264843990133075312664) (lf 3154436103) (lf 3154436103)) (node (lf 57729259987013) (lf 882790748243132424) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 6494001586253917896712) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 8264916049926136627228) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 1130500273425743892) (lf 16040845455) (lf 16040845455)) (node (lf 1153052362330144944) (lf 129751902421006) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 8265006123018195828766) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 1130504672546062372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640414) (lf 101166881374256) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48932092846089) (lf 963853892805378072) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 9371954891426951331886) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 138001863344196) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457321) (lf 7305703376888051138596) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 140749837107256) (lf 11074117765)) (node (lf 7046750217) (lf 95667712540696) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 1130481581190922252) (lf 57729796874249) (lf 57729796874249)) (node (lf 893035) (lf 9002803816279254106120) (lf 893035) (lf 893035))) (node (node (lf 702640716170477700) (lf 900827138327379996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 109961632350236) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 792718756635082774) (lf 1728595) (lf 1728595)) (node (lf 7852679253) (lf 107762072190996) (lf 7852679253) (lf 7852679253))) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 98967589650476) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 1130512369261789222) (lf 778315) (lf 778315)) (node (lf 17248821441) (lf 135252279214136) (lf 17248821441) (lf 17248821441))) (node (node (lf 237595) (lf 900806796556959774) (lf 237595) (lf 237595)) (node (lf 1441187619047669808) (lf 9371909858729212428340) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 1130533262130511942) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 140748494929956) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 86871082819614) (lf 936857580050448454) (lf 9597689991)) (node (lf 11745468587) (lf 117657945423896) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 1044920335097200652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1958119) (lf 936823495189987336) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 900806791725080606) (lf 11745239183) (lf 11745239183)) (node (lf 97318524526737) (lf 9371954881531346681884) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 11812429872) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 108861718052886) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6641530511650192507012) (lf 963875879145463872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 882802294390292528) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 954858788178526254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 7896107289032050409536) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1071986464089030764) (lf 15906709733) (lf 15906709733)) (node (lf 3490125) (lf 9002839861568947552294) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 8560118009296671146032) (lf 1138821)) (node (lf 1466531) (lf 1144024266179592264) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 1130485978969063432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663))) (node (node (lf 684626317392527492) (lf 774708756306296856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511141) (lf 7379409283991684235292) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415695) (lf 1071941932995690510) (lf 14027415695) (lf 14027415695)) (node (lf 16040730801) (lf 1153012773467504652) (lf 16040730801) (lf 16040730801))) (node (node (lf 936828446616682632) (lf 954857684640227372) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864371) (lf 7896017198347805163550) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 15973179502) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753999134952) (lf 135250937036836) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 963857191877664914) (lf 1008923970718318627) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499757) (lf 7379562416274619760686) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 1044936279022436408) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 17181818990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1044931877553242160) (lf 1409359877)) (node (lf 1035923583015338118) (lf 7084261376612771282968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 85221278679048) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 747672310840082440) (lf 15638257865) (lf 15638257865))) (node (node (lf 1946263563) (lf 963853888912908312) (lf 1946263563) (lf 1946263563)) (node (lf 26941189316623) (lf 7379481341585722294300) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159822) (lf 1130512368053829652) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1153051262549885104) (lf 7674593210272011567118) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1220629) (lf 900818886352986164) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 9371846796239801221150) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 1044925283906158628) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310257855) (lf 11811881008) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10330573028832560971784) (lf 783712106733486108) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575599) (lf 123157382692916) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1130533261996294212) (lf 843843) (lf 843843)) (node (lf 3195187) (lf 9076590807967389319204) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 891820484265033796) (lf 13221798021)) (node (lf 3825508361) (lf 7895990173451506008088) (lf 3825508361) (lf 3825508361)) (node (lf 110514274869385) (lf 738675560435449868) (lf 110514274869385) (lf 110514274869385)) (node (lf 892973) (lf 7674674271766769500168) (lf 892973) (lf 892973))) (node (node (lf 774704907479523460) (lf 1008913529384468508) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7010555477762724118670) (lf 139648446742556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309199059) (lf 85222218203158) (lf 16309199059) (lf 16309199059)) (node (lf 13724904574675183108148) (lf 127553281785876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 7896017206044386557996) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1044926383417786406) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 13154058308) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 783720902826508332) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 117660629778496) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 1044949473161969744) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 7231916401692590342182) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134610055) (lf 107213927612460) (lf 1044943972181147718) (lf 10134610055)) (node (lf 15772016811) (lf 7822284261949826400280) (lf 15772016811) (lf 15772016811)) (node (lf 614411) (lf 1071941932861472780) (lf 614411) (lf 614411)) (node (lf 1958063) (lf 1044909887320686600) (lf 1958063) (lf 1958063))) (node (node (lf 96217938911367) (lf 963857187447529502) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702673) (lf 7084324430306089467934) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 13153894427) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783975) (lf 17181098006) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957683957892) (lf 1144019866924638272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 9371846803936382615596) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 936845489918836784) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 135253889826896) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777399830) (lf 900818891184865332) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5704851525) (lf 9371900858127027437632) (lf 5704851525) (lf 5704851525)) (node (lf 15906676933) (lf 140754334679156) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 1153029267886997542) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 1153035864956862502) (lf 90117)) (node (lf 999903581552459926) (lf 14228258900) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 9371900862525073948744) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 78074452492296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13356032135) (lf 105564056191040) (lf 1044949469739286608) (lf 13356032135)) (node (lf 59926672416781) (lf 7896107267041817853976) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436432397) (lf 1130485979371716622) (lf 5436432397) (lf 5436432397)) (node (lf 140203773452463) (lf 90169349013516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 783720904101576748) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446912544912) (lf 9371720695450234617886) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134705007206549) (lf 16845946950) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050111280365782) (lf 8560117995003019984918) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10256777027746147745798) (lf 963880284506996808) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056347) (lf 9371954890327439704108) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1062946279485440048) (lf 6510338079) (lf 6510338079)) (node (lf 3195157) (lf 16375513176) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3178857) (lf 7674728336952530599984) (lf 1204359)) (node (lf 99517413499013) (lf 6420169582758764707864) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 1130493675550572552) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 6125057697579801018376) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803498022609028) (lf 10939990040) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304812884109) (lf 6420241642551826022428) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966988943) (lf 9932333076) (lf 14966988943) (lf 14966988943)) (node (lf 17248919729) (lf 1044912086343942156) (lf 17248919729) (lf 17248919729))) (node (node (lf 1204243) (lf 1144021519279570988) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 116558836432926) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 2097179) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 11140792358) (lf 2089211) (lf 2089211))) (node (node (lf 13745439023113) (lf 774702708455473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 7822320302841473335342) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818520) (lf 1130538758749208632) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 1153052358302613552) (lf 4630683653)) (node (lf 2617548809) (lf 6641602569237720039448) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 1130533257969762312) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 7231916385199915925512) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 783715955829489692) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 98966515908636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712329) (lf 1098963531162615828) (lf 1712329) (lf 1712329)) (node (lf 16577896691) (lf 1153018271159943182) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 963877534721294388) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 9371954882630858309662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332377) (lf 792724804284579878) (lf 53332287332377) (lf 53332287332377)) (node (lf 9408965512754617893054) (lf 135251742343216) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828746454143238280) (lf 954848892573876252) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325151) (lf 9371810779537410097204) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130538759554515012) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 7305793448880598712356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 8560226106682844512324) (lf 4764803079)) (node (lf 7046832137) (lf 7822230218754297856024) (lf 7046832137) (lf 7046832137)) (node (lf 114912455598217) (lf 1130500272888872972) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324271) (lf 882780299661443080) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1215997189164187654) (lf 810734798842003486) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8781505959233624260750) (lf 9371810766343270563868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 1107970730551590934) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547829) (lf 1153011674492731412) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 17046683715) (lf 99516071190661) (lf 99516071190661)) (node (lf 516123) (lf 116559775957036) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 114362497499206) (lf 3318163) (lf 3318163))) (node (node (lf 1279055281468424204) (lf 954857688666898476) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1153027620231119024) (lf 139651399532616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852597349) (lf 134150821412952) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 9002803832771928522790) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 1153049059096592422) (lf 548871)) (node (lf 303139) (lf 900825488254632000) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 9371954913417183887446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 91268592222216) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205143286557491204) (lf 116559172468820) (lf 1062977062656868440) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 9371909843336049639448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315529741) (lf 882790748645785614) (lf 7315529741) (lf 7315529741)) (node (lf 17248936173) (lf 9395961868) (lf 17248936173) (lf 17248936173))) (node (node (lf 114908697059465) (lf 11544059948) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920812058490978322) (lf 7822203200455068467230) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1098999269653364884) (lf 1269848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001705) (lf 107763145932836) (lf 17249001705) (lf 17249001705))) (node (node (lf 87421443301511) (lf 963886874261880867) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575917) (lf 9371756733043346669614) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1130538758212337712) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 134155988795496) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3211631) (lf 891809489148756016) (lf 1335435)) (node (lf 1026915284114751620) (lf 7379400274593406222360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 8560027915313891016712) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 878307490654584856) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 7379472334386467536924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681615) (lf 747682760227078164) (lf 16040681615) (lf 16040681615)) (node (lf 15638077617) (lf 96766553096206) (lf 15638077617) (lf 15638077617))) (node (node (lf 5570224147) (lf 878307492130979886) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740197) (lf 7379562407478526738462) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917328870719638) (lf 792723704772952100) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 25502253116) (lf 134151559610406) (lf 25502253116) (lf 25502253116))) (node (node (lf 48932092846103) (lf 864774701003046936) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 9371900848231422787630) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 936856485035114564) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195173) (lf 9002758795676143108132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 8560181064089500958776) (lf 11074084997)) (node (lf 7046832167) (lf 7822194189957278826520) (lf 7046832167) (lf 7046832167)) (node (lf 57729259970569) (lf 140747891343368) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 8560081958509419560968) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524477583) (lf 7896017197248293535772) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712273) (lf 10403102742) (lf 1712273) (lf 1712273)) (node (lf 16309182643) (lf 1153052356020912142) (lf 16309182643) (lf 16309182643))) (node (node (lf 83417800140907063963435012) (lf 1144021519816441908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 882796796832153638) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067201) (lf 12348751928) (lf 17249067201) (lf 17249067201))) (node (node (lf 101165338640520) (lf 810734804009386014) (lf 101165338640520) (lf 101165338640520)) (node (lf 11806208975238779568176) (lf 7896161325630509187124) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 138001997561926) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 8560181053094384680996) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 107212585435160) (lf 140750642413636) (lf 2617434119)) (node (lf 3154485291) (lf 105563317338136) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 891797947766325260) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1958123) (lf 891787498916200456) (lf 1958123) (lf 1958123))) (node (node (lf 9731956871) (lf 864780749256523806) (lf 9731956871) (lf 9731956871)) (node (lf 4362477615) (lf 8265096193911231774748) (lf 4362477615) (lf 4362477615)) (node (lf 64327403610181) (lf 16845668388) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 900827140743299136) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 7379562415175108132908) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 135253218738246) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 11678122030) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 139652339056726) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1108013062084804712) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 828753596807315494) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 7305739412282139934768) (lf 548883)) (node (lf 1351843) (lf 954873081829687368) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 698139315229851656) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 139647641436227) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 6641539521041959993372) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254454881517580) (lf 1044920335231418382) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16040927409) (lf 17181016076) (lf 16040927409) (lf 16040927409))) (node (node (lf 114910844559501) (lf 900814488306286627) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089970077883973778) (lf 98966650126366) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1761367) (lf 16846225512) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 127554355527716) (lf 17248985273) (lf 17248985273))) (node (node (lf 118208171532423) (lf 1008922877850550356) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 117659421818926) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 1130511270958104632) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 135255768875116) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 8560226095687728234544) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 9371648634557661675544) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1130511267736879112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 6789149491433807593480) (lf 7047258185) (lf 7047258185))) (node (node (lf 13624270987) (lf 954852741401444376) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 9371720694350722990108) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978771065159878) (lf 1130504671472320532) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1071986469257216176) (lf 130851414065166) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12013723795) (lf 864790095440904244) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9371810767442782191646) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 882795697320525860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640382) (lf 107763951239216) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330428896601853558792) (lf 1143997877900525592) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243487) (lf 105565196386356) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 1044942876092203076) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375405) (lf 792723700276658212) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 8781695115361749106744) (lf 13221601413)) (node (lf 3825606693) (lf 7084333434206809341976) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745161) (lf 698139315498287116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742765) (lf 9076590792574226530312) (lf 7315742765) (lf 7315742765))) (node (node (lf 774698310208405636) (lf 954870333855924252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971407) (lf 116558702215196) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 1130500273559961622) (lf 5839167571) (lf 5839167571)) (node (lf 7852679221) (lf 108861583835156) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 7084360466799689891884) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 936839992360697894) (lf 680011) (lf 680011)) (node (lf 3162371) (lf 17181376568) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 954849992085504030) (lf 253979) (lf 253979)) (node (lf 1441187618913452080) (lf 9371954894725486215220) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 1130534361642156102) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 1153049058962374692) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 107212988088350) (lf 8560226107782356140102) (lf 10134560903)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 1130531059214909452) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 900827138461597726) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702701) (lf 6420241643651337650206) (lf 11879702701) (lf 11879702701)) (node (lf 12544182333624451366932) (lf 16845766704) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1684411689229664342) (lf 10067050518) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 7822122132367603810436) (lf 963877535526600768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564843) (lf 9371810775139363586092) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130511270421233712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 129756331606096) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 1144009972528431150) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 9371846814931498893376) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1130537662727225452) (lf 15638241477) (lf 15638241477)) (node (lf 3293523) (lf 1153022670817132582) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 8707691961886615994416) (lf 1204357)) (node (lf 1351717) (lf 963886878154211412) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 9127026696) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 129751499767816) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 774702703288090648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 7822131141761518780444) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966988999) (lf 1130534357884059662) (lf 14966988999) (lf 14966988999)) (node (lf 17248919785) (lf 7231916387398939181068) (lf 17248919785) (lf 17248919785))) (node (node (lf 7674638247921714299016) (lf 963864884028997667) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412517) (lf 8264952079822667284510) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 16846274670) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134904) (lf 17181212708) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 963853893275631750) (lf 1008923970718318659) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499741) (lf 7822284274044454305838) (lf 499741) (lf 499741)) (node (lf 17114587295) (lf 1130531062167699512) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 135256305746036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 1062946276331159600) (lf 2483101701)) (node (lf 126455045701766) (lf 7379409281792660979736) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333745223) (lf 137997836812296) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908965) (lf 8560036922513145774088) (lf 1908965) (lf 1908965))) (node (node (lf 1946263557) (lf 1143997876692082712) (lf 1946263557) (lf 1946263557)) (node (lf 61026184060967) (lf 7822203199355556839452) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065127054) (lf 85222083985428) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986913395) (lf 1153012773601722382) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496403) (lf 900827139937992756) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 7896161313535881281566) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 1062939682415673380) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099734106334) (lf 127555160834096) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84122774184073) (lf 810733704497758236) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 139650057355316) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 1130534361507938372) (lf 843811) (lf 843811)) (node (lf 3277107) (lf 1153018272636338212) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3539325) (lf 8560181070686570725444) (lf 1105927)) (node (lf 7046897701) (lf 9371729699350954491928) (lf 7046897701) (lf 7046897701)) (node (lf 128107132035271) (lf 1130493675819008012) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 828737104132898824) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 7379562406379015110684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1044920335768289302) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 134150351650836) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283283) (lf 15033720928) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 8264952087519248678956) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1130531060959739942) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 810742500590780460) (lf 1269899) (lf 1269899)) (node (lf 869299194305118384) (lf 123158187999296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 1062963871671484496) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 7305703377987562766374) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 95668451541038) (lf 140750776631366) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 7896071238244798824472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 1098963530625744908) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 140746615881736) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 963857187447791646) (lf 10671480967) (lf 10671480967)) (node (lf 106114751766673) (lf 7379472335485979164702) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 13154607172) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 6493992586751244533782) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957885309060) (lf 1144021520621748288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466523) (lf 8265096202707324796972) (lf 1466523) (lf 1466523)) (node (lf 123160135106716) (lf 96767425839152) (lf 123160135106716) (lf 123160135106716)) (node (lf 3211535) (lf 17181573200) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613777399822) (lf 954862086713409588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 76974940848136) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 1153030367398641702) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 1044926379995103270) (lf 286725)) (node (lf 999903581552459918) (lf 14362476630) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276696404162) (lf 8265105231896812109908) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 6493893499862860808200) (lf 1892455) (lf 1892455))) (node (node (lf 7305658333200028598407) (lf 107215269789760) (lf 140751447720016) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 9371846792941266337816) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315480589) (lf 10403037198) (lf 7315480589) (lf 7315480589)) (node (lf 16040911023) (lf 91268860657676) (lf 16040911023) (lf 16040911023))) (node (node (lf 97316511015053) (lf 878297596391964716) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 95668115193886) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 13959913552) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 91270471270436) (lf 17249001717) (lf 17249001717))) (node (node (lf 10256777031044682629126) (lf 1008916280780783688) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 98967723868206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130533260654116912) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 16509747288) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3211625) (lf 882802289893998640) (lf 1335431)) (node (lf 125906229502117) (lf 6641530511643681980440) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 747682759421771784) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 6493992579054663139336) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 10201096216) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 6641602571436743295004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 10403086356) (lf 16040730767) (lf 16040730767)) (node (lf 15906513073) (lf 1153049057351761932) (lf 15906513073) (lf 15906513073))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 2097307) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 127554489745446) (lf 2056435) (lf 2056435))) (node (node (lf 48929945346069) (lf 783709907710230552) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 7896107279136445759534) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 140754334187576) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440927) (lf 747687704002871332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3277175) (lf 1153056756349190192) (lf 4630814725)) (node (lf 7046750245) (lf 94568200896536) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 1130537656016338952) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 7305703361494888349704) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 878300893853155356) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510375) (lf 7084360458003596869660) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399313) (lf 1130537656821645332) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 8560117990604973473806) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 1008905279020367907) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 6641611587432091074604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972287513) (lf 1130500274633703462) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105599) (lf 17181311024) (lf 2105599) (lf 2105599))) (node (node (lf 84122707067016) (lf 1144000076923781148) (lf 84122707067016) (lf 84122707067016)) (node (lf 1144019871287591070) (lf 7822320306140008218676) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1990885) (lf 140754334285892) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 882795692824231972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 8707800059272789360708) (lf 1543626759)) (node (lf 7046897673) (lf 7896017195049270280216) (lf 7046897673) (lf 7046897673)) (node (lf 128106595131529) (lf 828747552983023628) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438291503) (lf 8560172030501967134728) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 87420906365067) (lf 10940039198) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 7822320292945868685340) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1130538756467507222) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 1153018271562596372) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834534455200006170) (lf 117659287601196) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1130537658029604902) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 13288276038) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 963864887921655852) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 117661971955796) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258181) (lf 1062977065811017832) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 1153018272770555942) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 1153051258119880742) (lf 155659)) (node (lf 319523) (lf 954868683783176256) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 698134917183275016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 96766150443016) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 116557896908867) (lf 140753058463832) (lf 84122371432583)) (node (lf 90673421238057828838834188) (lf 9371954879332323426328) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7315431437) (lf 1130511268139532302) (lf 7315431437) (lf 7315431437)) (node (lf 16040960177) (lf 127552744914956) (lf 16040960177) (lf 16040960177))) (node (node (lf 114910844559503) (lf 13087637548) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 7895990176750040891422) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 2056280) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001657) (lf 108862657576996) (lf 17249001657) (lf 17249001657))) (node (node (lf 118208171548823) (lf 963886874261880899) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575901) (lf 105564793733166) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 140749300785200) (lf 1843423) (lf 1843423)) (node (lf 3277079) (lf 135255500439656) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3244399) (lf 8560181059691454447664) (lf 1597579)) (node (lf 1026919682161262724) (lf 7822122132363240767512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 828747552714588168) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 9002749773083725561864) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 900803493189935128) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 7822194192156302082076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 1130494775867523092) (lf 14966907023) (lf 14966907023)) (node (lf 17248690353) (lf 101164599672846) (lf 17248690353) (lf 17248690353))) (node (node (lf 10134659219) (lf 1144021519413788718) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 7822284265248361283614) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 1130500274499485732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914994790460) (lf 135251071254566) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945329673) (lf 900803498022076440) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1130517868833275972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309861) (lf 1153012775078117412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 936849883469054008) (lf 13221568645)) (node (lf 3825524745) (lf 7895981166252251250712) (lf 3825524745) (lf 3825524745)) (node (lf 57730333810761) (lf 140754333794312) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 8707655911099364409352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221927) (lf 8264952078723155656732) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206729) (lf 738675561106538518) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 82473304375316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980732527781374738436) (lf 12886237248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 12691792317210304249880) (lf 1130511269750145062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105569) (lf 127555697705016) (lf 2105569) (lf 2105569))) (node (node (lf 101165338624136) (lf 10604380190) (lf 101165338624136) (lf 101165338624136)) (node (lf 1441187619047702584) (lf 8265096207105371308084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1044943975603830854) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 1153030367264423972) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 89620667826204) (lf 8707908145663846449220) (lf 4764917767)) (node (lf 3020251147) (lf 109961363914776) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 1130512367516958732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938927759) (lf 864777994370547742) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477613) (lf 9371900838335818137628) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 11141341222) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260759) (lf 96767089967126) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136348821) (lf 954868679756505152) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 7822284272944942678060) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 828759098861748272) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 17181491270) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873428) (lf 864786795630952494) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 139653010145376) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1130538761970434152) (lf 7852564549) (lf 7852564549)) (node (lf 3375437) (lf 8560118003799113007142) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 7674674293757002055728) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 963880281084444744) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1130484879457419272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 114358336749576) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370117) (lf 139651064135806) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 86871887822876) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027415751) (lf 1130531059349127182) (lf 14027415751) (lf 14027415751)) (node (lf 17248936145) (lf 738667310608580620) (lf 17248936145) (lf 17248936145))) (node (node (lf 114910844559497) (lf 900814494413422636) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 7084360459103108497438) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 15838961772) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443580601) (lf 129753378816036) (lf 16443580601) (lf 16443580601))) (node (node (lf 711652314142883974) (lf 1144030862041055299) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499765) (lf 123156980039726) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 1130512370469748792) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 17181802604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3482023) (lf 8781587024572645507120) (lf 1089541)) (node (lf 95668720124038) (lf 6420178589958019465240) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933703852103) (lf 1130512367248523272) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 7231871349203642138632) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 954846689523949592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 6641611578635998052380) (lf 26941189349391) (lf 26941189349391)) (node (lf 999913480043151502) (lf 882790749048438804) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1153052362329948336) (lf 135249460641806) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14161207443) (lf 864790088998453300) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 7822320294045380313118) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 891802896575283236) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 108863462883376) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10330573028832560988180) (lf 711654512695427100) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341871) (lf 109963242962996) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 1130531062973005892) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457325) (lf 8560081973902582349860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 1153049060304551992) (lf 11074183301)) (node (lf 3288637449) (lf 7379481339386699038744) (lf 3288637449) (lf 3288637449)) (node (lf 114912455614661) (lf 1130484879725854732) (lf 114912455614661) (lf 114912455614661)) (node (lf 893029) (lf 1153018270757289992) (lf 893029) (lf 893029))) (node (node (lf 774704907479523466) (lf 963856087935901724) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015105872015) (lf 117658213859356) (lf 105015105872015) (lf 105015105872015)) (node (lf 102158438002440724053245970) (lf 882790749182656534) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852564533) (lf 114359142055956) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 7379508371979579588652) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297153620230170) (lf 91269867700262) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3187075) (lf 108864805060676) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 963857191340261406) (lf 1286299) (lf 1286299)) (node (lf 141300197744825) (lf 109964048269376) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 140754334302278) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1153051257985663012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 94568939913260) (lf 8707800060372300988486) (lf 11208302727)) (node (lf 15772000427) (lf 139648178307096) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1062934733606715404) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 8707800026287440527368) (lf 2089199) (lf 2089199))) (node (node (lf 10671480971) (lf 954849988058832926) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783057) (lf 6641602572536254922782) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308436063486623764) (lf 12349300792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783987) (lf 129752439291926) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957885309074) (lf 1008911880586788928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564827) (lf 7822320301741961707564) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 891809493645049904) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 130855843250256) (lf 3293449) (lf 3293449))) (node (node (lf 34636696838159) (lf 12080775220) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 7896161332227578953792) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 140754334613612) (lf 15638241445) (lf 15638241445)) (node (lf 3342675) (lf 882796792335859750) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 8781478938181588418608) (lf 1335429)) (node (lf 3557138469) (lf 1144030863249358932) (lf 3557138469) (lf 3557138469)) (node (lf 15503794375) (lf 10402988040) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 130851011411976) (lf 16577798375) (lf 16577798375))) (node (node (lf 900799099506311300) (lf 783709901133471768) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 7895918118056491204636) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730823) (lf 1098963530759962638) (lf 16040730823) (lf 16040730823)) (node (lf 15906709713) (lf 792710506137124876) (lf 15906709713) (lf 15906709713))) (node (node (lf 936845489248256140) (lf 963864884029186092) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64324987412501) (lf 9371756724247253647390) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254295) (lf 16846323828) (lf 65426915254295) (lf 65426915254295)) (node (lf 135256306679992) (lf 96768163708966) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 963857191877664902) (lf 1144031961552699459) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1130533261190987832) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 17181868148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3162487) (lf 140749300236336) (lf 4630585349)) (node (lf 1035923583015338118) (lf 7895918115857467949080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 1044920334828765192) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241481) (lf 9002758780282980319240) (lf 15638241481) (lf 15638241481))) (node (node (lf 3020136461) (lf 1144021517937393688) (lf 3020136461) (lf 3020136461)) (node (lf 61026184060943) (lf 7895990175650529263644) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978770662473870) (lf 1044920335634071572) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852679251) (lf 6789194530728616263694) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 954862082686738484) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 8265096195010743402526) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 1130533259848810532) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106302) (lf 129754184122416) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715094462613) (lf 10470162460) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114341567) (lf 7379562419573154644020) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 1098986071620747332) (lf 942147) (lf 942147)) (node (lf 3309875) (lf 828752497295687716) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 8707755023276515573828) (lf 1006706695)) (node (lf 7046733833) (lf 98966247473176) (lf 7046733833) (lf 7046733833)) (node (lf 114912455614601) (lf 747682759690207244) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 8560117987306438590472) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603750411) (lf 774706001822973982) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781442908838841073806) (lf 7822284264148849655836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309215443) (lf 1130531059885998102) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 135249863294996) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565532881048) (lf 9371756731943835041836) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056413) (lf 1062940781927301158) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 134153572876356) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 11543904300) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 139650862661696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8929278100447367282850) (lf 1071971070926241872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 7674638259462424887334) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 107214464483380) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1107970729880502284) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 8781695088973470040072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222791) (lf 963877533244899358) (lf 11745222791) (lf 11745222791)) (node (lf 12953460909) (lf 7822194193255813709854) (lf 12953460909) (lf 12953460909)) (node (lf 134704470319253) (lf 16845930564) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 6789140491931134230550) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 954873077803057219) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 9371900847131911159852) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 138000521166896) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 15570108504) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 1144013271063314484) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377215173) (lf 9371909865326282195008) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 6124949611188743929864) (lf 16443547845) (lf 16443547845)) (node (lf 3178841) (lf 936839987864404006) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 140748629147686) (lf 548869)) (node (lf 8191210140077751713934) (lf 15033565280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 954873085387358340) (lf 9371909876321398472788) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 8559928836122088685576) (lf 7449944167) (lf 7449944167))) (node (node (lf 1122313) (lf 109962102702152) (lf 8707908152260916215888) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 7896161310237346398232) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7315529797) (lf 747682759824424974) (lf 7315529797) (lf 7315529797)) (node (lf 17114718383) (lf 96766418878476) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697059469) (lf 810742501865848876) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187603) (lf 7084333437505344225310) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364932) (lf 16846028880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896681) (lf 96768029491236) (lf 16577896681) (lf 16577896681))) (node (node (lf 87421443301523) (lf 1144024264971190339) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 7084360467899201519662) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1130534360165761072) (lf 6376054815) (lf 6376054815)) (node (lf 3293461) (lf 2097240) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3309929) (lf 8560172052492199690288) (lf 1597575)) (node (lf 810742502000967812) (lf 85772107743256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777927) (lf 1130494775062216712) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 6789140484234552836104) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681671) (lf 738675560972320788) (lf 16040681671) (lf 16040681671)) (node (lf 17248886993) (lf 90169483231246) (lf 17248886993) (lf 17248886993))) (node (node (lf 3422724115) (lf 13087653934) (lf 3422724115) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 123155906297886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 2097403) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 129753513033766) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 810731505474502680) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 9371846805035894243374) (lf 12684992669) (lf 12684992669)) (node (lf 193520556769360) (lf 891820488761327684) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490079) (lf 8560036937906308562980) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3342711) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 3825606695) (lf 7084324427007554584600) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745221) (lf 1107970729612066824) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 7674638242969750470664) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 10940022812) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524510351) (lf 7379508363183486566428) (lf 97318524510351) (lf 97318524510351)) (node (lf 1843409) (lf 1107970730417373204) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 8781587005880947834894) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509573) (lf 1008913530995081268) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 95669054717996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 828753601303609382) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067233) (lf 108863999754296) (lf 17249067233) (lf 17249067233))) (node (node (lf 101165338640532) (lf 774706006990356510) (lf 101165338640532) (lf 101165338640532)) (node (lf 1581121) (lf 7896107282434980642868) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1130517868967493702) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 1153029267752779812) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 1335363) (lf 1153035866970128452) (lf 2617368583)) (node (lf 10920724719606016802824) (lf 8264952076524132401176) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 128107132035209) (lf 1130504670935449612) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648378493627318318) (lf 1153029265873731592) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9731956875) (lf 10603749406) (lf 9731956875) (lf 9731956875)) (node (lf 3288719405) (lf 7896107269240841109532) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610195) (lf 11006148635) (lf 64327403610195) (lf 64327403610195)) (node (lf 134705544077493) (lf 140747421188116) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 900825489529700416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 123156845821996) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130538757541249062) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 127556637229126) (lf 3416479) (lf 3416479))) (node (node (lf 121508719730837) (lf 1144008873016803372) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1130533264412213352) (lf 7047258149) (lf 7047258149)) (node (lf 3260743) (lf 7231952430489609371686) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 1153052357631524902) (lf 548875)) (node (lf 352291) (lf 963875883037933632) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 101164197019656) (lf 7986864231) (lf 7986864231))) (node (node (lf 110510650499207) (lf 117657408553027) (lf 140753863868504) (lf 110510650499207)) (node (lf 97318390292645) (lf 6346391615862070296604) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495254455284219972) (lf 1130512367651176462) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 17248936169) (lf 129751768203276) (lf 17248936169) (lf 17248936169))) (node (node (lf 97316510998665) (lf 864785697394393132) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308936883) (lf 8264925058224903012382) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 15570108443) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 114360215797796) (lf 16577798329) (lf 16577798329))) (node (node (lf 118207768879239) (lf 963886881576763476) (lf 118207768879239) (lf 118207768879239)) (node (lf 532541) (lf 109962840309806) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 140754334122032) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 17181769832) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3260783) (lf 1153030368069730352) (lf 1335443)) (node (lf 8412526040113556504708) (lf 7895909108658213191704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 1130504670667014152) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 1153011673687425032) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 900803493190197272) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 7895981168451274506268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040648847) (lf 792718756500865044) (lf 16040648847) (lf 16040648847)) (node (lf 1153052362330144976) (lf 114358739402766) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7896071241543333707806) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 828752501791981604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 17181229094) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846101) (lf 954846693550620696) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 9371909855430677545006) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 107762542116932) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326247) (lf 6789194542823244169252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 1044936275599753272) (lf 10000375941)) (node (lf 7046897703) (lf 9371720692151699734552) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852041) (lf 698136016963354636) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 8781442887394336833544) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 878307490923020316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015240155279) (lf 105563585773596) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399313) (lf 1130494776001740822) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 13422362691) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 9371729710346070769708) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 891803996086911014) (lf 778323) (lf 778323)) (node (lf 2105537) (lf 134152767569976) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 864777999537930270) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 8265105214304626065460) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 1130531063107223622) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 1044925280483475492) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 89620802043934) (lf 1153049061109858372) (lf 4765048839)) (node (lf 7181017131) (lf 116558433779736) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 936833944040112140) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718439) (lf 1153030365385375752) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671497359) (lf 878307491057238046) (lf 10671497359) (lf 10671497359)) (node (lf 106114751783085) (lf 9371909845535072895004) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610133) (lf 16845684774) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975162455) (lf 101165136543766) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136283269) (lf 954870336271843392) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 7896071249239915102252) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130504673351368752) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 13959364688) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873420) (lf 900815592649981998) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 7822320312737077985344) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 140754334580840) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 8781478932684030279718) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 828759094365454384) (lf 1106053)) (node (lf 1400995) (lf 1008916277358231624) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 698140414741495816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 9127526408) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187435657) (lf 711652308504789016) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 7084261378811794538524) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730827) (lf 1130533258372415502) (lf 16040730827) (lf 16040730827)) (node (lf 17248936113) (lf 1153011673955860492) (lf 17248936113) (lf 17248936113))) (node (node (lf 792713258540826760) (lf 900827139401121836) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638579221) (lf 7379508364282998194206) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 16846258284) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248886969) (lf 134151425392676) (lf 17248886969) (lf 17248886969))) (node (node (lf 7895918115861830975622) (lf 1144030866671910996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 139649654702126) (lf 4094009373) (lf 4094009373)) (node (lf 2089183) (lf 138001058037816) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 135255903092846) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3195253) (lf 1153035865627951152) (lf 872488965)) (node (lf 126455515504802) (lf 86871619387416) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729796874311) (lf 936833943771676680) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 7674593206973476683784) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 95667980976156) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071971074081079438) (lf 1130511268542185492) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1153052362061512880) (lf 17181032462) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 7748434236364146507923) (lf 878307492533633076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 90170356072484) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884026638398) (lf 114361021104176) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10330573028832560988168) (lf 774704907478728732) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341855) (lf 116560312827956) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 1062957274601717828) (lf 827459) (lf 827459)) (node (lf 3359023) (lf 9002803831672416895012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 7674737355146901635140) (lf 13221666949)) (node (lf 7046832165) (lf 7822203197156533583896) (lf 7046832165) (lf 7046832165)) (node (lf 128106595147973) (lf 10403020812) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693613) (lf 7231952413996934955016) (lf 7315693613) (lf 7315693613))) (node (node (lf 774704907278172292) (lf 963877533110681628) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 123155772080156) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1130511268676403222) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 9932832788) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 7822230229749414133804) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 137999850078246) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 114362363281476) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 1144001176435408926) (lf 1302683) (lf 1302683)) (node (lf 141300197728441) (lf 116561118134336) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 138002668650576) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 6789194543922755797030) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 94567664214060) (lf 1153035867104346182) (lf 13355786375)) (node (lf 11745452171) (lf 7379562404179991855128) (lf 11745452171) (lf 11745452171)) (node (lf 876619) (lf 1130533258238197772) (lf 876619) (lf 876619)) (node (lf 17114718383) (lf 1153035862943596552) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 954870333990141982) (lf 11745222795) (lf 11745222795)) (node (lf 12953460911) (lf 94568603549726) (lf 12953460911) (lf 12953460911)) (node (lf 12544308434414017740820) (lf 16845832248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880279) (lf 135249997512726) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230218758660702340) (lf 1144019869408149568) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056383) (lf 7896107278036934131756) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130512369932877872) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 134154378182736) (lf 3326217) (lf 3326217))) (node (node (lf 10551960965571011592206) (lf 864790094165835828) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130537662861443182) (lf 16443613413) (lf 16443613413)) (node (lf 3375445) (lf 8560172046994641551398) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 9002839867066505691184) (lf 1597573)) (node (lf 6778429477) (lf 1144031962760986710) (lf 6778429477) (lf 6778429477)) (node (lf 13490512007) (lf 16845438984) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 135249057988616) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 878300893584719896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884133) (lf 8264852999531353325596) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027382927) (lf 698140415546802196) (lf 14027382927) (lf 14027382927)) (node (lf 15906709681) (lf 7231952416195958210572) (lf 15906709681) (lf 15906709681))) (node (node (lf 936845489248256136) (lf 1008913530458210348) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638464533) (lf 105563719991326) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 16510050422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999036600) (lf 101166210285606) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 963857191810515078) (lf 702645114417414168) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 1130534360702631992) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 17181884534) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3211639) (lf 9003056039848619868208) (lf 1409392645)) (node (lf 3288653861) (lf 9371657641756916432920) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 1130531058946473992) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1153012773199069192) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652997285959254020) (lf 774708756574732316) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026049810447) (lf 8264925057125391384604) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 1130531059751780372) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 7674638246268285353998) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 963869282075574307) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 9371900839435329765406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 1130537657895387172) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445881521099733975230) (lf 130853695766576) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101715094462601) (lf 864776900026302492) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226783) (lf 7896071253637961613364) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130537660042870852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 8560118002699601379364) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1153030369411907652) (lf 1543577607)) (node (lf 3825606665) (lf 7084360455804573614104) (lf 3825606665) (lf 3825606665)) (node (lf 128106595147913) (lf 1130494775330652172) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 7305793433487435923464) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 25840603750407) (lf 878296495940796446) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959783715651726) (lf 7896071240443822080028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1098963531296833558) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 17181081620) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 105564659515436) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1130533259983028262) (lf 1810587) (lf 1810587)) (node (lf 3285391) (lf 135253084520516) (lf 3285391) (lf 3285391))) (node (node (lf 10478020865789331144716) (lf 864785696119324716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1153027620231151800) (lf 117661166649416) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 127553751547992) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 792724799788285990) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 1335440) (lf 1153049061244076102) (lf 11208417415)) (node (lf 26941055082509) (lf 9371810764144247308312) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436432453) (lf 140747891376140) (lf 5436432453) (lf 5436432453)) (node (lf 16040943791) (lf 82472767504396) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 1144001175226966046) (lf 11745353871) (lf 11745353871)) (node (lf 11879686289) (lf 7895981169550786134046) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 13288128539) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421719) (lf 6789149499130388987926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47830836387863) (lf 954873085252239432) (lf 47830836387863) (lf 47830836387863)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1044931880975925296) (lf 6510338135) (lf 6510338135)) (node (lf 3326223) (lf 15838576728) (lf 3326223) (lf 3326223))) (node (node (lf 855771350710796430) (lf 12886081600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111478853765) (lf 9371954901322555981888) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 6493884492663606050824) (lf 16443547813) (lf 16443547813)) (node (lf 3211609) (lf 8560226090190170095654) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p32283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c4417483f876212ee2c091228023183c32186f3107e211c42687c910361e3c2df8011030512de25b85630975210e2f684f10db120b6421882c8f87217c3e18364a3bb0ef43a583e0a3b704940d291d989da010c0a751d7835a13bc2a5441381161ddc3e487eb07d2104a8eac15f01ad43ae10a90ea8a2306ec04f450d8a1a156428851d38a461b628e8c049013d102e1f7840aa39f10548e6c0e30efa1f928e5c57903d547262b485630a5146c61bc82d88fb31f64426806f23611e264258788a38f15a429451c587de014c20451c38562199a8e0c333065a0e128dfc2cb223546f62e785d1006514862908572a377184420a51b9809e03428dbc6f50bb946d603191a6a3671f2442347dd909a206c2df45238a461f7241ec84b107945368a6808aa3631f8c8ab511787ce00f41fd41bd837a445a8d7c0f1023d46b63cb87a2a29b45343ec51ab807a14c28d4c6210ec5469e1f486150a32105a8d2c3c32347166c89451a18d761bca8cfd0ed0fc546763f4919d0c691d563aa87d6a33b2034413519ba27e208a298c3e70bda13ac1fd452f8a5e1584298519989ae14b28cbc6c30bfa17728cac4ed07f542c61f790b0a2bb013c01480ad22ba0e123bac80d0ee9464e314807708511df6421877ca323006c00b81948f1b005c0cb434990621e321a2c34906d20d128c7c1d30b020edc39a90a303f146362c8841b0a51462e2ba858b0b5d43ae04190eaa31306342ca852ca30f05842bc850aa1eb165c33a873a833b0f0487a4199833a008c0cc5185a30a461c78982591e99461e12e82651e11461670c8e0f04b638228c1cf9d1e360c9476f518184260144113517f875e160c896517d86a20d34535517b825a05c2266c4cd0e9a16ca8bcc8570f6b20d43da5177897612cc0598100845f180411744fb89f615ca067c0ab019d08161b683670b1e08128bac0f5006545ce0968196a26b159425a420383ae44d41015171825a05da8b7c0ab020145b62c88572a2d702ac069413583ae04d42b9423d842a18ac11e45b58aae156c25942038b32080a2d9c5b50aae16ca3e3c3650faa1f1a206c3ef0bfa10342bc850507a545a615382af04e6034287bc3bf21ed07be0ea81eea2cf163c2d75165815603428b1c4d90d99458641b87e2a2bf209441bc84d106d45761968170a2b7085c13980328fc303ac08f47558eaa1f8420a5159804a17728abc619082b0fa420a515587d201bc20b4839906220e28a9c05702e5454610a86270bb9453e313807504714536426876ea2971f84425876ca29309c416c51479b420c7c662514590aa1fe642487f88d8f177439286c70ae521461d683ca8ecf21443b391439022168a8a0c38d079910461f48410a27f212c3f0513da27a44fc792823f1e2544fe12b824b1e0944f67838f3b048a3c7289dc07100ee12d2362c7250d8944e62c685ae8d8b1b142b9513784e202c40805135825a05ca06cc59b07861d0206ac0d500320362896d12d0b4520061d68800a2670e64898c6590e5544be2d2912d879e44ae40a88170fa144a60eb820287cb15042d041e183a2168c27781e082f711ec39385970cf61d041b9864c82eb05d400d817a87c7084c02585ff066e08b2051c3e506ce0f8a050c0a3002e0282893c07301411d6602b84068eaf00543ac8756a24b1c8c37a873f0ac21b32891c5a522431cdc88fc85d101d1e4e4248792a1c3002c00090e0a23b0f043a147878be610123b9d1070ee51d8e10a823a89ff1d8c3c344f989f213fc2b9511b842a188411c42d181620b4408051198dca1c72400c38f079d1d7e3af88010a95445e096819a8e871c8c3a15115842a08d2889c3ef081944461f7821300b200ca887c5f90809326e2fc840c8f0721343c14829909620a2291c7631075126e24a849b0a4615ca64ccc9b193215ca886c60100b210223d5c84d0f55442e289854aa21313b454040b583b602d2162c2c9058a0e12870c54b21c20fea883c831100143ee24f849d05bd1dae3d485a50ed620623d0d0fb0f414416315823aa207085411e413382660652880c12d03291e762bb879ca1ff03fc16f50fd874e07b287dc85f101d43e60b58159006505960aa8165006507b62bc81eca1ef16640eb80ff040943d639185970d0e1d02879c2150c5a08f2878c3a107c143960ea90e4a1df1f6c3c2c8310f0943b642687d8a1d718b411d47fb90be1fea874c7971021439e8548810a1cb0e840f750e38a9643863ec884d0ffd1cf6391873ca1bf1f644268824a1bb0ec41da8b98a1b71f044248854a1b309c416d50d78ed2216286ac0b70c9e4332869c355213d434626d8032a19f085c10c8384a19b09c415550cb86d60b6a864c2451e31431e85c83cca18b1f343cbc8530f2d430e85c83ca826b04d410150c187e60fd42b950bf82721b3c28550bd84e20e8c1c250bb83a2078285cd0a90f9942de1d2815f07a542d60f781eb074a05da859c167039942c62fe840a8fa71dac3e947b790be1eda857c12d006542b60eb8204a157135c28550a990a62142853c7cb214b217c3d050a390c61e9e40b87a690bb217c42e50a1816e0aaa84fc39d07b542761d182a6a137217442f87ca8f3b0e9c0f747698ed21e720f6c1d502c207b21e9c1d503d90f461e9835f07a142660e8838d03c1425e0e98583075e07e284ac64d06fe15ca849c47b0965) (ReplayFast.packedGroup 6 0x3a062f683fa846708cc15c8f06801b00349178f0c904300349179220830b2f7c0bf8b20801b3a9c89e8f051042211474a920d014248ec0878f0d247a01948ab87e50fce1df41a492372162038400680a71d020612858ce951e1e455c3f388070fc63f2c1f4882102fe3a0c920848900923c2c8588f171e361c348d08f18a47b2a0c28d8f10a4772084775520d908a3c3c03b809f009a011c9064fb99f6614747dc520da41a3a0a3adc75b01c548ae02692429f97183430c8fcaa40301dc04f4e959e1e48ac9004845a49e492442288212476023474a8621220619e425b4e959d2a208442292492476043c927925103823c347758f110a36480c91e8c010e2a3b3c2778f16a4a33c1478482471e0d493e927924923fa12da927d249108a3a54410923b021e44f2926c0af01a1492e1868136a49301dc41a88311d2a49240878f131e0a092c783524980ee453e023809c908b3c3c422914ea48f01d404e5233842a00ca422d2331d2a011c7878845248717cc204523da43e1c5428552339e1e48ae03b8831245545768ae8fbf1f46092c7d74e959d063c3c74a920d89123c2a8a7c85f00ee20c478584431e251d6e3be875a8eab182c3aa42cd859a453a74acea7246648349178821096e1a4c08e923a9d033a0428d8e94a46748cc91e81c1248549162c78200a4874834410923b011a047425b9243212a3c12921cf0d07d2455c3f1924180ce08347678e831dd6049401f80a70ead48f6919920d246e01d491e923fa16a047291ec8212477285491ccf0d1e22146c77552379e0a48d6784824f1e2542c628290b0a46701dc21485c1009a1022918c7131e3548be03b8830a41b483403b92011e1d4836906804d023a0272916c59b040d4836906883124431a4c25b520da4563c3a50bc5990401208650b922d00e64884418920d00920134410522d80e64884418920d009a217c7874a1780e6483400d819a9043024c50a9203243e20842848a17142614d47885221a41a006c039819b00e606fc9108f08a4471894214520da44601cc9068f08a4573c4c2268f10a4531c84361871ea44701cc9108831096e1a3c78d52219e26488c25b9221212a098478352278bf21022912c03f0ead488e41a8f132443093c782521f8ac215a425a5213896a0fcc903c47d0065457e8af86d8a4033c4421a8f0ca32f030401951958b1e42b27e4c57703d521164228fc9086e3f3a8aed15d1f6a091c7d3515d849e09847d050b5896e42561668fc38c4e440a42fc85f1f9210b47e2485f888210d47e148538e9e028a426c599078642b2425c7850029212638880a2908f20b43334845889a10d47e548358c5a10a2418c61f0851208689c858d2401207e1f78846903b076c8ae423580fe08d240bc1d5216920563939094901b011c909480b80e2481a404c3ef232d07ee0e981fa8443082c11041e383a2078a0efc1d103bd07e60e981f883ef074c0fb4233841a08ca20bc3e9082d10661f484188fab111c8ca47a98faa1ea23cfc7d50f3d1f1640b87c48fe3205c40a47c9902e1fc23ddc7c90f751d963e487648eff1f243bf47778f921dda3dec80d0f791d8640687608fd320343f447ef906a1fba3d8c8350f611f0642487c08f7f214c3df436590a60d923f9c85f0fe51d76418875c900f20c442247b9909a1ee23bcc84d0ef11d4e42587528b7f20842df4805903e16fa401c81d0b7d155640585548feb201c2aa47f3900615523e2c8090aa91efe402855489ab1fd426a47bd8fe613521b2c7c506c90c2e3de830a8f731ee418547bb8f7e0c2a3aec7bb061500563ae80148eb71d6c00a47538ea600523b0c76100291d963b28014a39707548e551bb80d246ea8b3c57722cd464e1f89192a36b10f48da422f842608ba8a7c215229d458e3929162a1eb1c8c87a515780de455a3acc3ef0eb1443e1f7910e99370fbc64d478787de1e1a90ec07f0ec50b4603d82d08f3b07543ce413783b204da366c7250d9909ee10b827a8e771c8c39d473f8e461cfa3a0c7230e8108de10a823683d307540f441eb83aa07aa0f8c1d503e108b6109822c8453084c114422b842608aa203c3ef080d1936393864c88530fc4214431384320c4a271c3f509c5089e10982268403075c100420783ae081a0ffc1d703fd486e1cd872888130fbc204440587de101290cc07f220947862cb91e0905718a4415521780fe46a28dfc07b237d036639180d8a1e7020c879510d87de443211cc0330b9e08e211ac215033203b411a5215830e00ca909c10f013148460728032a41f01cc906c1bf013d449e0df9126855f01d410a82cb04710aa6154836b055d482e2ad84b8a41319e43595207821202628cac043232948160268468a407155c900c55b096947fe2fc91c4a3fb01d411dc2150c4e08ea8fdc07522091ebe3e487aea3f30404181916f01621a8c15651f78c8a424a88ec593223946ce379878fa3661e3a8fac075013d47ce4138634a3e31d5c3f151ef8ad214ca8f6c2150c5608da882c215220946561f385e52329479686283c88a030fa48f244fb8a0213ea1fdc3e707f547ae03f823ca3d3182c20a51e781ee00ca8f2c51b082d478e0578572a3c31a1c88e51df824a06940c151d183824742290c5250a41448e256857290570fc404085270851206e32186670b7e20ac426881a908f015c204482f908a)) (q (ReplayFast.packedGroup 6 0x4d4e2b485630a594d460fd934f8f42168a9a6c85d214a0edc98f81fb0cc2036c25e51ef8b2247bc25e534b89ae164420d918d0a564d26375934782fa463a9a2c5810b062cca9a1d0631ce610cc839534181d6109425b533f8cbe1aca99ec0b701b60472998c42500654bde0af83448aa7155c2ad92f689e70e2c174933088ff154c23f84f285c31bec2c9873e85bb0b841b982dca67716440c4852ca67305848e5531b874a4c6a99bc0f10cf20be416f53358e8a1bec87a53338df64782998c26b05154cae33b932aa65f0584284532d8fa61552995c3c10e81426e84d8734a653137c09b532780920272984c35b26114c961ce835507bd4c8e03d9114a64343ac25b44f589ea215298fc3b70b121cda98ec47d01694c6e0af81e8a63317ec11552bd82724af2982c3b926094c5e1cb81df0dae1e7c42d9302825f1b2409753158f861ecc144531386ae0f7a988c5fb04514c3e1808852a61b15d42c5530b8e920672984c3a107bd4c1e1dc82f707c14c1617a90d2a607196439653018aee16ba97fc4cb023d4bf61e592fb8f9a4be68549132a5ef132c33c80f1097113d63fc84f4a5cb11f497252f58cba196c2ee52f38d9e486a978c3b10e694bbe1a68850a5db1d3426385b2a55b1d3c95652eb872a1b5c39451dd85fa4772964c3a7019607a40a8815d252a156c046803322b64b2408480b4a5d319d435a52e781924b9a343c27105e203c434383c105bd4b9e0618032a5cb039c05a52e38f8a2162970d0c30e514b7e1e592dda1721caa3e4c7c9091d4b6e3a692b2a5b3059c2854329872a0ca439452d78bfa102296ac627046d4b4e33b83c105b601ec16f52d18fba1f8a2d7c58d098e16ba967c85d0e6d4b3626d8136a597090c7f052c9819607a415582a502ba4b1e2fd822ca58b0e6c327872aa5370e7c177929aa587135c29552c18996048295fc4230bb94af63678342a577032c0f452b985fa4ade3a792b586b6028a959c4c90b654ac60b38342a55f01ec01952ad86ae028a8bcd17905114aae1da83b716114aa61db8735254f428c0fd50db827e42ea194d0db06514a961a392a386f20a9a950c16d07a54a7e8868506a53b1f14431529b87720f823a8c75125310c6e18d828c8b17162c2d841df872202f40a481dea53315d42d852978c4208da0d9c79103651f263e48858a52b032c0f747918f2e1e42949c057244d4a4602a8226a51f17d4114528d8452089c2e0801722054a2e2bb81eea1c706bc276804321c60fea944c5f5250f012c115522f88be48ba942c5f3103d42be03c90ae825f04bc1894e8189e23a0216bc07b05ad4a0e01c844924a14a06028822aa4ff17fc114526f8c0249ba936c05524d949f6028811a8677015419d8227074e45ea93dc0550bfe0cf411652798c0249de02c9112a4eb1f341e6427b8c9609ea939c12d066a05da938c337045949be02c840aa4c717cc93151238952448a936c5f524d70cd4116526990b61cb23d7c7af0ed9499e14c87630b8208b4932c32b058a445214cc2990662089a931c457081149861478384a4bf18440318037082a452c045525d8bfe08b292dc5570a5949661d190cca4af062409b525580ea46a2929c5f5045545b626b916ca4a313b41fd524f80e60262924c6e50a1949060dd8098882f146c21a8416a47f1804116523d86e60aaa91dc04d08c6027291cc601045548de14d822aa46b0694918c5010a361d7e3af87e6a3e30494053803f23e1489603981bf013147c61f491f10a0148860258226a423013404e520d80860f9c092884b23b5477e03a8098a39b164429451a180ee117c04e5173809a119404e50df8696071a7e1c12d242245ca16bc2d71f8542d627086c9026d140603685009d4f1aec29886f3100e1f6a001c0031d4d42c62d187bf10213f2e03491bb057a4732786c2790bb93bae2b08569097115362b385710969141615e8666869301d485a400d8a0a444a001c349081e000c03a800d0a9a0fdc8d484688a9b15340068f0b08ca3c4a2a6c34900d20034215860b082a44fc411854d001a10ac30586350bc648c478b4e95881e12da2a6c54d04c23c222a6c60b00d2105489f8823108a3c5478386a31e3502b632580ad04f50d2600190eb1e19065e86f863481c30eec1f040039d4e3c140708197001a10ac1a484651e0e3c2c788806922ae0ae43f2877d01c6000c3f190ed0a62091c78487151e2d0d261a4824b1e250d260708f06832f00340cb80e1227907ce1258fce81c303843548f1a832f117c78640e19e223a9c782854d1f9648d4006842b06920384006842b1e1a48e48ab8f1b0fce201c38687131e32468478b40e180e6203478683e922ae1f8c3f2877d00ce083474180a701c207cc0cb9173024648947674349801a06fc0e0834899cf178c31a434980ce10ac7868ecf24723bac8ab87e70692477a422c5e10c6915367828ea7246a3c4403b8f0f108a15344068e9486730ce4283454d801a06fc0e08f1300ce08340d083e708563c3c85880b71dd6339c76780430faa13b409287d70fb61d4c3c2910701521532858cf0f1d2b12247414845801a1164785454da3b605342a6854b0726078c2cf85170fe61e52410c1ab0a3a29c23d7d13f22ad00360068075108a028404f8047106a48fa119c15b026d00367538f05001a3a5441091570fd61ebc30c80690465) (ReplayFast.packedGroup 6 0x94013861b1aa5053e425814e9b4f1bec2944c599b4e316421884471b91369e6d38db3087636ba62ccc591b9937762e38dd98b9200ca618c5f9009a118c204450f98623774025850f1bb233c26eec50f19e2092c40a876319d931662178dde8a1f34446ee823b8a1e08ec62c4dd984ae33a26b8c03307e212d262cd1cf1862143c10a8cf103b2076c62c8dd91ae20fc4019804b04ae3c3a62ccc310a1e08542b881d90ace076c62c804b26d931666788c310a1e473c10a91bd18b212246d982571a654db6019923387e212ca62cd37518b1473e8d4850e9a0b33a41298cf48a1f33c42878d0526e21a6c69251bd83b2076c1f7804d006537964e080bd13c135e62eb865e9a0b341462b81db03b244442448cfa98bb012c9bc4c318a1e33c46bc8de5186231743448d7098bb31c461e8dd903b2076c2448db322223102618d0eb186130de387852c986331746f28c37181a33c40ec81db26e644442448c309aa717c41bd856d0c8a177438a870f0d9931766f28cf103b2076c124937318ba354c88884891a953f2e10980329be3097c6cc4de59af234446eec69d0a1d376e276875e9b6f15c42b384bc9b233a048d58cba9b07095412f8d2e9af333c41318c1c9ae315c42b384b29abb029c7e54c9980d2473a643c05722f531fe0ec81d500aa05ca63cc2451a5531be262812098cb0fbc1f8846e98a7067c8758528916707642af856d03b635c419c8caf0a1213b40d288b7116600ca19cc1d903aa157c2b68173067205c2627c06300c235d48758d42920b099412e8d6d24d634aa40ac1d903b646f22e5c5cb0cbd143e6788d1506da0dfc1558905102a3074287804d189d143e606804d0096012464c8c5904ae31c4287871118fd143e6298c5918d20db42af837b0ada31ec1a3850f18f1205662b8905102a098c2468db300b2310612a8d38902b2054043937303b2076c8888249091a352a40ac8150c361d8a4f2c6dd06852056482801d003e0db41bf82ab0ae2159c1ba855f0ada205462082db13ca0954131825f18de0dec2b68c5918e231942fa8621220a3572637c55f0ae224142b3856d102a0dfc1ba8c4105b6279412a826304be321c00e801f06da0aac637848d1b6531be637848d1b2131be310837b0ada441463785f51abb17749b486cc990f007400f837b0ada016469c8d5d1a5d27961bf837518820b6c2af85670ae215b440a8905003a007c1bd89e5190e0fdc635825704a630f46168d5d8c4217cc88285dd1a771c543664c8793ca30342468c3093cb0dfc1ba8c4105be03c4482804b193201341b6837f05560dd462082db0ace15b46438c6b04ae36cc8fd92171b8233546d7852d0a3a2792643c37f120a012c64c804906da0aac643848d18b1321e1b6855f06f615b412b8253091a31c46298c650e2a31ec285834718f313c41928b5698d731ac02c804d184131ae618804b1a6531066208c6b18f230849b982632206188469c4c7998d631049b9825504ae440c3108c3c98eb160c9a84c6b98ae2414620804d18d631be2468d3298d7013412b823f091a36cc88d8d4a9883076c0ec9111120a012c6208c0d04923174881862104c631c2620c48d186209246a591030c42098c6d9490586da0dfc15593791bca0db41bf82ab03b20dd40ed8d79120a0b7c16d821500660fbc6208c6f18ea31ac63886a718fd31d61f78c4f891a33ea620cc9907de31d469d8db7091221e46ed810b04aa3102482cc9903b2076c4828c4f18f237c415d8d5d0473085411c4c79920a15c40ec856703b6122c6438c791bba12cc15d83f12466354a643c57103b2159c0ed8c87042a00cc6b0c3f1097931e60ed81d709960402627c90503b2076c0eb8c7518f20aec15e8c5d189e0854080803307de132c6374c9999324dbc63a4c9984fe0a0c69d4c87990e0af415c8d60990f15c42b3855f0ada321c15d8c989af3360c6bc8c609bcb37946c18c6126da35e669581d903b6122c2468d791ae20fbc01982150b92350c204846326f7090c614536d86da0dfc15593789bcb0db41bf82ab26da37949be937926e21a449bd537983b2076c9bc537d98ba08fc1258c5924a631c29bdc1d903b631bc24591111aa608fc78753798456084c2e380329b570ebc1e64c6f98de122c2438c6898df31bc2468daaa6ef4dc42329373a6e608fc12a8c24a6e734a41248c20a6e34dc412b824b1a514dc669c823f1ab14db61b6837f055637940ec81db1aba4dc4019821326d94dc61b6837f055637946ae936b26db08fc69d4de583b2076c10a80330b8e4db463a8de5045634ea6f2c3ef1b6e12246ed82570d2237929b6d36d26e24dcc9bac25718e14dce1f7937118d2121c3488c6ea6e30fbc246848b1b56095c3488db2a6db171c1f79371091a08ac6994c6b86da0dfc1558c750c6231843598c6b26d94dc61158c58a6db31841258c5c920b07640ed8905120600ca635c1d903b6085401983ef18d24db4635936f850231629b6c21503b2076c1318c0d009600cc9b5c5c7045531ae1f88c6b0862130c48b475f8a321d7c8d35369866e08a29b3c0bd03c54d964f8854113dd4d8e1fa83f10a554d862fc85f70a0d4d7e863872a816715e405980ab0ae60dbc0f7524982de49229aec191032600ca9adc58103a21efa13bc27705bd4d662bf858117f94d5e2ca818d04014d562ca818d2251))) (q (q (ReplayFast.packedGroup 6 0xfea304c073025a06ec0cd45bb99f6342c2178d00882b009c8ac41cf835a442201bc037134e05044dd40378292050c4cf4035a1ce1caa001cd15006a000c63c936d039e01ac2878083000631e40e7806b0a1e4db403d8036839f073c6bf825d1a55073e1318c40806f31e42b88567097a1914001837b0ada4db431381cf243a105413182551b9a324c66d8d3907d2018c2fd806b0a1e31c40138017006e029c8a8822d066a0cdc65e86cd034604948f682b101c61dec3be87570fca1dc42dd9385011636cc2f8c42b221910560018c8519a235d46bf8c4f04ba182c69584150bf601ac3f5850f18c21ddc00b8037011624140d18cae839f073c13282631ad9073e6f88d7e80071a240e7806b0a1e000c60e85f10c1201ec0418db68be31c3c2f8477386b206622f8c5f10006307431086090e2e35a22f8c1cf00d6143c0018c1d0be21c5c4258d6906fe0dd403d82df046d17c62f881cf00d6143c00b822d004e000c60e821306fe0dd41bd856d0c1201ec11b82df0c8a177436e86cc8c1318246a98d428c1309241268d6c80d7014403541cf800618246148c210006094c0e78c2c8c1318246958d830e2e3502304c25904aa35b438b8d8c83eb4dcc6a1937b1a5500d668a869f0069073e38b8c4a807701646a540359a2a000c0ec81d70076086c2fd8d4b053a015400b803504520c540e781f518d630f461c8c130bca111c92884ed0fb61e1488391db182e06540cf81a1221507d6688825119d9073e68a803b0bf60a74114831511664da46a5805900aa143401a801700a2086c17280030ace15b461b8815220a14b44218609039e324c6488c81193a322c9bc81f52355182666d8cd5193e33646718cdf0bca4a0c27686bb23a5073e02e81cf1bbe36bc65d8de326f2068c8a68d90839f073c28e8deb1b82331c2f2928303eb43bc8ed41cf839e07540eb8609041e084448d88d511f20e5c0fa93148c131824663877318f918264c58cbd198632d49bc86091d4d262e3b98c7118f631a49bc91ab0d76148a3b9c1a900ba029c9068db31b7a4de48eb87730115210e2b3856d0a5a00d46358c391826303460b8c11188e0f9c8ed84ed024a029c032851d0f02262c3a9403b807631e240acdc900f6205201dc003108630dc6538c251bbe314c0418dcd0a3610f469c803b0352017c2094c538006210c61b8ca7184a34e401d8ddf0352017c2b3856d220a37ac2968c530eda022c215843d106a3732629d13f236a43ac6e64c3783b2159c2b681d700fe48646294815821a2052612c25d19d122ce0018c25186e22cc6524c37985a30dc61e4c258006352c3528c25002e425462e4c2598b230f4612824f185931762b385711b9212e2421cc8918ba30f2291c5231085329e66d825d199931e60018c1c98b3316463c4ca59b32097469748b384ca22ca644cc891ab2090c69c4c8984a209746944c799b3209446a34c5d984a09146104c5984ca09346ac4c3784b6099461048b3987a096469c481583b6075c165810080d717ec150822a8007205434f806b19da01d40018cf10a1e3174682406b800633d4123824100d520560018cf51a22096c130806b99d2016c67840038ace15b400181a1038206fc459806b042a44148de852d2352205441a8c59199634046858ca519f6347c0368dda902b025440a876280d7000c0df85670ada01ac63c8c37245d01ae63c88b31912329c0358002994f040c084850e80d71c3c0df81c1034245cc6658ced1a02342c6528cfb1a3e01ac2178dda991315c42b38c790d3a12d2459c07100ea01dc4598c79a6de08ec02d8ce89167159c2b888b298bb0a8462e48b3909612f22a6c1090969000e00181d903ae332c039819480b7012c6a540038006011c62b40038006016c4068c56867307640ed8ddc80b701dc001880b00b6153211dcced048a3442001c05b1a66329c644805b02fa159c2b6809f013208ec0818d3518f2117c29583391956000c11f88b31af534d62b881d90ace076c10a8d70994f322402d8d33013e46f410a8ca69a6715c42b3913a98f34dc463c4ca788ca4ddc63ccd7f18f2350a644c05b0ae2159c2fd8d4b04560a8489d850e80b7016c08881150a1e01d434e936e80b730c40be85670abe15b405080990856119c22e805b00e201d429583390a1232ac65385fb1a9608ac1508c891b6632f46e693891bbd3226106860d049632246308d7b1aea47c46574ca78ada157c284856702fa14ac6538d331a6a4e2469b82451bbd34d66e682451a6934ce69982451b65329e65e8245194d352e14e9318995715b42af85090ace05f42958d551a9e352c65593898a3613b40d28a86a4e317fc93853878d2612f29c2c4330829453e088914e9b930b2c03d90951b914e0e938822d27030cd428551cf8b1207ea6e4c5710ace43cc2594c5798ae1a8c6924c5798ae473c6e4537f87361caa6b4cd8d049235a29bed0a707993726287807d0ae2159c259850f00f601c460e869d26d932166bf843f1ae9315e8e78dc90d4a1a7462b850f26fa30746428d10a6fb30c403b8c58990b114c1318d7a98af0dfc1ba82df19e2321462b8d191a22092c6ae8ced21e634029bcc44b08a636ba9bac7b50f9d37268e78dc8a6df33c4688824b19d94db69b68d4304c635629b6c24904a235fa8e7c68b1a4937262b885670971354e12f8d469097) (ReplayFast.packedGroup 6 0x38967128fb52596392a712ce2504a209747d053e3871a4f860a090baa7bf091478f53dd8d0a1d8c16c53c187460cac9e04e259c4a091471853dba22649e402982a4a7330e8c1119398a7b3007c0188172a7af158c9eac0c501694f4e12f826304923fb23d2c2471c6906de0db87a4a7a31b9488953cf883a12da9e6c35705fa214a9e5c4dd0dee1b7484a53c9a5ea4f1e6f885dca1470edc2c490a3263d4f162ae8cf4a78710c473441b78f2606da9e0c29507094efe1d18169019a07a29dec09927724eee02481e89d573c7475582c11e7d4ee60238098a76f4ed46178261187d3b062ab855b09793af690384bc9c0b38147608ebca76b30ac6b782651b013b061328ec0a76735bc6a2824d18554ec689b916f05554ebe20d859109654eb61328f3a9bbf16446ef53ab80e202649d4c0190201493e8c8924ea74f138c2b948d58b2e262c46a8740a74b33bc67b824f1a254e8e9d18259049a3c129d1ce0b048238229d0d3a1049e093470c53a19e4a099470541b3873606cc85d539f827207229cecff31c7e09647d647eb8b3244a43f590aca73701cc0cd5399808e0a929cbc079226d1cf68f6873ca72b01d43b1539385e64e4613890fe99bf197466f50ff877e43fa6a1c5791a854e3e96a937aa71b122c395538b89ae31629c4d21f0a554e168f690f3222a01fc297537ba1e64c8c25b53798e8a4b229bbc379068d4dce1c787288e8719d43a150ff8cf243fa9b8c6eb18e14db61b8830d26d345d4856535f82fa19ca99dc18d038d4c562c88082a6071b940b38344a5b3188c3814843a43a210c1a252d38c8211c23f5c18722e9036606c86690fd509e613c8df09bbf377c29552cd883611aa8f0c2f304e24782964c67523e14abe0298508a3c319e496983c1255e478295ec07100f20712957d10521b14aa66a08864a543106c25b5295831e108429750a3a14607e2941c7cd079d498610c8deaa4bf435c45952518e4e09d41c25239874608943718340a46f198425c52338cc21aca916c6410e3948560c59214a45701c404e521d844a1b8c1a2520d830e4b328bac0fb22e947c62cb8740a3cf135c8c351db81fa479a8dbc39b236e42ea8ebc63f01f31b8c38e40f381f203ca8e9c22302c60d128dec21b067d3ab675693231e3d46de86b921aa3571ed43cd5195844645928acd16f002e45aa8a6c35314e544ee15686a3054915c62bd857283b7076c2b884b30972107c08051258fa6200288ec15702d200ca885d0c5079d442603f91029b830de41b5837f1b8143be1bc836b068103ce0798032a1cf054c0194d6187e6358286dcddb06f20dac78650a794e62fa40bf8b26a12b0c3c36645238a4632ba786c341068601541154ea7861e1b748924e818df644726f8c47b0c9937ae18680329bc719043574ddf8ad212ca6eec051068d376e16d8daf05bd373674682451d0937267b88f0f048a3c826ccc3d31b3207ba6e0d0cf1e1a0e126dec3af164d36de02892529b6701ec8824daf80f61d8a6ccc04f01a536461d281ef07a6013c8b54d8d8c821d1435b4d838e8a304a6bfc30f070935ee1f783f108d11b9e1fe86e70c05341668283469aeb0fcc9194d71844a0aa26b6d0a7079135a61d1832b24c1356602991129aab00a40cd4d5380ea44526a7c32b0709351e2cd83c30e85350e0b681f08d071a0c2ee4c7d8af231f20cec745033935063e983cc9a730ebc0fd4d37a1521caa279c7b509e534d60be81c69a67014491b4ca5874a3292697c1670a1934ae04080329a53324c115804b08e534561a983d09a0b0de41564d018cd619c42ee4cf5874a0f4a671c5910971337e1d182f3044a09c41534673883614ba336c66d0ce617722d6cc53259116362c685ac8ee3114c3b841cf8892073a059c1d50165336e1c7935e99b317f42024c598af2316217dc3bb05f53356303884499a3018c9c24ccd89be4cea665c4d7265d331e2c492a899870e4c86d44178872497a036c06d082d32f602192508f7b0fb43de44d587da1352185c21106151eee10887ba8ebb08443ae47b984221ee265dc39726cd31c62c48c709317165c4c5475780ee1d5a65ac449235532be0218e8099570e649814ca7874e4a52652c5792541327e1dd91948c23184415e86430ccd32761d081ec801b17f40064c9380b248e241ac4652455020e0418834845f01641174c8b876e429442e8c8a99230eec9aa4c8b8b1231c40fc86eb02fa14b2644d1e526cd32161e690c526cd320688691ff054931f61e981ef015643e263dc16b03e131e62c4884f10b6429442e87d303f64c7c15e880098e30edc39a4c6b87361e5c85490bb257a486a634c14118c30e6c85d4c5d8b02168a62cc16d0dca142a629c0cb2635313e2bf85a2989719dc623c74501b116b626384b90ab616b20a7c0a7007e053a620c58702fe07e261ec0ef02310bee17d83e09873166461bc0ef215930b62d18c29a23e1cd2612c59b07861cfa610c5570ac2305e37292d8982719d406c4c1185b60b7c05592ae981b0e8c951834093171a0437c873a92370ef45ea49058df61c6a47cc6fb0e7508f603d823c91ab19ec2ee48b38736078a425c3c10cee1cf2421c6dd0bb9205637c91b68fd70f0c2cd80d90e7e19bc8db477d82ae456a3bdc3c324591dc62f2819723551d5e22e914e801b015c00645ef88be48aa022c0450bde)) (q (ReplayFast.packedGroup 6 0x530aa80ca0b05d627baa7fc5971a8e0f0c4159128a98f27b47f04f819e72385c7ac8f231ede3e04a63844505762c22a7ec189038d53ee0e681cb02a6067aa7cc37106ce509aa7bd04f1cb609447f54dd99bb2444a873c04f21cd53d63cb8cbaa9e741c4841843f1ce153c67be8e1704a23c8a688cd1119da094460e54ef85d63892952c3a32549471e8e384b2a9db007406b4d599efa182c7b245d38bf23562271c65f0ba6138aa75c04921ce027aa61cf1d1e0e090c70654aba956530aa74c3a305520a9c138916ea9cf01dca72c04b0139538e7bf8f6f09163a2a9a7c583269e07e2a70c04b2455353e1988d4e9f7f47e41d183028a473b5c7c185231eb13e9e0e28335039538ae649948308e5388e7158fbf1f4e091412e8e229f7f38ac132824f1c453e9e71382511f4538ae7158fa7048209647114fa79fda090c72e4e2b9f7e3e9c1268e2aa9bf058c0a991749f9f3f3ca6f824504ba38e2a6fce2904a23e927e7cfcf1cf2090c8024d058746014c02b8d04a97f52fc4e748219e863bb44108f309fc3537c7eb8fe104ca38c2a6fd4df1c96093c72054df84a2093480c45cd8852173427153a98bba507c9d454dda97627fa9bbd16905520a9c0279376a9b712a436354d9831a14aaa6bce8b1ede12247ac54bba6a252eaa6ac4690bf2197aa53c2411e0d27b6a5389eca9a7443419b850ca9a30e940ea8deba19e37ac1c254cf857a0ae479454a38fe216924f6d4a313d95336a5383d0a99701e403881c8a7f70e3c9fd9372a99335fc9e454c798ea4d441d98b8ca98b272417589cea9872c1c1738af8a9830ba49b254bf938e0ba44e44c9b993611caa5ec583075e1e862d287a103f552ee17689c6a973385c79c82631ef952de3d381faa96b2d242a38a40a9674df40fd54b1876631d246fd13311bd52be26580cb024152b62ac8136a9570bac1768af2a6a3160c1d79350a95315a425e54a785d60bb44ec54a58a86284aa06c527281a4d726aac0211aa9528e17389dea94344cc523549f8af2329aa4ec0ef26ad05e6011801702f150c636d9430a93732ec8629414a9330ec41d78b42a92f03bc426549585560154963549382ca0732a48c34b014551961cd8797215222cc39580b728c930de2cc83bb186d523e8c0929103d151fe0b081f0999715e466553a9a8ce51fc2ee409b80e24ea404d5401a9025002a46c35d1e61522e2bc8508a9130334a43c15d03d1521612e8e0ca907012c04c54818052008c080547f882a00b408044a5895e129423446c98d920c4a0e1d1151aa601fc0e14a9f83a2074c54f547d8ab2463285cd0b910a14ac637292b0a8f70dc49404c7b8af20e9c0668c7aa8af04fca2b5479843a3c1a744ce8923023c22399c2c11fc9185e2c88c8a8c27184c30b8732a8ef51cc3744085884a0212a3ac38f0e5551ce37b84dd0a5151c63678718a8df1bdc37e92f4a8db15e48b652cba2ea4b2c01946c78c521b1aa35c3b717d903861d080e0a8d31b143744135826a4da2a1fd43f2175519e01580250201519632782a88d971b2c26f8312a417155c90552a987624aa2270c4e10d99518ea298736a8c3181c3b8545f8e4a0c441c2545d8dae050c194545b883611c2a2cc6b9094a1ac2a2bc14315d5435ea1d90d725d5514e1cd9452a8ab0d3c3c88cc2a8a72184432945184f63502605c3b117d90b8e852885d239e4c7c06d82e28b0f161c60542e38cc20b8aa21c61f0bb90b4e1b390ac84f70e6ca21414585a609ea09ec13d028a1d92a27c2a5289b17eca22544b84e24334a24c2a700a2511e2fa822ca88b012c11654438f2e42a485d94418646486aa1fc325243550f63708720a8770e4c0a490baa1ab0e6c3cb90a921a950e60248170a1ab22cc86a872aa47f1e5c85d47c180b248fa193c7990f820c9aa1bc2f707720f72a1acbb9069a2f6aa19c01b00460262a18c6e10bb949a61cd9269116550be015801d01a14f7e9ef8f4ca85b0fd41f78506a3570144027833e8d0746ac3e5428987160a2233ec67d0d0550ae010801701a550a62c483b703f1491e0239246a39f0edc8e75427a832012c19f514da29a2f6aa12c3b905ee0f6aa11c41b271316449c454218cc2036c16e5321a6420b726eec04f1bb94aa69548736a83f085c10a82daa83b137c0ca541b88f645b2953d31f076e16249535419867e503c11553dd9d0a01fc16c4d7f8e4a35fa746c04f00a20d12742d3dd05bd387670c8e0b048a38226fdce851d1a09446fd4e039c06382c1608e1c84f702c413d541789be15ca9b4c59921824da2a0ac38b079d504e109821906814afe25c84b708f64afaa08d16b03d14a06a079281067d20864108f38a81f0cfc2ff83428a671bac299540d88fa12f29b6c59926d9502e1d28169068a01440f454098102066aa03d31d006550161a085fb1e1946ae42e8c70851746ac145540387620f3aa00c07903294ffe0ad8342a7cf0ef49f3428784d60a1a992c3bd0e964c929fec6410e414fee85c83cea7f342e490d53f7877642b29fac6e30dba340284fc3bb213d4fce8d58286a7e3096c7f052698f3e49a29f7c3b3076a2d0a9f6c4c325a54fae35290929c4738cc711825b1c753ab69d08f4d1d5a094470753e98ad6157428453e78e964b229f2d3a11c1e3c7c1288f4c8f2343141e641b98f2206e28b7d16f002e4592965c18b142d) (q (ReplayFast.packedGroup 6 0x7de3a781f704061aa41ac8570840707dc1ac874f01b61d1410184bf09461a9c24f8499110a4c66aa7950f275922161ac953a90f30e3ca01420383ee080c34d8359039a058c98c91848407033c0fb83592a6a1d3c06d87450d661c44aa681cb039a4c6c09681632a7227b407f82031116476c44282ed10f1222e4438541111555667b88f2104a23852456cf371c1a3cfc7a18f411e723cc479e844f0c1e17a435d81b10c8622bc54088ad100614d4aabc8070de5555650085470a8226baaa9cf371c1a3cec2288a00aaa31d3c4f690f31e6238341268f1caa9f160ca5e85a5101e20449a690a92a9744cc5b955439346151c4f054dd9356151c5054db38982286268ec4c113a24d4450541f78e9e036c68e8db3097e1ab4353849f2a764eb4a6e9543139e29ec0fb817d0a5e1bf46d793e4aa7703fca5dc9ed275936ce0678d1d0e9e036c3a28db32a7615c49d6954f275a552ca5d553b8e9e54d406d86a90d3654eca5d954b2a9f3d2412f8e14aa9b3a348b5554baa7e0bb4aa4c9ab0a862832a9dcf371e7a121c7994db3819e34743a7859901fe03d407d8d75060627b46d986b30b96440c7f04db38e2254eca05952a9a3b1d3c06d87450e1a1c5c68e84bf0d5a127caa48db329ba550c4e78a7b03ee05f42975543a97a54ba6d9c34b1e7234dc6d99542aa9303fca9ec9ed264634da6c8c53b136134de7068f3b04a23c7268ec7170e261c343a780cf2a7a34dc18182cf058e0b2c6c894f11a2255249378d1d1a9d552606a8dfb1b92534670e844f1bc9347668d8d13183e33f4a308d1c9b2307546c8855d1a9e3f3c6e494119c3a113c5004d3781b61acc32785cb1b5e4e9caa280fd1a6e0e946c8954722024644a084d37a9a254bc500839b1a6e151c1d789aaaa8f15642ab85b50a5a10a2aa2d50513da4c64a42553d8e2e1d3c067859901fe03d407d8d75060627b499186b32a7a35e41d2911d03d201ac712554394f60f443e887f10b4a160450f55418c6e18ec388869b1e1a08641bc93c68ed7193c0014203840616042d1880f102242943cb876aa4af137c92b54f5a9ea2042a9fc4c113c14d9e65d879f10b644ca3b5c76b18ea473c1af89e726ce2712a5dc2032976273c1db8c74aa7b547ca9dc7872a7303547438f331e6e38342228de4aa6f44cc4e353ad9e624eb47065535a21a10143ac85fd0689413e827825f04c239e2827ce5b04c6413a64dc26119355076723824d1fb936ce2c8807b1b664e14294852f01fe5072a96c24904c64012a6dce39049639e2a64d525080d4e9e79c8f2304963df2576caed0a8628ca53dca7b14f214f45fa4a7b8a8614d453d523987624fea8fcc0ff21e53efe4f389f305d22842067c0cf27d934162c083b1071e44b2642c0591a0915c618184e385964f921e4c3971909080e4eb93511421076e1d180f524c248e41a1817309c2080a067c4e3019e0bcc87983c923f21aa420e807d095a12a41f884c30e8a167423981db05c5080e101817306e600bc9e442e38d524f920edc2f307461d3c26183590e1a1c4c17194671f7e44dc0ed83c5044a5322171c3a303ae03d4930828f068e080c0b9813106ee15c2147c213044a0a3c88884e12791033e1e484e30e9e0c0c8fc80ff05960b1c16780cf0d52106c25684a90986036c3a2847329e237ec9f28c931a220d64a99859d0af615cca688a1f2a5e13440e88581239e0b8c3d1880f0f7e120c2d243c9a3f2138c354841b095a12a4261859d07920e8c179950503ae4e9c23943c98e9e47e4271830301fe1674351827905960b1c167801d0d520b9420d841d095a12a41f884c30e8a11cc20080570af63444a7885dd29b654b49d386dd070e1c741a594d1143e54bc17183b70f2a1f2c85d83c913560504506552f9342150c4e94a1f943e14f44d954d19386150c4cf4c2d8b0230b28fcc4e30d5201f41f884c32a5e5344239874f0d5247e417982cb1926388a8fcc3a5081a47e2a68c4c30d520fc403e952f0e9e1c4c23991f901ee0b3c17982c719265344a99cd1319d6097460f51f9874a49e488991f90b9203d488e936d068d54be2399525874a05a402981e8a7a73ecc7ef82431c9139769e98c9b049609847194c9ba7a638ec1238e5c89c7549425684a90986167432086b30c9e000c64d841b0986006c32084730bf215ec9d3836f0746138c2b953a7803615ec9d3805900ae54bca98c713068d54be00d805700b215ec19f93a786fa0c3c9d3552d86b20732a95c3a524c20d0c1a0821322395496a9284c30c82326e64d86b2aa5354a471c823f1c5154a612a82491f4902c61d281d500fa0fc40f481ef065a15741c290cf01624472a93d137299154960b483a50986190435984730ba607a2a91c38f1b5547ae8f585288ed7271c65d89b483ef160c3b581f6aa430ba44f7551f81aa3cec7438f371c1a11446f2551d881200742ee551ba356035aa8ccaf919762a5a119c30d0465545e79d8f1d049e3cc26bcc5c91af154562fd92869a6f160c0fd8d370f45495e18692568b9717042e552af81ae05bc95755139c2e0924791551185520a9c8b483792355542e886950aa9a70cd4a69550f938e0bb44e746df8dbe458a9efd3df1e115436649950b8a120cf42835509a6c2197aa83cd7508e6107427d93c90dbe0d0aa42cf07290a3ceaa82c019002e0402a81c2a913da) (ReplayFast.packedGroup 6 0xb4c2cc80cf09861d3c372864108e2106c20f93f7290a12e4345869709861664372864108e2106c20f93f7290a12e433c847307fa319469492d509461b941d28c59068e136410c8d00a90b15a42ad850aa7ef059c0ad819b142d0b4e067859905a61a2c35084b908f612dc351869b27ee197c99090eb0bf64962169c0cf0b32521416954bb90560802a42d3f727ff43dc18153b7a4f24edc36e86e30bba007488953b78b324dda86dd4a310c530a661485a485a70b4c86d86a70e9e43dca5d4a1b8a8214ec50d53b590f229ea169c74f21b6033c9db93b505a648248dc42d38b320b4c9ff541188fa12d29dad0db019e16641d293b527ff18ec388868f1e1a35841879540a76f436c32093b58d6648249d4d2d51cb94dde856936d86e20d9c1a0531982be073286dc599019e4fdc87b8303019e16649fb90f721b61a3c951c9ed25aa34da86dc0cf0b324fdc87b834b0e8a1c5c1ac86b313da12fc26190db1e713a2e7ac8e8b091a3dfa92cc9ed1c49436ea6e9365075a436a8fcce49207209447ef50db93da53741c794cd225e1f342c090a913ab44cc4f34135861e458a067c9d5019e1a5c09a8ca5095e1a54347847105ae3974372868b0d2e2216a69915e896308fc12a8e36826b033c34b813521b512ae1098884826b275406784b10d2e12bc25586790d2a1a2c1ac871327da496409a94812a0a05cc8fc92a4826b167409a51f9a4de47e209ac1d7232a457c2bd83730702085c1118134a4b353248fcd5551eb23dbc2438f7ea32b0e8c15391950555457e1d19376a26f1a5c86dc68f1a393ab693c91849a3b0b5c72e49d5819e1a5c33c868f0e9e0b5c36fc9ed1a6d128e06a950281ff38946a78d81185609446a240cf819e128c36f86ad0d4203fc6529258851f4edc9da40ff89461b7c356828f0d4e1a841d180ff276201ec72e4821981a443428646df819e0a3c3728ca50dbe3a348b246df819e0a3c251882101fe1d3c07e8ca51d5a1a6c88c86eb21660bcc32780030cb6337c13886e50746036c3a28f752276088c36f92271a3a14344ea815b0b2251bc0ca93628dbf0e8c23886df095212b41b883772a0d3ab617992589043033c14788210d361a8c88c823d1cb92086067828f10421aa406d9119047a3ab2410c4a30e9e03fc14783a301b61acc9d886410e16556c03c807d1bbe2084a808d1d1b23151c6c844e38aca15bc25944a381fe0a3c06d874509c612fc35684a30d4e127c24c874f2631138e147913721b61aa427150db819e0a3c89b80fd0dca457c90485cb21b61d8c2fd913ca2bf1b9431b863b21b7436c1b883671e1944de3a78303019e03fc3a78ca52a0a44dc34d954493ab287c66389a10a7a275289bc6b30c8218ec20489ed2a7135d62c88d7481ff0a3c067859901fe03ec372913722be173c6ba86a72abd457e1d1915f06820d1410c816f26d9457e1d180fb01ea084c111917524c24ffa89bc0cf0e9e03fc14791370d5a1a9c4f69119047a545a89bc0cf0e9e03ec07f913706061d3c652915f237327b4a8f515f8e9e18dc4f691032a724434a615137851e1d3c07f864108e20c0c07f91f9298d350e1d28d429eeb084c10b913a81a3034411192a323550a3e3a7828e8dbf11c4632807d083a44dc6bf93a8851f033c3a2828f194a036c38b86df097e130c35684a30d42127c24c94d329d2553ca8794848dbf0a3c3a28f75019e1c5c35186df05e60f14991946707461c343728f7327da11cc63281f707fa344403e95268dbf0c0c1658ca501aa53c4aac86df29a63ddea688dfa8dbf329406a86df1bf621d405e886c9eeb1c5c067828f194a1acc7ba83a31eee534c89e82d1264644ec64080f7249203427bbc3a30e2e1c3437293ed08e631941ff807d083a459489b913b04260cac8b192f49eeb1c5c35980cf051e172c6bc8daf2a8a554c36fd3ed08e631941ff841b23b61dcc119c4db04650a3e1ac80cf194a03d407f874f0dca1c5c14784c30d5a1a84a69953d055246e4952428f81fe4c8c0678ca50e9e1c5c38686e501f603d42cc8d750dbe1a8c181828f1ee7139418a94d31f9e504470acf731eea38547b88f791eee17a42298cd50d76457a147c3a308e607dc1ff926122ca0a3c89d834702b6456a36fd3230dbe544caa9d4d32279544e359847303ee0ffc930916325ea5296109913c8dbf27b4aa98e2b290918be18786de83ef107431741db88964182067c1db019e07dc17986a92ab9033e0fb81db05e60d6435480cf26465554a785397a94a26b27d3c88b2a25076e0fb81db1f4e556c1ac83a3039607349cb815f02c6459489d9561867a1c7490c8e5caab70d641d1869b0396073403c815f24b24ec27d3c1db06b207dc07a8fa701fe55727d3c59906b21a9c388869b1aea3e9c60641db819e54b43a781db019e1a9c06d955aaa9b130444441dbaa9a03fc0ed86a72ab9557e88193e483b703fc2cc954d03ee35d40ed955da6464f920edc0fb01ea18dc38587110d363034111952b03b5556eaaa8d1caa9b1c5c067952daaaa52e29dbd3b704be098c6cd54dbaa5a536a7f0d11d07a5397672e8fe09a3b34747b7553b8b0216927d3c213044648547d355139c2e3df412e8f10a4b30e8c07b827124b20a9c02880d0a807544c79c53ad871a078a101c20320d210cc83c4885842e0a9a2b8c4311cd5080e21f844b20b1))))) (q (q (q (ReplayFast.packedGroup 6 0x33c3a281350efa222c41589ad0b22063c90949ad85a64d941d6951f1f7e5304a9f84ba90570fc441593f50e3904d60ad820b039a057c19e86970cf21a2c44290b308e204d4239433d819e12dc442815b041607340e589ad10561c7419e9184941f12dc1f888ad1116164495f49ad839612dc04083f1039a057c0a98163216611cc93c911301aa00342e490ef280d2216067868f096e187c0ad820b039602041f881cd02be054c0b190b30c8210a4671847d2a6a0354019888b29ad1dce2b094a885bf18b42ee42d3941a14d4507416f84320b4a0adc20b0e9e056c34786950cf21a5c0b782df194a46e216fc9ad27d905be44295551c2e3dbc7be8f3908a22784a908a0a82b7082c067877305be056c26186ad2972210c26b8a151d82542c8c2415b84161dcc16f86e5019e12dc9058eeb0efa286c285815b02de141c1f88ca52a16035420490ef0b924c7499888429437033c25b820b05be26b620f8e2b23090b7e3b986e50416033c35386a9096e482c775950d21de4db416f95508ee7082c3b984c30d421a9ca9a95551359285687593e4935b385c7be8f7f1eb2112c32c89e08ee7082c4d687732aaa1df2456c08327c91dce4d680cf096e0fc4775874f04161aa438587110d361dcc456836706d60b7c4f649ad84161904442cead08e51df670b8f4b04ca3df23b9c70b0e224254aa046df876e12ea302cce308510b4e1bc830f278d082e3a787170dbe03443a783590c0a1c5c38687130696033c16984bf09861ab435094d31a5252e4105950f0b061694408881921521f4ca9194a10a8e2f52169c60509ca03443a787170e1a1c4c0678315096e0b4c87586a30a4638543b9877c908736444d6853d14291df665294d301aa3dda3b9d0eb194a0d6420d877301aa37ec2458ef509b2386a302c3590e2e181426186ad2a59082e79e8f431e7638347a08f3f1e6a3c1c2f086bb0c1e190c1f491b504164b42302c74f0e2e181436fc6790d2e4a8a302c0d10e9e0d6438b870d0e260d2c06784b721d60b4c17286052aaa148e18a8fcf1ede3df470b8f831f0a0cd464984510d76148a302c4b721d6106c20f8e2b1f9e29ec1e887cb214a54bc84b8e1d09b306a44d442d3896e43ac99086de837b4864294413581aa49e4879950281a3034434b82d30d161a5434780cf026a06f437284d922323034a5d9203243e542a26cc6e50d2e1a2c20cc88529a644520dec0d10d2e19e434793a9019e0b4c06881350d2e0e8c34584ab0cd619c434a868f0b321c4c38681bd243e12d49e4909507e64edc2ee41bd87e2033c06883590e1a1c4c16981350d2e0e8c34584ab0d1e16649e493b71a020c3c9e584e12812080209ac69707461a2c25586950d1e16640eb93ed08e6107c63284a727ea04d460682251a021c94187834309f605b209ac69707461a2c25593f50e1a05b41fe81351a0105b664283a324f2457c153877d2549034606782d30b3206f406886a90d5a0bcc25b90f30d4605b426c95350c0a4edc25c847d1ac2388c109829b0446534420c921503920cf450d8e011086093c71b8dfd091238d2421ce3b1cfa210c7034e019cb2395c2448e009437286c132824d20123ffc2438ff69437286c1288fef1fe251847f34a1b9fda3b14829884385824d92302d4f70c0a39e41278e388c0b0994126900482db12dc8798599097215a426c8d610e261c341ac93c9212a4edc0b68419257e084c7d34419a72e150429d8547150d05b67e7829b29c5034606782d3037a16646b083a31086531c20c84d90dca44643508c0d09562084111816702da42b450b8373281a0aac6aa80d08833210c16980cf0b32531c9c881bd0e9e35841d19535299a1a8425593b729b612f42b4847d29ba39748f6871d0dba3dd4302904f0832286ca804419874612ac50d8e0520363ed47258e4f1c9a394c7228cd500d214648cd84189f6b06c412c8265208240b47da851904460cf454192150391406e80c901b1c824074808901329d333548cd8cd0a09f413c81c8e4904ca405aa6ed3cb0a521bf47ba54db85a6033c2cc94c710864e44a6454d1a796108c7ba53b78dc64edaa66d391096e53268798e5ca98f35841d186a70c6e18ec38587110d3612e4255856927ef42547ba4843819e0b4c0de871310861364a6986a122be44560b692a490870d6438b82d32722033c0de85991086445403f8200a793321420353b7844a180a7bac5dd04ea4f22421d5551a5506f62cc8d610746130c9e7864127da12e4239841b083e15a423d847d108649e47ba86a3276e1c4c6429261068e06f41004f758d664f6c2e948438dca4fdca4245d38cba0e8c2e9927922263dd402b8842a7b719741d187130e1a425497a82130432085c7ba834727b605b4a1754c3a85e3dd29bbc3a32a2149662c0912ea3f30e3489745719cc615c473c4d2ba9b647e2251c07f1cb90b4e25182d30b32033c3728d2b0d1e1a549bb91192976480c90f9258a9771664a5d53779a561a5c33886790d1e0b4c3a784a3046e27b4a698e249a570b4c372874f0946166406784d90d5a1a9c6959119297612f42b4855b24b3542c9bb4d2b8dca166438694d31a5212f42b494850a5243dc9fb8a1713da01fc7124d29a9a643ac16e925898b3170421444d98b32358437284b9096e15a42ad847d290a141c0b7815b103e285c2e48d2a8947) (ReplayFast.packedGroup 6 0x1394a698e151bf6148c1c783d1103b1f34854938c8a47210c70e844f017a2daa199c0cf09960a8434b82f926f605cc3a781530e1a1c4c35482e50e8a482c775833d023230341e28523016e0d2c1998a2d28b629ec50f877d14910cce28592af06662072606c4cb0b3230e425c837106ce11f46ee80d69493336c32c8a210a7a2aba516ca0f071e287c52485470a8228b46448a4a949329242a18b7529362b92524ca49079228aa507ca0f17de150c53b4a0f8a8e150453c484395b6151c514482185d60bb4a5a477d871a210a150c173019e132c08f80f126461c5c0738121054244f2213c1d928bd0dee89e936f1a6e0a4c6a78c1f04c6344a171d52927a50a8602880d682e70b8c06782ff09961f8406782e305fe05cc34786710cf2283a148c0ef023d05ce06782e305fe52bc17180cf0996054c17f874f0242030c064874507460a8434d82910c761c2c38886370c8212ac07780f101d630348818293280637c40b9882106860dc41bd837d026649842138ddf111505ce14980c30192132c1d183c52202551c3be817327b231fca2f8f7485430b8c06784cb05fe048435982a12309347617f92fe98f30eb463c42e385c61a5c34780cf0996347408f48ad8b0244842d142e3915a1aa49f280cf115a0b8c17c93229a5316448e342e3819e22b417c84cb096e43cc1714a1f87620eb45cb48ad819e132c08f80e701d6048450f83f11a520e94063952b24c21c4435988ad250134a606784cb023e039c0908d610d3634a26b0c6b30e223a3406b4a1f819e132c09084b701ce03ac50f869b0b6a35e46948cf5223a34ae2e385d50cbd34a606b80512309287e3a793ed019e132c09084b701ce03ac07880ef01b6054c359863b0e22446c746822b068a44046ef8e8d01ae1024652952b11163e02456cd79223a546a442ce63088639e23bed50b07ea43420a9c35902a508e696080ce82a708e489b81528473054c34b88ac82a7033c1ac877d0d520be417f8a1f01d6039c0e6816302a608e40e6815302c62212642cc651bb211ca50fc0cf0efa0be435484cb096e43cc1ac93e494370e3c8bf4035806a168a456d2ff019d1df606788ad0996286c34d877d0521222e44589830a6a25fa3bec0e701d603bc1d184ab06b204840e6877d29f5286e06788ad06b2132c08f80f101d6039c09081cd0192054c11c8e5c942b058c111833e884f0fc46f58d7f084e1052456c359019e132c456869b0b96047c07880eb141f440c72e49ad86b24c0a456c359019e132c35987110242047c0e680ab1d1a4752445c53b0a82263a442ce2326d6073471181631f95210e3c881e29057054c92b47a59c8e090c7ee477d9aea439a2e9c5d31fce092472b45d384be1e92287ce431fb2093480844d98b02160c2bf8b40894716042c189d688330ebc620432d85d62002169cc6b11660de4850416d875e45020add13313bd04d604184b681a30fc46718425240d033e3a7813501a20bcc34b80cf0d5a12dc87986a902da4f92068c16d01a21a3c33c867102b6072c8848e5c82b705b409a80d10d1e0e8c34584ab0cf21a54067815b05a6128c901955510861b949e58c0d285a089468042d38cf253220adce171ede3df479c8d2b08a243cc9f6950081a305b409a83a3019e0a4406886a102b607340e5816302be55848b4415b826a0e8c06886a10956130c067829102da413caaa8843194a44642c893cb0dfa4ddc6b082251ee903460b681350e8a033c14880d1096e1acc32e815b05a607340b1911308e652e450793cb11590b4e3a280cf01a204d40b682910d66056c25b82d3209d056e359864f00063bac90583a30dca142c28394132526056c99083c485a704d432d83f102da555420e85d308e50a461d186a70d36126c77584ab07e2187c31d870b0e224fda0b6c3590e8a034409a816d05fa0bcc06786970d5a482c19e8291096e43cc77586a90d460e8c389870d078a425419682d31ee65552169c2fd0d2e1ab425b83f105e643cc35482e5083a106c2398a1f05a60ff4a618f7485a70b4ca9793b50f9642944f5909709b2380a196cd0b1ad23f3a148c3a303aa07bc67a8291065a0f141c2433d8aca15bc25c416d86b2033c0b686950832487c33886790936128c38682371a564734421416d826a0e8c20c80cf096e1a84255849b094605b41ac871322be089419e8843297110661ac874f0a1e19e43458717026a1df438990f31a561064aaa477d8a1e1a54068813507461a2c25586790e2e0fc43a2841f08e61c4c3868c8521e60f1489e936f044a0cac6808d7f09c2456a287c3590a1e1c5c87593a72aa65552287c71707e204d406784c3083a11cc77593db0d6505b61ac80cf02da126c65284a32a59126e353849a8947130c238849b8d1e12da0b6c135194a033c38b83590e2654b41f88ca50986107c24d84730d1605b224dc3f1277e32941d184c3083e482c0f78cf5018a44742e484ab22261a6c239433d8ee616446b094dc84171644295415b896e0fc41d193cf08e64bd41878d7f052a0cfc00690ee826b056c10581cd02be04d406a90b3098654d435386a10d2a1ab40a9816303960344067859d1d16222c2bd833d093616440c78d611d79126e0e584a329f50cf61f88081115a00cc287931d0702126a09ac74f067a1a5c33c8661110a056c10581cd02be054c0b181cb2166)) (q (ReplayFast.packedGroup 6 0xddc1c0806700e201d416c808d004e1c9c39282130bba17d41128d8121a627b2033c04b07ee10ac1c0836f013a019c1f785c7045636b48a78115055637f434e8de11b9e10bc6da40678856012c04e83810ade019c6e5914f021602d2033c04b0856027c0d0809d07ee0e041b7837706fa15ac10980330246371c6e5914f021617c418a94eb026e06fca138e850556070c61880671afa365c1238d5680cf375c6a88c6d191e36a465c820d00ce0f9c276814e9baf10bc6a68d73048e364a6e5c42b0096027c1fb855d0ad636b43e08c1724dd371e1fb842b022a44346d6cdad1b8e372c2168dd69b8f11042178dc69b5b36a46d684351b6117c61c0836f044e08b42fd82aa87ef0fdc2f88cfc908f38fc109860105be356c1248d8090831bcc32188471081380e3528d7287ef0fdc7228443088e112c2158e031875394e3568c4c9c9b309c1258c2a9c07084c16f94e71bae04546be824b1aad0fde722844708960fdc2158e031c9a01dc61d4e4d8bf6393402580511886393e2468c0e9c9b170424f85fb0852307c725c3f1070215bc1b7821329ce1d5c04f8115016a0aac019882b044d391671f8d12992b083418a809f03420f9c1c0856f0216044464a8c73016a019c01994eb024632fc0a784ed1bc138fe10985f51c350b7e393872507e20b7a3eec5190821001632880050fb938d602a92729c5f10c46574e2b8bca112c88b4e1b8e4e1c941f894429c2b014414d810522d5381e1278d5e9c07380c6d884431bad38166cb843b1b29380e223844d1b59380637e85289bfb37f4218843b1b6137f66e584471b5137ee393872504260fbc30085dc9be317942f18dbe9bbb01d4a724dd98e9e0d5ca1b4d91874207a230ac5190c2a1bca6bfc335230135d670e825d04a23c126b0c39f05fa0f82614c3af0b0644ba5dbc7cd0fa207863cb90a90fe2078490d48438b1e0eec894461d8a1a135c28885070aae4b0a288c07300921442292cd7f1be239ba27ac61d1ac2005c3b1870b18fe358427a804d0e1e01649ce824d048238ba27acd61003a007c31d861d085631fc38787070e1613d46ec80490096193491790eb0dee14946808f75257e177442181090d3e028413c950519220c0a421c3450a1a210c6fd8441211e3b9c7e8832109e22eda421d03704a63c3a326cc2920ee417c220907a89eb358463f870b0d5635d4025864d21d613d41298d908c9b35846ba80470d561a7402582a9003a007c63f870b0c9a210c27a4d91a07a40bc21790288c9b18ec30e86910d561a7463f870f0e1648bc24f86f705ba132c24a85dd0c9a0dcc1b583dd13da3f941208fba9aeb1aac63f870b1afe37726b0c63b0e1635d46b08dd90d5631fc6c88ddd9bba37c48758dfb0892401c124903c9bf73fe412390289be3417c224907a9bbb1aac63f870b1cde395412390eb1c7d37666ec8e671cf6110473b4dd99bb2113c22490669bb341ac22290849b2310ac2048d7f9afe39ec219906a9aff10bc21e8e669aeb1c2c6b08d751f0e10bc7b04c29985241ac21690849853103c21a8c2889eb13d47e848438482094c4218fde9aeb35843858d7f1eda1d5c6ba4d7f9ac21c2c6bf905f20f63a842208c290d3a12348404d7fa342132c6b0870b1aeb3e1c7b084411ef535a6265811c9ac318ec21584089a3b0a6c6494d118352146c2a54c89853636da642c61922a931fe385870f1ea530a6833842f20ed30467848f1f0486383a606d01f09d64042590cbdf0df62f8a524c535189d28b61d88585213621e24ddc58121b64bc248ac1150139210e7fd842f1ff1208609c850c903b15a42ad850682f305e4993467fa45612f2302c581185113d67e6842f1f8d0f661ad874f27f90a8663091ad03f108e62c0838f0762169440788111032217485487d325e21ca41e686eb0d9e0d2c38e41f7a256169a0b9c389137505be97586d709e9054e1c990ba81a301ec88d40cf8c0a12da058c3b5185902b60b78745019e054c0b983a509960d2c05682e505fe0f6435482f90d2e4dec05880c701820414652920b096e0f4c1f8833502ae03442cc8201010232147f08fcf141e0f446e487cd098242a448a838f226103461d2920b07a6055c19a84b707e20cf4652937b069607541e290cf1fc2034420f81f681630e9408c81ef01de16d41e280b083ef13647e78a0f143e0f441c787cb225e42942608b2103f2061453640ad819e132c0b7817302a61d143a7871703ee19e496a8239019602b497f80ef095e0f1465282a108e219fca7841f782e61c5c38980cf099605bc35982390196031c060806b1af2047c07581f68cff283c4108e248a4715e499744e1821e491a256c15524190bee1cf82fa86ff0c4427042798cfe09e21b6c37f0006193c1b682aa86f7507c60843478b124d32199c0791f850a860ea8335278a353a0fbcd2b074a4474930834682df05bc06784cb0e9e0bfc09081730e8a07dc07780f1078a0a8434782d706f50a863a280cf099605cc3a7816f05fe07dc07880ef078a048438b937b06f507de0b78d1d019d05be06782a105f21aa4351869705ca1d3c0b9815309961d14389870d066603bc082937b1a2253c41a5852308e2516c2398d7b03ee12a425684d9192637eca99816f071e287c1e8881d225d05be53d86e709f605bc1a3916306d637c44a685dc8a4753c41a58315145a) (q (ReplayFast.packedGroup 6 0x44d219bc0670c160cdc64681cf0fd2209c2988d730bd621146dc45eb8e4e17ec14e865e8a63019c13082631b2630cc1f18df10c690cde3058067066e35cc13082630496364c6198d4d00e20f8c8828df11b8618d4411913f082214646d843378c6200042078337186609446a682d709c50cde025807102120abe234809c839f01a48f441978c36138a091d15109c5041e0008d0680131a2427140058c8235ea000cd0d020e103c0338725000211bc0028db5187e018c00485ff24f64fa465f86e9039e06b4276833703921d7c6cd8ded049a48646ad4009820e00146da8001187e34340338de909d632d43eb87db227e441c8da8d111bda337490c8d5b049a366c3868dee800b182c0008d0d00ce0014619825104c635346b986990d4a36ec6dc8cd5104644fc8da85011b86486466b40058012182c0838d0d00021c940918005021b17fc93d833727d21ba2002c1071a1a000430580090246179403380050bf61a942f8819704c61dc46c440059a1a041c000860b0012048c1f48067021a001462282631b1100162758771189a1c340028c48821b34343058001055e37cc0868c42855f000468686991ca6182c03382af29d237da157c60b0ee1048e1478c2f0d4a17ac09187711b41048e2ff8d33091a319a004c60b020e34340008067069609941278261051e30cc6138c31001217fc6998e4e801330cc1a58c4509d6334460c92190e390006083804b000217fc93d83e30456344c09180091966098465886a5053633042468c548247019c0838d0d00020f8c689860b1b26354412782611a9a35cc1668dbb19aa208c89f850119ae48643ee8dc28013019c0838d0d00020f8c689860b0faa1f5c89f800902461c146d241238fba368a004c067020e3434025800124ba0c5468987d50fae44fc3ed8785035e476400491e88003041c6898d0d0ad61574283804b00ce0e041bb860b1be200046df81230a0233841578c83244a359408a824b1b110abe0008d0d00ce182c2b5855d0a0e37c46df81230a02012c6d0824f04c235946c486a5022a0b346f991df055e37da091c0670fc61fa48768827197a33140918da1049e09846b28d890d4a0b346f98cd51bed048e2f88335197217ec1fb92908003314400081230a621c3430a8d8f049635aa30ac0670c16343428087e321da15ac2ae8507022a32e460f45319a1a019c30585010fd2209c2b5840f0aca05f429587250e461c0c3118531049e092c6cf8d6f19aa1a946ce45319a9235342758cd0824731442b5855d0a0e048c677824f19ed048e0258d0d00ce048c2988ccf00de092c6698115197232843aa87d48a63012c03981bf244a131404f412399ae3534912824b022a35ca000cc511a1a15ac2ae85070c2a000427584ef19ae32dc09181bf1c69000662886150aca103c686856b0a521574283804b020e019c38e8ce50a3230040008cd7099e4892000c51900ce2f943ff87fd21da44fc2988001234d2f962b2840f0ad614a45f28dc699cb33946b39225049604546c54dc78096019c6008dcb0a952f960398ccf0496334c35687188c2b15942078d0d0ad614a4305855d0a0e019c28d85010fce201c30a84eb17c93146686860b0ad61574283806700ea47ec62885010fce201c6e384eb0c2b370c35d86149b8f146c2b2840f0ad614a402580672462372c6004c518aca103c686856b0aba141c6f891fb0a5201d4025806707020ddc6288c8319ca335c28c84eb1802371c6e5c1a1099e02626e3c51921c21d7a641c075244a042c08a8e851aa531468fd81070e390abe025806706de0df48dd8c8303760d0c11682270b820a6c1578c51091a3232641cc831b8b0b2c6a94d519b2636e41308e0299a306ac9184cc99be2182c8ce47d98fb232ba65cc04b066a0704a198176991f019c31a4197988a30540cb8cae800b179435d8635104a43b471583fb000a310a636c48d18e5048e0918d4c9877356c1268d9a9863310c3528c2a983f37e46e28e2f199117c602a926a8bd736741328c4283871a9468b41078c82041a086ccb50fae44fc6684107820e18dc2fa80670e4e1c9410988890bb9041e1c085eb021a1a441bb8107183e188416d81c30be233ca60fc5f50e4e0e04392836f0426177434e801f055608aa2f8c0d1049233ba0e1c69d0be2070c62145f1881e15bc2b2846725121a441fb94e1097917ae2b2840f0d2231b21fbc38106de17c20e1cc330bd6070c1fb8c490e1631321fbcc45186617d420780670e4e1c942b2855d0ad6084c3758507187614a427585191802263c31c85dc838730cc033927b182a30ec38a8707185e312428c90e280cf019c1fb8d03183e10f4686406787ee012c03394470f82070c6fe8dce8be3044408a82aa83870fdc03387c10096511c0e184311a25070e6fe8db48247093c6c9406780ce01c42b283f70ade12d41fb842b07020dbc09180a10222045468181c3086233f46498c310555070e1fb806700e2009c2b287270ade1c9410981c31a25048e03380710aca009c1fb87270ade1c9410981230be2373c0e1c5f5038617722f8c06707ee01d46a8824f0be1048e0338075024610ec2f8824f1aad17c61fb842b0aba15ac6fe8e0524de0f8c9c04123824617c46894c6d8ade12f22f8c06700e20fdc2b78565270d048e03380710aca0fdc2b781231a26070e30d84bc8247) (ReplayFast.packedGroup 6 0x33f467d90c08c2b0fbc7ab45eb87e20fcc2cc80ef0969174e1ce83e08a9b12fc00245318c8211a2278c3b10799119e1a983cc87ef0e6c19ec79721524e3445942af911215344c283ef07ea0cf44bf83f7055e1e8c40884670b4a12fc27885310a0d13c61f885b5240619d406d80ef1312473c47944678b061604479949713110fde1f78f5907ee20443cb90a9116612349bf43f78a9a26141f883f30b4e168c25f857d08cd0cf62a6898503ba0fbc272833d1eb2343468583f71022168c2be857b21810fde3cb90a918c213c490d433d89ca15344c283ef055e0cf444583f710c23d842cf83f107ea1d3c3a2896b13124bc437591cc8a9b4b6c44445318a12143e3678139236d119e2c08989082f19d425943f789ca0abc2a1888b102222c42d2857d0b064d8c0c688f28707497c9bf433d89d613b48db42df87de3d82157d0a90f2e0fbc90d8c610d9e04e4277850d12fd0a3e2e9850e832f0fc41f7844f087a415a086c1112771041e03a91d081ff0e84983400980123df47b784371ec9019e0338ef10a3a3daa033c51b0a323bda01dc03b1da213ac76d403b89de13b47ae400980123dc421d8f628013113421a8f668003002468380010f8200ec300805927a100ee000803b0c0217c42ae856b0a1649da01dc00124f200046fd87c1062a019c272810708c6118422a803b185e366c6cb8da11b2a178c03180ff1b4618ac1288d4880770004083846108c637ec01d862b1a2609941278c26807700040838461032d00260008dfb001218a425f853080130024086803b0c6200040cbd1190f81048e1cd90c726fd00260868009000218042ae856b07c60a3a086d279000103fe35d91a722c21b6201dc0090002041c2328d1280130024000833d24f1002600480010c02084c01d80ff186a38fc2f540ff8076002400080ff108e35dc12f8d9481ff0abc01dc009021a00043008213007637446ce8e3f05be381c6f340098706103c25f872700020fbc3928601024604340008dfb01fe065c0048d851b0201ac30d8c631b0e105c9d9926d196206b46be4009800237ec07f819707ee186c00443f7821a09246ad8d5f1ac601ac12f8c5f1a92105c9368cad035a355a0cbc40f097e065c61f40ff8c6200043e080ff1c99043625f80011bf618042b785650426119c1c1854d021a30fc61585eb0966189c1fb45eb985630fc16f83f6821b0004649864f07020dbc1c182ab097e04342f580011bf61f0402c83ef0ade15941be856b042612d43428071020602ac08080992222537c90a8136821b04342f5c0010bc31164886454d800212fc2a68dfa870712fc0008dfb0706153671f81968707000425f910d0ade15941c185e10a9a11c22f0c38300021f0425f9279221a01641b7837d067a11c495891df274914c631184e28707000493c87c10c020fbc393856f070615942ae82130d8e0cf488c4467800212fc93c833d221a119c6fd8601042614c471f861b021914c6043847105be30ea233c1070c62021c25f80011bf61074238433d8002180402c855d0ad64e0a147c5f10a1503fe043838107060ddc147826301fd043625f84e2820f443400040098492356a000c0090002041c71f8da9021a121c6e8410d800238fc34d8dd4820f00046818107021a0cf21fbc24b184d043610983f71b7217ec2f582df021a35ca1fbc0090912084c68b806b0bf617ac16f8614867b041c0048de71b6a01ac2448c72866f0b2c19e410d84963532083ccfd090e00260008d070012193c083810d066e373c6da8c3f0eae31b219bce3f186a119c944869107ee14c46e9410d820e341c000810d1b9e0cdc38b8dd4866f00046ca86ab04be35da086ce3f1a26041e083810d1a0d070e0399240821b0004681849d1a35041e6838631066e041c086828f1a0e0cdc08681071ca6099467b410d8386041c30380090c86019c2f08825104643b44148cf3021a1d7c3aa8c33188a12346578c0f0cfe30523afd1c321e51d5608690ed0012019c1288d4d1aca12346578c5f195a19fe14d8d7e821b1c9408645e18012178464741078002041c6bb86ad1ba914c602586610ade159433f4107820e33ca19bcd070012193c0e18337009601dc22e94e702160fdc7258c5904550cde0e18263049643ac61342af8c620a3a0e1c0011a05002600080091ba21a846ea400984260fc471f80091b6a379c2fd86a505be36046ad8249187e012c03b845d29ce3254116400983860022083c45d022a539a004c38106ee0024679824b19dd002687d90f28003041c00480010e4e1c941098755055e17d430d84150bba007c929822d0d120e041b786930556121c349801f0aba361429882d71abe09246218103277242dc8b242af8012121c24482af1bce01ac63942af866e0abc3aa43378012121c24480670bd6379c63b8d331c2a17fc64b8cc9039d0abe19b8001081e15bc2b284b50002103c16b861500a21d7c6a28263055e309a3afc0510002103c128824b18560abe0388103055d1856631824b18bd0cde24480098002103c19b8db50c2a00246dc46158c2a1d56207800109c5185630a864f066e36d42fa872707021c941b782130c36177400f822b0eaa1a4c1554755866e36d42fa82130e4a1c9c30d85dd003e08b411582d71a9a10541c0855d1a6635cc1248c330206520c85b91948c2b0004298c40f0ade)))) (q (q (ReplayFast.packedGroup 6 0x41c0836f05de0a9a60cc5792859305604c846a9307260c45846c78d8e0fc41f78f571ec610c47b849838a7a260a609c38d185130461c78c288ee30fbc3b88f60981f0ef46074be587e20fbc5f29343086210fe21f8e60981f1d2498441018e8a04025f2c3f107de415c22590728203165c08041b9a7c205040dc499385da5052080d32b07e2009c1f9802d0201105e89583cc820319d425e8417182604024c7c3c305c1105e2658416928f065c4a38888882f0fc41f98597082d26163728d2e92b3032c08e495581960bfc15449478c823192194c32910b60d846a0494386024ab249dc03b1dad24c6320809e92470fbc1fa948a923f3edc7d582491c5924361c792e091b30e5486192ea91af1654a6c488b812e0732440d0c5217521f62658f7a90e70eec98947db8c821ae23b8c3f11eda1dc42188f8e8c5343a42d34623876a22b22a6cd271a4a4302291ce2104863cba237c46f10660f7e311831525da173c2e38027003e17641f783f506b608b41ef82af11b2148c4c986e90dae3d3c78b8253048208747a08f2b123e0bbc88143df8c460d6c2a683bd0e924c241ef839f0b8e007c18a822d055e3c6c10e88c08a9b18a431183950fb6217c2c0854d0b4a204485487290d9e0f6242fc2af11b51f6e31185c7062a18a42ec83f507de148c37483d88c53065c4a84623832e188c3ed819708de188c4b5893b073a0d6c2e3815f26361d3c98492b506e234cc19f4531a7463042237c85f0a62065c49d846f10f914c629892ed032e0fbc1fa8985055e18a44688523110225fc423c81121524baa298c531071e0d346d5884708de21ca423c34d071e0f341d688471896249a298c85f25da0fbc1fa87cd215214c444589470a464bac4c9488b8a621f443f887cd2152217c31483f526e61b3c8c3888b0afe263c97589429117168c44585a48a631f443f88629055e4bb40cb83f107de234446c88d70afe14c42d2488b8a9a222a298c4bf0a6118562be85810b0615fc30a49018a6a168a440c9831116313a42fc3590c520abc97685c7003e0fbc1fa895f11962564291857f12aa14d42d1881121524dcc36792f7110208aa314c38f055e18a446589650762217c42383cf069a0bb4498890d1103314c440485f87ea0fbc465852312aa4bb44af87cb0f9a217c85492eb126123f604b931890bf217485283f10c520d64465896502be1604978933b0dd623a4297817d212d211e1e683b112c91d5697886eb0ea921162c092f09067065c311896a8fff44cc49147dd800234f46f382571b091f6e15788d08f0b0274711477f8dd21c823afc257047e40122d5c3b92291149618092b6832f065c3c284350ebe14943b885aa81c720cc3bf80e28f0b0fbc3af83f11ea91d7e0cb842f088e11041f887711ecd19361f7864d085e10ec837464d87e20fbc82f844720fd16ee2c785770b6116ae1f883ef0b56416c22690568b5710ec21a90628ae3155c1e941978b76007c013819708560274265842b003e009c0cb809f0ae216ac2e3822d0b9e0d64326842d209a1d8c1238ffc8c9b173c01383ef20921d8c1238ff48b770fc47b245ab803e171c2b8822b004e065c215809d07e20fbc17f902b099616ea2b8c3f11eca007c013842b032e02741f785ab0c9a15c408a903908624092326c5ab003e009c2158197013a173c1f983ef0c9a10ac00f8027032e02741f7914f022a1a7474e9025091a40ea326c5bb02121a4c06745bba06210b481245ab87e20fbc2d585bb0d3a1a6c3264757873e47722ddc3ef1efa10c47ac45ab87de16ec2d58f7c8b7716ec34880270b9e0fc41f78757085a217c11f87631fe91d5e2e780271e1e08fc3b18ffc8b770fbc2d585bb0a4a0b9435a87170eae10b4787825320991d5e7e2825320911496215801f004e14940cb45bb85ca009c215819707de1acc834908b229e123475145ab8862095c7e245718ae2418421890828ae310dc21690688a4b132c04e42038062007c1f783f50b5605da0cbc3f107de065c2b882030d4e1492101c203087a114c224905a8ae3065c3ab86a70ae20fc41f785bb085e10ec732475787e20fbc29245ab8a0e15e40b84197832e16aa2b8c3f107de15c23aac3f107ea4732314c5930c5116ee72f84471cd916be7ac8f650866385a2d5c3f107de16ac7318e6b085a39c22d5c3f107de16ac21c844520b116ae1f883ef20c210cc838446f87e20fbc320809708dd16a61df90ac85bf0b7c15785af0aee133446842df87e20fbc16f85ab0b7616a22d5c3f11a0610c421687711a2516a63ab82df0b520fc43aa8771001116a61f983f50b5216ac2b9475785be0fc47b6842f1f0d0b7e16f83f107de1d5a157c2af07e20fbc3af87710f0a3d547ad843b1eb11e16157875f0ee21e1421784311ef91e1615783f10ebe1dc47b384471ec91dc61f887711ec61a9c7b647718ee210bc7c38771085e1a9c7b7477187de3d843538f568ebf0abc1f883ef0eaa1d5e7aa84351eb11d56220842d1ec91b1e1f883ef0d8e3d5421b8f5a8d8f10b42218f668d0b0fc41f78f61085a3db20cbc19707e20fbc342444b88964f0a342c6851cbe10d47304685888210bc73441978892065a33fc20f04220d92315c39d1bb118a61f883f51b4d0abe15786238986001230dc4c50bd518561f883f511fa369c48042df8c2a0b7c1f785a90b56) (ReplayFast.packedGroup 6 0xc94237c71106810c9669383371a26159441a800506de1c9419280010e4e0e042ae869b0d4e18ec31b82a70f4e14442ee846f07a600aca7645659a4e1c2c2b247ff809201cc096819b231605da192c3150e220c94024855d0ad61c2c2b281bb025a05dc41a85068adf00046b78d2d064236222b2c56b0aca14b4917856f0d1e1a9c259432580020c946988d3f064632a23d3cb55120e386c6d64325a28e0c841928cb288df00042378d2d18c60a146c2478d95d22f2486b8c028eab2a6458b86c7a1ae2cd2271c253047e352219bc4e30d8e33cc69386ad09c60cdc0008cef048a33aa2f5c109224d138e2f58d12866f1d5469383370d2e33ca19bc75519e6138c19b90f288df00043c6846f1a791e36140827f18ed1dee000838106de0a948ff87708eab17ac68986c784ae1a460008cea8bd71c5c693446f8506316a1f9c77b0a4e12da1f8c42323dd0fbe1bc836b067d0abe00280c7232d065e53d81968407006c3c6419797ee2fec29c8a7c82032df42a18a4e806334dc0188e1904923c92018c2630496382a016c34d05da0f42002c46f0009009e0df871e803f12fca5140058d8e0abc0cb802d000a234408088db0c82007a002c0051832009a00fc3f107de007c234402787e604043ff8031005a1a44320801f897e08e2002c6cf020200b49b9884f10b221743f880050b022592002c02d07e6065c2f583f1004e007c1f785a5097e001460a8982800b12fc08081970eaa00144c4402d87e60abc01688ab119e14f42a1810112e625bc4bd938b1832160449b86cf072a1ca44278859214a1fc410185a487e700b443588328407080c1f883f3097e12cc2c885990f4d21ae43585eb02022252435c5eb076221ac458c38f10bf3174424c8190fa6119a3ffc8bd0a86265a30dc3890c351e9e01688ab12f623bc45389728c370d3c1e64615a6a245fc15e88ac8bd7065c363802d0bd625ac30d802d020225ec47783b71156080c1f883f3098a4ebc25b897301b614f463a45eb8bd61e9c479820307e20fcc26586150966036c2c8898326a11e9e26280048bd7132c2f547a58c821aca399c38d09e1173e06d85ce8e633b0c39990428d0b0ee417790d88c2b080c1f882de8b9f533c75543df87763582016c3df0059171e17e92b48a9b032c152402d805a1d3c17e8203004e007c2e385d5013e18542a6868512a1153601385cf005a1d3c17e854d220639dc81b82492005185626585c68bab133c39845c7804e007c04c89468a9b00b410185cf077209c46ed42df899612da016c2df12be040401685d5097e217c2c082af11820fd62d280d3a5f22042018c1970a9900b62ea84cb0f4a21643f8874f05be257c1fa85c70baa12fc00f802d01a600c430a85a48f4b17543d284cf0f4d1e963a782df02020fd42e385d5003e00b4069803111be1ffc4af84bf0b06169440783f107e6130c3d2834680630e84018801f10e605dc6c847a592be15f445b43f58baa22c42bc90e50222044c0ea87a521820fbc1fa88c50a0e319438a8848918b0b7c4af857d0baa12fc45bc5a5102242a43d3c1970f4d22c62bc83a1005a3662453c3b71881148e2918f1a89434574250825304ae08fc7f644a1894209049f8489f8e9e190438f47dd84823d422e3c7dd0baa0d6c3a792b50d56171c00f822b004e130c04e9184911303c416e47dd899617523d3d133122d1cc632086b68bab17542e3865f05be257c45387a72a9a080c3a787308f4f229c10183f1004e007c1f787a71a5641d4832874f0e62027444484331ce91e9e44f88a7004e007c3ee87a7060202745f2489f8c9e080c44f874f0d69227e00f85c704563c3c01388a70602027444f48a7840617542e3865f0e9e378a44fc2f70d52446c73b824320051e9e10185d50b8e4cfa3d2c20307e2138c2618197122e1e9c2ea85c70cbe19643d247dd8cb2245a3d3c36f06ee1a9c35583e08f4b1f743568df48ee30e04618473186021ad236fc43708a2397a258cf0f09621e92101c2030d8f0b7c4af46999f463ebc1248e2689433f5c1229018840719e410184a10cc212ec1da89268d23065c002854d92fe150c458420384061a442f5854d0cf212842c082030cc20fc426088f325564c7c45688630f4e07ec0fc80db02fa4e2423789828d23080c002954c8c9b05dc0f845d99ada1062250c4a10a9b080c00244a1840604044c484c11ef61a3c3634203820212fc34a820309861dc44c44203840612fc330883f125612ea101c2030d2a1a6425f81010cc20e744b284bb07560f82101c46f020219842508203097e0404330838f107e217c4a5834f0a9a0f341d68679125915363e690a926e64bac3678c19132d080e45e85810762080c39b44a18942229a101c89f072a0fbc43090a925d61ca445b86cf04061432250c6910d2a128432686910d2a12fc08086610a9a130c4c4454d8b0212ec2d2835f101e204442e90a90e621ca4375947089430abc25088c5119624da250c6950062007c2ec86df02e215e4250854c91971a6434a84bf0202198407085a7101e21744b2931f11d11b7e49188ca8bb31a6434a84bf020219842e38031003e176437481771876234c4b780e10dbd30ee0a186d71dd130d63148cc29867036c95345a981da16a2495c3b50cf224aa618c001054d309e04b811e91ef0e5c14181e28dbf265c36f88f6983f)) (q (ReplayFast.packedGroup 6 0x259c26085a50b0630e447545ab842a084c44c42d985b2242c10a821704260b9443788910d0a32541cf85ab183e0a943458cb69123084c10b854d120e233447582150426519443087a318a2256c4bb486f9216085443786790d0921be44182d99216085c17288e512b622441c782d921fe21ba472c21704260b942a688e5071a231a472c2e5120e239434382d912c115361d3854c85b3085410982e505b230cc1b3834b048e094c25584a10d363eb2619cc631b550b6610a821705b60b643308c32997b473c15e931e996f085479782131e36040c65b4cb9842a3cbc1098f1b05760b047a28eb7021232de1218e209967085479782131e3608fc7a24cb1842a3cbc34b8f28995b10a425b4ca98b9e3aac650ceb305763aa264fc21504261a6411f82551c651dae3b581f492b7085410b895a992f08541098dcd1d0532561dc82ef0ed5323e2b484a70a5132361d892589883310449743fb88360fea643d139031a4d5c24f852e990706fc29645d1942e1744012802f023212dc641819b012e10a2641c01d004a063420d809e98fb08541098c490e2e14c24adc3c112b506ce09f8351036531de1a683cc98e71e5c4088982984b1d146124c6d8a76313a633c2170432346468d83848a1f0bfc08e43418746086410983410a1e0cfa632c6eb2319318e3e590a510ba314262fc21504260a1489e87171e89311634582a88507193ca3a428185da4bf213fc27f1d1e0a0c74182811d0d0d86622836128b9316e78d8f8f04ae3d1262ad3f907991e461c6879127c531468e79421263d256e33b82da92630b0415e8fdc920f085410b83bf18b5219e2c0873690a7193c66d43d58a86168a0fad2ad03e9082642e87c3056e1cda0fac20903ea0ee410a8213121624bc49282e7043a3eec7db83d50e2212821edc21d05ce3eea104c1f5077a25840fa820907722492104c3db10a6160c3a781f5075608244838735263e1aec3078663125e1b5495a88a310ce200c6169556923f198439882bd05763aea483c861215244cc485485383ea0eec47243e1909e44ca1edd2ed12b507d60fa836f07c20f6c1ebc71707ad0f6e0fa836f07b50f5e10a94a483eb07d41eb8215042644f4012801d12610f5e429890707ae4ad2483c90b18aa085c10c8385042633a41408cf09133190489e41f598aa07d462880a307420e7444c82150426247c38a8c489133241c95a88990426317a483c6cf003a00bc10992b502e2318c8c1890698c7084c77182811dc9317e7a282811e3531461f081f5842a085c10c821318a207d41c24c5187ae08541098530923f247c6288fe30486394262dc0ed05b107ce0f98fa498b339041218fd698ab084c10a913d003a009462a8c591e3a0a14121835b0c82027c7064c59842a0074012823f04a609547058f1f06b624c262ac213042a44f400e80251e0a3c5478382490d36382432092b5013d1dae10b8219073e12ac3b5838498a3095411f8e3c8b77102428445af8e9a16ea1bec37d0b5d313610a8213189335d470e8f2504863c4a3a3c747131d311645f92ea98830d344a648bf90b61f4c30d4899920e226409f88be850b3104622427f85063c5413f8f3c85070a141418f06988b08541098c439e123c7c11f8f309883085410994a71e3930fe03c8081240530ee9be81f89863261488689ac932f008400b8996985f0eb4174949a985b05fc29e934e9857198425d4c2381de285a60cc3bf01da07fa60ac2e917f70ebc32c897e97cb4e2425b817d0cc2428a4cbc58f11a603a4100498981ca0012421c3a10aee4a2c42183d2925714d42bf91428e03137c0c8852c805300a4011892a8dff1c0437f856e930714f462748439086013c64f497f871e4b741e747678b021d9c975497b8836082a4b9c359038d25be071866691030e34440873292d7142c643850692cb429484b495f876225461c4945492971e5c8548c61217e1ca2340c3b118590a7e340867b0add0a5614a829f0709024604a809100650fee90f918c808301041fd404f8156013c00247b9a15a1e2e1b381ee8d8b1914312856e89f31b1427c86e8825304a43dc878b0305053e630814f1165147e269857f0a3d251e2cb847b0cf612e2002c005215d24de002951c925b00147f0492b800a54aa493c0051ee9248e0029260922f0014a6f48f9800a524a479c0051bd523be00290e691d30014a7548df800a447246dc0052861235600292ca91a7001490a48d1800a51ba33ec0050cf9233e00292be9197001468048c5800a23523f5c0050fd5230600291da917b00148ba40f3800a03ca45bc0051b81036600280d89157001463e437b800a0dea40ac0051029225600292f48cdb0014336486b800a4d720b2c00502c920ce00290f88f4f001497345ad800a16b2199c00506651776002915a8adf00142ee4033800a00ca2b2c59311f1042e085922a8abb013422c840889c701fc0fe910086fb0df4709842f1c210df6224843d1ea900d62c08034866f04140f74325864a0cdc348825b19ed0c966898d270d52344c1928d27066e0df4388855d0ad6138c2f985070aca35f46c4856f185635cc2758449178915960008565185e094c61144e380021e9c10a883309c615946114833842a4eca3d3c0050e4a1c9c31b85dc8acb000412a825f1a610df6000836f06fa11ba192cd13066e349c000836f06fa) (q (ReplayFast.packedGroup 6 0xe60308e1f007220d47c6403980c2387c02c8463039e00e40368f1904ae3d0c05283491e59029603690c8807301b478c80611c3e016412b8f430072015c0388109013207042f2406d807201b493d8f9a80db016421581cf1ed6182c7c2806d1dee14043f4882719cd01b630080611c3e016421581cf1ed6182c01c80571a3e3484096807303764444052806d1e5a08ac116833b0bba0cbc1c284e31aa63ad41588c9880db00e4127806d1ea1073e0308e1f0bde116402c8f8c80c300e40e78f8d046a3c649368f5100c23bdc90b85e1849a3cb2030c039039e3e347c282351e3249b47a881b1010e05f40e5824d1e5a46a403d806108c3097c7a14235839e3e340d6c255035a3d0a0e7c1cf007201647c282511e5a43ac7b5860b0856180411a85f124f201fc7a884e519a23bda11ac23504c63d0a11ac03900ae347c132825d1ea2226478c41cf84ba3c6202cc03900b23d440368f1904ba091470f81071e5901b630085f080b300e402b826504b6093c70f8f191e5a307c300926f02ce08b201cc0391f1a01b470f80591ed643ac1288f2c80d3097470f405980da387c01c8f8d00b209947a8405980723e343058edd1f0a01b470f845300d23d0c68f825d1e3201649388f9b09de48d41288ef71e5a01fc44c406d9f0a01b478c82351ed600e47c6860b08c2179c12d8f51233a00e47c6860b009a01a47a185011dee483c912846302123de40e78eb4846b01b478c80391f1a01a47a1804d08b208d42f0825b1ea1178603b809d0212027c1228f2d059a4c540418eeb1905118602680691e8600e47c6842b087611347b58f79046b01dc48a406d80d23d0c02d8f930c0234cc748848b136101a601c8f8d0c223c6423085e11ed6182c03485131f0a10ec20887e9104e339c7cd83e304c23d42034c6111e3249e401c8f8d08c21ebc2318f790bc23dac7c2843b0c1601a475a86111e32180402c862707c63e6c2f18635104644fc0368ef7244a06fc11a8c628f5f18443d74627a23208b22f0c4610c22178478c446188c2387a308c03904ae3e32034c0391f1a01a412b8f1880d300e47c684611c3e31cc03a90eb0ec63dac31380691f2e443421591e91aba1f94748882d00d618447c94c7380723e34631c24b1e5926c67bc84632219118601c82631f1900e60d68f4300723dac2f78e1f192a26c201cc1ad1e8600e47bc8461106a443470f89b184aa3c623d7d10d1e3100e63d78039097e3a520d6c6a91f3d018600b80871f0a3224931852f00ce26c4355811880733b740d6807900e201f403d8ef71c3e3dac79681a300723e14631843d00c2452c64241ad835a3e123d7c68f1f3d06b66398f19192a3dac8d48f2d1dba323c70f8039035a10f43d7806180c2022a64ac05924c5323e8d48f2d00b21194647809f123e3d0c1ac82471ea131ce6398f2d192a46fc7a18c9b04aa484470f4c9ba37e3d0c23282551c3d325607880d098e708fc7a18c73191f01c4084917298e7090c70f4c6784ca387a2f2c5e51ea120a62438f788bcb096c78c805b1f2613b42318d1d1ef2122c74844ed9f0a18c42158f5f0bca3dac234860b022a0cd479682cd1f2e13b47a8825b1e32016c7c98cd5104a208c876913f0faa140476e81c31ded13b61668f970c1613b40248edd0faa1f5c89f91bb1b8a3ad2276d1df244a06840e08ef7246213b476e43358c1609141278f191ea2012c02d83e3244a3e4c7cd8ef709d648c40d28edd091a0cd4748829b24411796215845d1ef2179479682451e32016c406c4871f25179603b85e5059a43cc7cb82b10c0e122431a8e91104a208c40690ed10521f543338edd0c8607047c98f5100d6096c78c4c6380f201f40334c518c7650f2619c2f321991e2e10081ff0aae1e2a0cdc01b002e066a60fc04b23e926269758a9a92ef07643d3836c92c331cc661495b87621604a31493b81b605f49c4492f871a44b2496d2f724f224ea493c6e527fa30c2492c38d0f961f348528797212e069485d456385ca327a28fc563191d0a5629a851e8003000414a4873873a21ca225c4430895070e02481c28e0316543804029803600a20e7c437039d173e1b985ce923f17d4a22477186de1dc2485c1d726d1241e1c9943e919f164446748eba21e4f22472c3a5125922de4658926916700049e048998002499a448c34b193521ee0008d4e8d0b0d6495845cf870222da06cc74501b1164e2c986ff0e7d16ae26b897a882f1f2c30d42e1877a1d2417043bba34626244264341935a324c4c242d9882e168a15bc36718710ace48582d9056e0aca190c2e5123e3b2c15c900e856f0e7c17284ab042e084c15282b70196249410a82e50d0a0eeca3383210d16173c65043219e5e0ae475b42b785ca085c109839f054a02dc255864f0706231a159c2d91216085c10982e5056e12ac154909d070e0e9c4a6892f016e231c49283ad0efa074405b8215042622cc3ca879f10b6486c18c83210f860acc78242b785b2242c2d5887b124a085c17282130a9a0eb4463838d03a2193c10a821326fe048c427885906961da41a08c61125e0c5c18f87c305660adc7d6868b1f5121ee175887a90df0d2c6a045ab8c9e242c2d580b70706233406588828d0b193c00190cf042a33bc69382bb0d16319a2d5c90b042e084c17282a506ce0e9c46694651022220c96d89750b56) (ReplayFast.packedGroup 6 0x19e49f5827880d7059488040058cf2164403580f1000901ae26b82dd00bf43ac02f92c280d3135c2c884231c01001607e80f700d600140b286790b2201d4036810d00d2073404a816500d2071c0e68527009a012c30e87050e0e316a086c7090e1e1c3428686b7247600c203ac0fd01ee01ac002816509ae16448cc8529231a333402f803300ea06fc085c0310e2e3d1471082491e5d01d60e694e7009a143489e87111ea63d141298f1a800b1644036806b09ae0014261849f014251cc70080310d3a18ec13c856e800b19e403a859100da042c00283b90e9e432c983410b81fa43dc26b8591221a04348cc810b0a5504368c891010a1a1b9492e410b884601ac37b8527020e143402a88c10466511c9639208820f1b8437288b724fd029626b859103aa15e4031883322da448c284847b0a52380440440058cf201d487b859100da02840029191233244f43878530800b1644002806d89ae43ac7008dae800b01ac46080f70142135c2c8806d000a44f429880a50e1e14a2052d13d0a621c54931850c80db08cc1ae853080d743dc33c84d70b22084c0178025042e08542e485d7283e0b741b3837506ee0eac1dc80f100d601d40368195233214ac25485210af250bc15288750cbe09fa036c213135a3104036407589ae164420d918d0c8211c496185b50d6e070c38290aa80db172400e821704261024665942f054a21d444183c910d901ae2e4801d0986127c085840906fa221a034c16529fa00ca033c4d724164d8446740638af220cc85540618466230202fd0eb0379017696a91ed0e75016e35b86450d71010609280650ea500f603280a70eb500e601e8f8d00723d7c02084471f0901662b89128808301647c9805b0082387a02dc0611e5a00f47c68d1f1a42098c132825d1e863d4402f8f188083010401e8f8d0072016c78c825709da3d0a02dc0591f2601847968075008201747cb803d1f1a347c02d806b0bf6012ca8a8f431d2208b43b182610c5a3d447b588b31aba354c16a8eb480c300f47c68251048a092c70f8f1900b63d0a02ec03d1f1a01747a180611e5a09441228e1f00b63c62030c05d1e8600f47c68d1f1a42018402f82cd00d23c6202ec03d1f1a098c1258e1f23fa3cb202cc03d1f1a00e47af805d1e86098c125825704c2387c7968f191ea201641f18f9b00ea010401c8f5f23fa3e5c0318f6b08ba20a2031c03d1f1a181c01c8f5f00c63de40868f85034206fc27592311ded018e01c84871ebd01760208039007a3e3402e8f2d04a2018a02ec041007200f47c6805d1e320974031c4ed1c3d0176020806100723d7c68f805d1132014402c4061807a3e347a885e518cd017601e8f8d00723d7c68f8d21002e01d470f82651ea2017414d805880bb0a64113822b065617041628236808300e47af803d1f1a347c69080411c3e098c132825104ba3d0c7a88f2d1e3201747bc805f1f26123474880510536044ca15889880bf17ec14e8d4b0452005c198926480bb00e47af84891d22203401e8f8d04ba01ac78c40419f0a0104796803d1f1a017c78c825b1ea2041c76e82571e860b347cb805d1ed6182c01c8f5f0faa1f5c89f850123763bdc2f58eb480bf01740208f2d007a3e3401c804b00be3d0c1308f511f0a0f8c907810700ce143401d852f1801017e6ee80391ebe138408a8e9109123de202ec04121d63cb2021c0490a2200cc098852c808300e47af80411e3200f47c6824b1e86016c7c9804300b31234748404380823c6401e8f8d04963d0c01c8f5f0086043c7b583351f09010e01e8f8d29ce043c1258f42808300f41228f8c807b00f479680411e3201643ee40419f0a010c70f805f1ed64a24109805d007a3cb401c8f5f00c23b74936927b00c63e6c289852f0bda13ac6428073025a070c3f187a721da0102030c06100ba00e47af806d1ea23e6c2f690e30a260292036c0431c3e017c7b5805d007a3cb401c8f5f07c601b2020c0411d2102960218e1f007a3cb402f8f6b00ba00e47af80631dba0184036c7d91f35018e7a8803d1e5a010c70f805f1ed6186402e80391ebe49ec7cd84eb19a2182477b405f923e4a242fa8213245e187c9e588b680bb010c70f80391ebe10ac7c28441085e3de47b5805d1e32132ca73405d80723d7c7c284411ef200f4796823f039d010e11a85e1007b017c35581a324aa387c01c8f5f007a3b7402180631d6a017403687df0eee022c2248f8480db3d0c92a8e1f034e097c7a8406380be068c92a8e1f00723d7c01e8edd0086127c7b5843300c6022c3b790ed195e01b202fd2551c3e3de402f8f5108c200e47af92551c3e3de402f8f5104b23c6464484891d21017e92a8e1f242e3bdc02f80391ebe11140d1803d1dba010c045876f21da32bc05241a3a4aa387c01e8edd0346485c77b403d8c4200f49ca8e1e807b00f47bc80391ebe06b478c848709123e4c0358e90846b01647a8403d807a0b2422d82351f090b267c2803d0a26020c11ad21700cd069e01c8f5f0e2a3e1465a8f9a814b1c547cd403d807a016638b8f9e807b18847a892551c3e029475a82351ef2016401c8f5f088a017401e90f322123dac77b81a7082508d692a8e1f1ea2097c0e7c6ab1e85029692a8e1f1ea20164068406d9f3601863888f9e80b3347c690825904be3c647a1805524a6511c164832f2179)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x442c0f1424d98d2150c3144243849a396c1218fbc849b09041268e2884b33e9412c8fea83df0e9c0f742cd897e3232165c1032771018e2fb86470089007600e80628087007402142c9803a25da163c01d0b250b1600e83ba809f007402742b3803a265a048c01d01210abe00e86c4853f007414f42a5803a1bfa14ec01d10850a6600e82ae850b0074472427f803a22da13cc01d122d099600e88f884bb0074477424b803a23a211dc01d11bd08d600e88da8467007446a422b803a234a10cc01d11a1085e00e867c842b00744654213803a23120fac01d0fd5079e00e890a839f007446041bd803a22f2079c01d01e5036600e80d8835b007445541a7803a20520cac01d1129059600e866c82630074435412d803a0592087c01d106501be00e87a680db00742d64057803a0cca022c01d0add00ce00e803280570f0411b40258c9e48ca00ec02b032a0f5c0ca802b042a084c250868f026206540158215042e009416d812d003a1d3c0364025805606b40968284803b00ac10a82130942065438881a7026200740128057202e3ebc7eb9021013e119422f8c0d08564044087804500de467c8d341ad8056085410984a1032a1c449b683b91882310a0d3c02b042a084c250870b032904b601582b3025a09f40fa41318056069c0d68131050906b601582150426069c2508195039e06b40de81f4835b079c0e781ad0056085410981a70942065410b893325b625d410c809712ce1a6c35382a7121e08742608f0e843300ac620805683cf073c01582150426069c2508195043211ba0e7c36700560dbc3b5894c837b1a6c25541ad835a09f4159802b18bd06b601581f5110504b6098812c834f065401583d6834707a40f583670aae44a20cac02b196504c617682b2825b24a417382b280db01b44a6410f805608541098fb11fb6090480940fd8a3240ba052c3891919027633a86b680eb5194408405f86ea159c3a0402f9e363e3c1228f2e805721fc10a8213005e00ac08785228057027443f84cb023200bc015805f013a21fc2658301042601d434980a501fa091409640fd842a03f2096d0891d4a122c84841158482402a086d0551fe609147e04075a41612dc35781ef03d648bc22f83a519c614449a98c4118fd017e43f82ff1af100ae015887f05fe007406b807500be231a03ac02f1d25017e43f82ff05f2017c05e890280bf00bc43f821504263cbc78d8cb9048a3e643498f8e805f01d404e887f09960c0417f82f905ca085410986970d461aa49058eeb096e04340878c971b9200bc08a812d0262017ca4d890282630eb41d788e0825b21fc17c88c300bf122c02f4115921e02f4466402f8b92085400e802f042607bc0f5855d074a04b440b85070e260452096c2150426070408acc4127bd04363548c4c820f401c7e882431cf501d643f809d0996084c03a810f0ba2198434b869319623c6c1228f8e81fb4034801848b1d3103de1cc91330cb245e2052cf0f1d2e122c7ea409d90fe042403ac21504260432036c3531145019e33092ce80c305f4299405f842a084c78a8f271d6209141608f890d263e4202bc21504261a642b18c58800b01a426b85910cf2001417c806100ae1904355863b0d3e12e425b920b04f2017c46d881d250a521202fc2130bb6007410a8937234214c438a850680af135c2c88067231a001417c80572332449c030805f00d201b2031c8db00c501b6179867900da1ab438c86e524fe3122036c4b908f601b463e80a480db236c03a8c4880cf015c030800505e619e437b870d00da029403386ae80db164400282f305f2015c38486f700be01a426186a504f201b42b780750c06100c624809d00ee449c9614075822a534c113406d8426009400e807480af19e4002806100be0bcc17c806901ee1bdc02b8c510e421b9493f80fd09861a9413c841500da236a07ec6af1af2233a02bc0f700be135c3568705096e482c85585070836109464980570f0903de02f84d70b2214a48c691190e3e1c7421286ad0db61b8493f88cf00db00743c2405f89ae164402f4061800a0bcc17b82f921ee19e416580fd058e0b3c030806d01ee1a4467782451a2503de320832480db172400e82190426135c0368641013a03dc1c284090a621c54286850703ce47041d440f799d233b41218c1c80db084c036823b19d101b600e802f0432084c1c2806d014a03dc20d807481ef135c2c88529258616d43828195182e479c1d440a59af21aba036c01d0426130c03a4061800a0b3c16380fd01ee0bcc17b82f900d2135c036841b00c21b6c37288db020e1c9c13c80a50d3e1a8c1d48131014202740b2801b009a1424189855f070901860368005059e0b1c07e80f705e60bdc17c806300c21c9c2e182790d3e1a8c39080d518ae04b4286855d192604c678d8f8f04ba3882096c16502610456649806b80aa1432030c00521ee0be407b80fd00da12a420d82cb05e601a42c8806b23321bdc2b781150c02143402a80612521045616582f909ae045416782c705ee0594192863b025a141c301855f0d463144098d1c106b904b627d84030671045631d850d080601d2035c52700d6143464981150e3a1aa438d4115a24e043662486a90a4501b607e80f7000a0b2c17c90f700d21644a3992c300d601b446d856f0a1a18ec1fe84030c0201d604e8c4880db) (ReplayFast.packedGroup 6 0x13b400784e5007602fc1be414b80a6103205fd33512c500ee27685350a82003c1f380bf007604e40af814b128224e437d87450c823d84006871882970f9c1f686d725d6451427b403b89da003c05f838f0a6a150427281a107ce004c00383ed07ae213c42a885710b61fe43f787d3007613dc22a814b080a3d741c392791e2e0c7c12b83d0880b115c2fe842f22261014361809500a607340f481eb0e260d9c2ab873e88af0f9c3a28f6088ab16f41f385b90b6e1e043c1883d104a1bc431a8039070e1b0c21787051ec110be2fe91132a4a1ba21c3c3e707d23da47ae83871f1500ee2a083e707da0fa41f586cf0dae13bc01d8ca31da61fcc2cf84911daa02dc22a931b12710f5e27280070b7216dc1f491330e524bac36784ef00763b4c93c8ecf04421eac41286351db20e1e22b8786817f0e3c27280bf0e524bac36784ef1292057c1ac892c817f0f9c1f6884f10aa1fe405f8921074e0e1c98d81e90a4e25221c3c0cb112502fe29a899d07da0fac05f859f11261fcc28085708017004c00583af0306100a1bec37d181e267429a8994801f13b4007858108de117c2d68387267202dc21781fe870f1604237845f0b5a14ec29a897d070e0f5c2e385d10c8208e21ebc4bf07ae025c6118c3d0316061c14c41ffa1fa07b499c887711ba0da41b380c7018207fa15bc2b703d917464b690fd017e24422e3cc9d017e1d3c2e389188b5b14f4452445f87da0fac0e9929d08bd149e09c86d709ed11be2c083ed07d611bc47d81d30fe61efc407884f10c21e8c2d2931f239e12fc33080db241644cc4478ca7123911be2378971186e223a237c3b1111e11bc2a1898d194a527c4a0891d069e13e632c8cda88df22e423785ad131911be45c888f0b020f9c2a08981012e13e42378cf889f30e3c1d883ed07d61fcc3df87cb109e218443c872b0e6e133c32082e5004911be00580070b7216dc1f48cff1836115c0458d0f0eea47ca22fc3b708dd0f5e447853511190e1e47d853511e90df64b8853512d9003e007858107da0fac1be81ed21fa4ce48f38367070e02dc36793550e52213c3f981d30a4d0df600784ed12a615041be818d26aa0eac1eb841b129d0f5e2c083ed07d20fac29786eb0e6a218467f87be815702ac0e292bd008e00ca1bec5410b02117c1be815f07ae0d540e3817d10e20edc20143d7a16e155c2ac882b07ae13e447843d78b021cbc1f683eb03a60edc3df88610f461cd4375852d02fa0f5a27cd31b016e057c2938359018a02440e6437d8b020df41f683eb127223c497581d325c50df62c084f9101e213c2d292eb097e238c20d837c88bf15042e1852508bd13e61f683e907d613e222fc5710b020fb41f587f30f7e213c43092eb126a238c49c9373108a117c36786eb069648b22e1c15f10564c6c14c818f011a07122b8c1d311cd14062e1935702ba054407244a5901e13042d2400f89da003c2a384a50a86254a1f1c7350e6e1bac33083e289f31fcc20d8cfe894b16041f683eb09f2074c1db87bf10c2129227cc8e70166253a252c5710e6902ce2ca8ca509ae15e40ea80b321560f4c28481eb0dc20d9c1b783ff09f244a405781308167165426b815902d60d8c0598131006610841a443638b2a135c2bc81d5040242b43dc813106ee478a007c501001e226c05fc6590949003e276850110d216041f3800f000e0fb42dc83e907d609f41d38ca7293e032c0f48559116a04e42a088af06c61fb43fb8491091e13dc05f864f0ef2209417f84cf0c82339c08e86b3095e41ca1b1c3ed07d621743f9836318ca1cd2280c8690b020f9c1f683e907d612fc26088af08363db467f8f550fe6213c899889b194e527c06582ff0b6a49e462244ed8a0213b427145c9874e4aea2e1c18d26aa4d5c0d1837106ce03a41e994ad053113b62c084ec8b5b43f499c80b7085e24722c9c82f0de515c6375833088bf162422f456f877a1d2c2554511a77e06f2280c50112c64bb428893351335144628893351b0623ea2b3c2ff12b1158e0c6815f12e5157e89982e92171157626f819102ae492a2a7c66f0ac914462c18510882b0f9c1f5841528e907fe25680e5045607fa299c0e50f1510be1f383eb085d149e1f383eb085e2372275c3e707d613ac48840e581d203940194519877e03cc0ff451187da0fac0e990b08a03138c2bf84ed87da0fac68490b089d7196424944e3a5da2572270c74f10e512ae18090f089531d3494c41a5834a3182252c3e707d61f24899448d909a12bca7f446f8806118e28e8c7088c30f0c0fa445f83a60fb41f5932d2a4511760a8823288b70e341a791e5198510ce20d820b1bbe4e2426e84df0d1e129410a8401037910be8998659082b215c3f78492882711f42348471009a04c2201c1d307da0fac2aa87a903f10f8e20d91c9275d0f5ea1481f9075e25e21e4c6fb23190eee04b81c486fb074c1f683eb0b122f943df80db0f46473a1bac41b17c90d262ca92c28677165c3a141f38ebe07ca149c29310f50ce66048af121ae2f4a19ac98915250cce852885d19790cbe034857903aa106c197433180d216442bc81d509ae14a48c6832f884a0c948b6847b08fa0072195c3eb07da1efa0b7c54325d605bc42c854f0fe20f5217bc3a7019630ca16ec07d10610b6e0a8829884a709041298fdc85ab16042c18b3e859f)) (q (ReplayFast.packedGroup 6 0x128c2d1880f1022206485290a90fa6282432081ef004a081a0f7c69b0dd607bc0be9429139907be297869908420a140f7410794121a741d385810d36168c3758811103242a43e98459020e189c10383b110f20e3ca3a82e5079a193c86685e1869a1782012c3b110f20e3c11c82e5097e0092103ca0d25d627da083c7010b2a0e9c103852f0d3214b41b983bf084243cc2e3863f03e2012402a913b020d11663618627074e1164a3e81f08d871c042ca83a7040e14bc9a9869906e610842e381f1016a08ea34ec51102861a6c375860b8c16463234dc68113fd05be0b78cca8c330e9c0af882b0c311a662ac925a82df4b5c8f34143936628744fe8143136628740b789fc8d270ec430d469199b223aa21fd343089610fc82b468f87620ed45c643efa2760de4a9883ee88b305a422c4627818a189a33ec63514e911660c9819108b11936891820a8c7f156426f864c8c7318e431f80448cdf108c37e852e8cdb151c2a18c028ccf13742964635869e2eea314c14302dd189e06681308ad715ac29446218ab602d230fc4dd0d9917b60c785ec8c3b15043b3461983e2171e06285c68c2f164410593490a510fc69e586110dfa19c41f84611832a09fc31d93b68017135c005460b874e156426f81ef07a603340bb46078b4a06b4407460390ba31c4852909726e651d435d85e90021164e307947526e6194436885928bfb0d747a945f5871e32322f8c071040103ce2ca83bf215a44a40c880f287cb13041f245ed831200ca2f3d3bf0bcd17ae8bb818f1bbd179e0af882b26360314019818f12e501f61d3857903de01f41e94285818a0a122f2c85d0bc7130c1f144598262177422c45118aba14422f0c2eb13d1176e2cf85d7a6aa0dc49ab818d01ea08cc22e93288867130c21942cf871a0b3a2e8c2e50d610b3617282cc8b8f033401945bf871a0e245654519871e09ec6d54059877e09c41d3859f00b21464079822b27ae42b202cc18702a201622dec74f261116e642e88450e6e1aec30788408b27164c33345b78e8a4ff22d6c1ed0cea1d141b391f088bf0ec422f459f874e52222cdcb190dae2cea2b8c0c50ab208cc11581368aab0e7c1ad942485a71e5c169452787622faa280c6d91072138a27fc3b1075e2d02020c6bb0de6201c2714007800e010201ec0070079053e003814e827b001c09e4015800e005227bc0070ec90046003801089db001c40244eb800e16fa271c0071005124e003876089231b743718214891b12dc25c93cf083e11ec11a810f290911be1ae871c88bf0eb45d7445988fa4f5222ac74f08a9115e3a780e088ab0bf42e944038e8a100a217c3bd0e924c4a109c5970e7e1bd4109441786b24872012c035004a22b2202c38f080910561cd840d85d644ba202c2eb1919100e87a86750dea262c0ca827f0c761aba1f6c2eb079d0fae158867521ea3e6415e82bb1d6e08f479743e985d24bec40043e785d220021ebc6eb0d9e1c721c3c3b906fb1d3c87843458f821432195c795109e23dc9bf4329800e16241db8389079e1f2c42e87370e6a183c9fd897f0da61b5440d42578532521a003c00704ae258a162c795101e213c16240079b06001c473431f88363db214fc5f3053d001e2718583000e07441f683eb073615543e2832b0f3e216440882c583c64e342d24257800e0e6c00384e304ae1e7c0f1858107da0fac9ad88110b4a07443e2885927190a6e9c693ac84af001c27181d107da0fac2c0855484430d6449341ff8dfa1bdc02241e58762119a0d6c4d70c2d05ae2c292a8829b0e9c06581f080fb07940b58363009e06b403e8348800f4bb4003895c829722fca3a40bf9c46397417f8c92800f001c464403ba6a6338a007c1ed06ce4d52005c331065e4d24105400789da003c003803b001602fc2a1853d132a0b844c640bf917622d417085351171002e01d85bd0b7202fc45d88a9116a14d445c86fb0296225c2c180390de21e3c005414b8df6309205fc5430a7a26544b6898d0df602fc61288f4817f0fb41f581d30b060ebc3f984030f9606aca91403b8076229429e896305c2255a01dc3e7007602fc45d814b117214ec0a688ae817f0f9c2a3853d017e052c4c0814d8e8a03641fe8f608297166c05986fb09ae123429440bf930e02cc4ce403b994a0fb41f5803b11fe22ec4bc894903a6160c1d787f3082d00ee652803b07da0fac0a581d30b061fcc3e580bf1149052e44b853d11f502fe29e897112820d3ca91403b8df60cc2009c38f06524dca006c3c30589001e01d84ed001e0034652815f0296068405f83150b7a0f9c00980070b6e3b447ae814d09fe20ec36c414b89da003c01d800d263602dc652899502be0e9418a81a107ce004c00385b70d9e052c67c8ed1029a13fc3d681ff26e632ac4b6891904420ef4785829b21a507fe1f383ed07d6213c42b87f30fde167c248400d87ce095c36781ff132a1d147b0800d080907fe1f383eb21fa327499c80b7063e0d1442b87ef092619640ff4345a6e632ac488431f87da0fac0e985830fea1f143f7885926e613aa12bc3ed07d6095c87e8c9d02c24ce48f3850d016e08bc18f897109d625e42bf853b0fda25a43f983fd03a60364476431f882a196448489210e8a460a12bc3e707d2265449e87451ec23db493c91830eb211648758522817f49e41ac83448077) (ReplayFast.packedGroup 6 0x13d637e827e87df0d649e58c312a6a0fbc37e861087df0d649e5831f8e361c7c371863704fd09d60138107003e09d403ec641077e01f432083bf0cb509d6013810706b230c4a9a8225a7960e8c2c886110cde19c42118e01031a063c8bb87730d421ab49d841ef844a18f43734107804e0c5413a831f1a46041c27286e51f3a4cd425181ef0432287c7ca91ed0bd23cbc1f7842b0c823e3c390860d19ce0d2c41288370db20e3c35e83cd0f961f443f987f1090216921f7c1ef23da4f2c05084f501e507be37293cb03dd041e18f8f8704ea007ca979555075e041c32087190e3e0e3c367834b18aa26f2083c6eb0df6041a18fc027063e1bf41f78421a79602b4079861107fa02821f7c31f0e1a1bf401393cb003e02b413f86112866454c90e431f804e0c7c26b918d03610c7e13a8027003e06c432085910836130c8e483fb08d212cca828697084109d6013851304ea1bac37d83ef1f0e041c3728f9d270a3cbc288842b0c823e3c3068ce7104644fc642831e8a231bf49c280a1279609fc27ac2250a45041eaaa8285020e21121f7c027015a16541f781930be109d6013827509ea263c7c38a1f0c821c6437282850b02041c2f144f584ea009c32083be87df0e8c04c93b9290601241f743bf883602b4191c4c3240a17f213ac027279606c47c395550dca07be38c863b01e506c605080ac82ef1304500417389ae14a4040919881e701a413f4095804e0e8c00f8595012a09c41df82f301e642b48ca924907fe320204ad3cb00d2184413f9385044a0ff44d680a1015a148a01bc3b11651009e013800509ae07bc99a801f064606c40b94027803e02540f793350bce00dc27a841b09861904238802704ea05da013c0270a5d13d600f8095266a179c28884a30b22178430e84c10c7618dc2d2827f101e137464544a58d9e4dca04ac1ef003e00dc0c68095003e07bc01b818d0cde4cd42f0861d0c7613d431f403782ea00dc76f40958836130c4bd942327da137c04a81bc83df007c0f7869d06474cd41919345139e1166508934b035a12945054323800a4cd422c807d09461b1436686070daa06b43ca87cb109e4264399832326e51b564e884c1298a0292303c9f90c0e272a366c9b51382181e26086068d8b128c4eb89c513fa2864361c4c10b4a204440c87d30a3101f600285910836130c320807d28e611a41fe821488b3001499a84588d3b07bc21984d7000a4cd400f81738d36462437589ff143e0fc4504858125e221943e983cd0e6605ca34dc45913ee282c4d589bf0a8e130461a4459943e26f44fa8951135110ce20d84c30c8217f41ff846883df007c2198459266a196c0f785e68cb7164420d84c30c824fb4234809508420bcc34b807c8867116432d818d08664cd400f861d8bc2179c34d89f70c3a283234dc5e1098208e22f3c5e71439196e0c6866f0e1618ec31fd18909ba09fa313cb15165a18a451c4619967e2c743148a3e88b3164400f84590836130c32093ed08d201342fe860b8c16108693c91130cba1082305c6970132377c03c84b688434824154916f084117f6261841b0b2210cc09880f52821152e59a85431475116600f84588363135c4bd841b085601a4272851311ae06440c98f8721ee3db48818f2f22ae1f9c883854b0bfa06bc0d88edf287238822f5c9bf287627da2f3c9c521ae27f22f2c5830b4a203c4b289fe8bc3270450990d713f1176e0ec941688b305d422c4511936a272c86b89d288b3555401b8ed68843493425a4037806e270c4d7813f13f50a7e20d93af259a0a7c23843f1869a27d2124ce591fd2092480a42c78d5a1a9c72e42a585560aa402a85dc840f160c3d0401fa66a007a03ec4c3083617aa012c3c30cb6197415282c70d16351a00fca09004a007c103807d03de31ec0b7857909ae0fc400589d10a8e26821f8c38f0762160462e868105b22044375834b21524dcc367850724861c720f7c1ef07e101f603e8025003e176caaa83f194061d9c4fa42078b02009400f8a0b0982169440890a9040e0fc400589ce87e300942c0801f141613042d28811215201f41034025804a28220f7ca030a822802059c17d01b60fc2012c01f271627fc2f3955518ba20643e983b1071e07ba00fc3a7004a07b450480b3003e05dc13a8459139909d6375869b0b02211443187f10b4a2184854937328ea09d40e984810f8a139c501427593a64bac4e541778b02273c10383b70bca213a00fc025003e05dc0af841706b21bac0ff884504ea218443290a90fa620ac0af83a726e651d443c86cf0c9e0b948e982ab018a17b404881c8803f00944e7801f0dd605de94a947d0c31007e2c08cc718e2036c431801f06e902ce2ed802594120094059800b139902ce0598025804a552414281772a5e10843758459a6be0ec42c0838f285230ec3d1834b21524dcc367922c8843074c1d88581071e31c48c7886110c6219485487f10fa651d49b985a5079a12040d587bf09ce26ba142c9b30a8628720bbc2850c160a140129549076216041c783a70dd61cd4430886521521f4ca3a937310f20f3432786cf05ca10842198627032207a4154805502ed10861a582e50e42512c2f04285804a55242888459076216041c786eb0e6a21943e981ef879a0d4c4d4410790ca1f4c43090a907620e3c9b983cd0d9e0d2c9fe4025820e))) (q (q (ReplayFast.packedGroup 6 0x15b699a8009268a29fc51c8591076a12ec2d282070cc2203c06d89ab0abb132c7758c8a8a570d4ca91450f8b0613ee2d2812990321f4c1a440df875e160c2d2880f214a07e440c87d3102242a4a5e80df03a630441c787292a460ad43e386bf063204a21f9c4cb01b612dc879893107e5137640890a9086744cc5af42ad898a4a820a1c19103260a62004c143001227aa0fec9d90a1e27ca004c0090286028c0fe82830f9a1f4485487f128ea16942c0865913cd0a0e1f389dc8013050c004898e828707f40a19497143e0a0c5a393670cb20fd455b8cdb0b0206c433e428383fa050ca4b8a51143e0a0c55b81fd01de050ca4b8a5105fe132c1268b97172220fc33092a10a5d0a0e0778595074e032c0d880a103d2137461c8c23026201543e68373055a42a4141414381de07f40a19497071e132c2958433036219f41ae8f48886703bc1c784cb0a562b646178b6886770f0c077833a828707f41d680ef0b2a525c2b6838f09960bfc295814309ae527c03484fb0aba10cc297866b0d1608d4035831f0cfa0f343e887f10b4e151c5e4895115d1050e17f807d0cfa0f343e887f10b4e19b40a184208adb525c0fe80ef071e132c2958a74863f02b418f809e80d7032403582a88a5f01a426b8ce3241611ec11a8507290a4a1494986b280fb132c07793cb00fa12dc95084230a5d01f69e582ff099619c403e82150c22065431d840702861ae21f9cec7206a12dc15c90f3200101ae886806a83fb07f45c6433b8cea132c1f9833a83fb15b40fe8a110b020fd42b680a313bd17861fa8a468adb03bca4b84cb1872308c75783ab03262f7400e84bb05823c822afcb7326ce2b8a2aecec920060ae481b452f8d221842295c83f191a198415d82bd096e43cc75c45119976330c5a9450f8b020fd226ec61b1709126e1d182d2893329049b38a2288eb0d2c1b1c2e505a50d261758d14865f0fd44ef4325899e1f6a189c38f0abd0b4607380eb04750b1e23a84b8847b01bc28741fd931e525c00441e18af216541b180c70f7106c62ca855d0362031c06080e5026208020d8c5950aba05a4299813101ca02820b4c3a502d207a20a1c41b099603bc2fe849b02c904ce04d936c814342b41b986210f71026e9e586e30089007687991030ce212da004c00908360072004c1b103c2002400ed3ed09860c8c9d5924f2711002619281e10b22028c0049335003a4564a4095052802026c1e2852b0a5e15642b4856d09ae1b2c40b83a9070a051416882c709650076004801d0932075c99a8325014251b434d40a189ba0784004801d0d4e03ec2c8835d0a2208f488185c10265007600484dd03c2028416b801d069214bc30340a183c21644259861d0ad2424c2da84dd014651cc8e484fb1c02011438580a126c21aca00ec0090146051426e81e10cd60b5c0c881fd01f603d40eb9335064a1644a398313070a0ea400e832e801307842c880a30c4a4cd400484bf0d2a1dcc295817d0bca52fc4eb85f5139d00260f0849b266a18942c884b7243e1984295817d0286178400486eb13a2463c50c462583c2137450b819309364e1428843238c820c8c9f6462397de18a45de452f8e1a14ba30ec70d2391181e05180a0865f55540a186071e720aec79141e1883643cc26e80a3266a0d74050832f0d3502860f080a11cb91786198869a8b770e3c16c41e18e2e0284947955503c1050eaaa86070c46050a00ec0690039137618180a3803e028c26e929a89f71644085d0f30bc2082a051c01f2572137400f82fd270a042c0514497884201a42c884d703aa15e463d85bb046a141c285877b244e207c2f984fb049e125c358410b8842042a306c9b30a8e2862169d0a905a5182e33092a08a2314440184607934a27c431489e88be3013488942d3a58a0b4a2f0d0f323d516ee393941a86430c84398456b8e4a06543b845298bda25ea291cf231e72091c7a54511a90644f227ace5d21e611c21dfc379026e177218fc07300ee4b0a0f9c1f31f663f7c1229038849f135c35b824f0c4a380212cd4490555093e35c805b043208d438c42498492507412f83be8487405c81c824f1fbd078618f824304b104562b681e0821b043408a824f04b63eb208ac1151fa513763a7801e88b31b842dd44258e1e1ae2210c5910c82130c20d86b70d7251cc3388194880348a43bf410b8142042a1dfc2471c6d0c7e1218e38844b3c6c9c282411e5d02d601985c70169078626e86cb24a201120e7c1ff0d924942099d4770e39041e36585290a5a1094099409588a6111c730407d8ce2085430884010d21007e083807d139e160c00f933508b101f604a801e804f0e6c03e401f803e041c01381cf06b20c7a0e7d5491f0d007e0e7801e80fb21840f08862803f0efc013801f02ce105c9e580f2803f009c1df801f044a0d6403e9534877f009c1df806908410fbe1ea90e918d10efe00f802707de19042c880ad0986106c1df8469009a182a1f7c1b1004d0596234804d08e1041e1f7810702ca009a25ec6b70d6a18dc0ca4165a796337c0b282f3000a09fc7c3831f0c6e0d6435b84c32aa90fbe08381cf804e007c66f93cb02ca0bcc138859d0b220014056827f0af64e6437e84230ad6472425e85db039d0c7e13a93cb09ea0c7a13ac6e30c761c82083c107004e4f2c1ac827507de19049fe871f0dc6) (ReplayFast.packedGroup 6 0xed400481fd0e9e0c0425f80f3074243c49568f4506e6041ca47938f1e3608fc797410781961534155944d024103ce2c08009060207f426084bf050a0b2c0798a8f15f60fdc43085e281e716443a784210a96093c31d80f327961bdc36d81070c3d0b2e26084bf053e0fdc1658a211556150c0098aac85971d3c2108ad0850b16043a783010982168c45688110cc20fdc2ea8ad083fb0b2c0518009050a07f21f1c811215244cc5a341fda7ce07f2142c2cb00120b8414283e287f745c40f4428587f61834009828487f7028c2c083b50b4a203c42e85e307ea550a1f1c00907931d3c7c34375a2662c0a1b0c4c528450d1e1ce832f86ae0b4a18fc54717c50b2e004874f10f90aee32e8d708573523c89e42218442095e4988ebf05763ae2126cad919762da2030c85d214a16441a3942918e215a40304221a06a400415c8ec6816b177405a41f78036095a0f7c15d08b907861a7836083ab19740f741ab8e8a088201bc3af006d05960518a0482531d142a74103873a10ba080c071059502ce1c68c5481330ebc61d407d83761ffa005c39b176d002600484c10206026403e810103c202cc094816503aa2c2400581ab157107560ea81ad0f960d220eac4d709820fa457d82ff03aa2a641988579092e032c10c8705063d07561fb87cd06910596260868118ba1bac4078811066206b41fb8a9882530024081809900fa078405984c102024cd419184bf0a2604a45848ba3053e150c85488ad0b261a02094c4c1097e04a42a1854b053e0e3c1f48c7907ee4e34a3a8b7515ca193c24382ff01960aa488682eb1d3504a60948c5c81674cd419184c10b22144c59c8ba707d22de459080b306624664574817d02c902ce99a8b390cda07549a8934f0d2202ca0f0d33509820c8c25f8a5514762a140e98583053e0e3c63c83f70c2a4dcca3a8a2b0902002c3df84e71501075659c866d1792160c12641af8ce21bf42118d2882cb06ac9a7407d8132002426081031b0605940ea8101076201f2080c0a313de0fa44f0407d9b06075426084bf01de01f408081af03c20fa49b38ab8835f13045b0410181de160417f949f0a5e0e3c33088ad0e6e4aa443081af0f2e4264568407d8b0201f45c7838f0202150c1f48b74820344b41748b6080fb03bc2c0807d03ee1f2c3e8885d0fe21cdc1ea86610202482c65341f78c362ed20eac4c117c505962608a6c82032f144a88ae48133002408184bf083607dc04c83230c82004c2348165222618042e085f9065e07542c183c906ea150c1428bab07d206ac080895515d90f269a8893b269d075620d93ed0026190419181d50b02178c43188650fe21f4c1ea83491615075658889d7167e0fa404785431606440c0ea432f80260c8c25f832f0b060f241bac5e306ea218c06d94b68793160c0e98a5b15120e3c175880112fe4fec8bf833d8f9a120427387be865f0c8c51a8a3f0b02178c175912510c90c8e1d683b1075e2c4218fd29f055106ae1c783f7124a36ac3d181ab212d0a961c682d885430fdc3e6424d869e0e2416c4103849a002408184bf09822cac5cc8a7707664cd45f9829f21520fdc8998adb16d6002c50786230d2231d4059934e853f21843d18c71263e50a48e786eb0cc205f406d803a849b002408184c114ee282c19d8bf321ba130450580ef049a2b6c0d881e10c4509362608a0b06762fcc2c080ef097e4d9c1fb8b6b10c2204417f873707aa19842978bee83ab0bfc0f941038026106c9f68009097e190423485f10b82177c93c81d5049a040c04c801308364fb432082a1053e150caa48bf9011e2f94881810922790a7e20d842b0a260a7a150c013268a2c1c5998b2d076a0f5488f85e2820712fc04c841b14fe26ac51c864127da004c5f2861702ca040c2ac84df102d075620d842b001212fc28981d5049a02649a2864127da004c23485f10bbe0a7c2a18bf917362b741da83e307ee218214fcf651ab23df48ce84108133164420d94730df60f2433991c907f6137c9d7829f00f219ec31c81650066039c04c424d801207de25f8069883619049f6801300d20c8c2348165101617c42fc945883ab294c514933514fe004c2c083b514f2009c2f141cf827e0a820b9c39b067a2042035cc75115a036c30540698b2a106c32084b50826508a009c4d70b22106c2618641231a51cc23483fd03fe085484940098012144c99a801300d205cc03581ce8083194432a8040839f2c441d88581071e21242d2417394b628d41d88581107e52f42d2880f1022429485481f901bf0194301406b8b06169440c87d30a5501a65c68013865e037c009858109f5004e19780df266a00242878012803f0bfc0658d6880270eb41f48b03003e0bfc03481d501960e9c0358619163a135c2bc834f0c36052c0f887d10c9e04e40ac87f105560aa400982a50b4a0dcc367857d0a0e05cc30081ce80d74e2c59f854303ee0d22034c3e91606007c17f83ad154225441268b1d167e4f2c37284050afa132c03480f31ef606540f7806b063d10161d6838f08190cbe0049335268a15b419784050b4a203c852942902fa0ed425d820701b618143758661099600ea2b6c405076a002499a93450b4a203c42e80df0bc62cac2a38009266a4d141fa8af9003e132c7b74405a66a2f72197c0a3065d037e99a80090ada144c06f8405147d)) (q (ReplayFast.packedGroup 6 0xd3c1c4869325521f2c3e6866110ba42a4422814b0dd60e241e3872922661b3c5bb864108dd052e1d880cb05fe0e241a784bf02964e3432784870d661ad415487170f823a7a020c5811376169441f860f1022206485487d30d2624fc1c7872b00821ca209dc5bf0276130425f83b10b020b444a882b905fe052c32c8aae85a316fc09d83b115960fdc3e6846685730ec41a7895125522b9c33080df02950a161d8885e84ef0d4c16c413b8b7e16044dd85a5107e204440c860f0f2e42a43e98693159624fc84c93e103c64dfc90d813b090a194432a86bb04ed07c64ef8cbb137d01a603489ff00d20014502853d079106a60028a04832f0bc486a41718402182408b40ed81da4f7460c4069800a05c4034819726b206a429e85a3102242a40f885a90aae329c21941f1832e07c4aa58197034a2c7a0f8c19705ee193c395835f185a2c7a0d4cbd9032f0be41c3406982e2001403493590352065c29e85a3102242a4219853d194e155c2ad8bdd0d1e22b433080ef099612e20cbc1a926b216745fe8b9d076a07c45b782850a8e065c5f884cf2266213c42e87370b3203bc61186611aaa1232142d359030907c65fe8b9d076a0e9c065949f194e07a453d8bf50aae156c45686290cc22efc0ab84cb1846502425941a9a6b20a145ec853d034a168c40890a9035244cc57c41a989960bfc06583a7293e04740f482d10c4d061606985a281c313045f8408f98f607c40ac808f021e1774972408f81d6023c08d4069800a0c043a780e103323be43a78f8706021d3c95690f106e601a41d080e10a8e06a40c28e210c82354c15c431ba2662bda079c0eb01e505c6198817085f744cc5544221a6ce2dba0b8c00502e2088461b8ace84432b542098a95034b0edc6164171800a06940b88221130620443cb8bdd0e9e21cc17d831a84432ff4210874f05f505c600281a502e2260c29e88110f2e42a46618cbb04421a3c5c68433176622b417f839b006a0fdc1d186610c9e0fcc16980ef09961acc38b8ec884431d3c43982fb16a105c62c08005034a30dc3478b9d07de4d9c1628bf516de217417f87350e6e166407784cb0dd6198425c920b096e3bac23d90f3044213045f88641279e1acc0ca8235103a142c1bf909507fe05c2142cb33174210345fe41a589b206945f5898310222e5c3cb90a9081a330c1ba8b33163a0bfc1a341a5834a260c4078811214a1e5c4538cc319762c4c57b8b1f074611541ab837118d506965ec8301050a151c0d285a5164a1d3c18083f710c24c7c33085d517bd06964088797198632ec19788110f2e203c85281a528510a1618085a310221e5c6618cbb050a0cbe1978afe850b0a145c9432f873e0cbc58c4285876a22b4330830129620a141f94421a6ce2e02209cac1154210361d98c2c86571f2c195941485eb0d4c66d427789da1ef49ad40df8c9e1e92033c7950b02019a004c4d10fe5001600490f7000a037c17a89a081e7023c08f40df80124ccc002827705ea26cc0518513076e037c07989a281bf0edc2c185a50976081c2f0880f1022429485480df285109de00282771366028c2c183b7148a0fd4079c4c101e5001600293330011001617a8009081a104c251800507aa274a209c40d05ea028c4088411a15254da206c2f5014600242c1840d0b460f54208854714120edc0794411800a278a206c2f50819101640890a90809103640890a90146101689989dc866319e417c80f1066107961c781e487732be49b38a9685eb0bd4004437d87162a3a17ac2f901e219e4265811f023a10149a08047013d09de00483b905ea0df413b440581e20ab2198c4cb26410c96078867926410936408879704990c7e5bc80f10cf20ab2162c39b05890c6e6618cbb16b90b2e6618bba84ef1d3c13b8008851742a48998aa684ef4a6c17a83b901e219e4265827704fb047408f804701ad093e1808456847f12ac1b992ad00d107f665d80bd0515041e1cc8659197602f43ca879b24d21f0c3da831a80d70b9ca3c40698742032c2a694951b21004e21093cb0d2212f43388610801301ac00981fd098212fc004810713de44cc9f390a913e60a7c03489c8820f01ac009827d03fa12fc004810727ce27546d9884f214a08fc03489d6820f01ac00981fd09820ed4079c58126ce0e648998659109e00d442e87350bc61bacaaa8331138101ae009827d03fa130425f80090602041c03593e7174e1d3c079406b80120c04009827d03fa130425f8c370e9e03cc955806a820f0024180801304fa07f426084bf020e4f9c61b874f01e62ce45428583226621643f8831f0b4508fe2c183b303f607e406d817d2845041e004801303fa130425f83b5186e01aa079c41b0c820c9402d94d480d716049b383992266196442790a9006a217414f87350bc61bac54c83310a95004e0fe84c1097e002407980a313b227844d193e713ce0ed4009806913c6271c2a1806a81e708fc0fe84c100120c0407993e7169e2e9c3a7842081e70024180823f03fa130461b874f01e62bcc2108b0881e700240fe823f06021d3c61b84c1097e0edc07983a109564ab41b9938f020e0ae43208b48847f07f40048c37047e1d3c1708301097e093c1d090f1255a0dcc0838b68849f0b84260824f16062acc5278b790b06004c1f78b7c849f1d3c17084c108422f8a11fc009186e) (q (ReplayFast.packedGroup 6 0xea41f489da87530e141d48563074a28140f6838f075a0f1c17489e3080a29221e3c57f225a14d450143a9870a0d641d480d90e8a09d21d4c3c713da0e3c1d683cf0f9a1e5c85483e9136e279c9d6938d0be90e1601789a8848b0ebc2ec4237899e11ca0a3c4cf08e103de1d0948e80c70f2c7d7863124424a3472e402b85fe2d9c17c830105fe00aca1a806280570b9417f830105f203dc015834d07224bec0a340f796e2087407b8b70821302540844235843a2d9a03dd0f3220601ec25b40178036005c0cf402ba92e0c04015417b8e8a251c0d390f4812b05ec04a828482f71104226844f1cc904be73994f3087639a2084c8851ce100ae08486a9005618ec0bd90f48213132c01586750e8a1aba07bcb9f04d603da031cb5b17120c4c5e0405f9602087458d402b85fe017c2e5868d05f21a8c015806303420d72015c02b0e79018e17e86a30d4a1a342e5856500c61a7c9888c4880bf0bfc2e5868d05f21a7c351931100be15948a682370332429c77f8efd048a3c0a02fc6a30d4a1a342e5805f0aca0734031c097011a0424656405f8d461a3402f869f0b961c8c210816107521c7c3909229025e140c11a84fd00c619242b987390709108639085f7080109761398032810b20ac042808d00dd0216061882b0bda4e14042806e8403025c6374137a6ae20ac07240e9845615642ab912904020dc407480e504ba04da20cc0930455104e3ac8f5887f70be433c888887e71a0c39943cba0324a3c7d74147879621441d88bb0807b04940a3803c858316242c3428984d60f9c9ba82888227045c0498112857f025c0e5426989960a4205ac0cb01ca14cc0c580b484cf03ac019421f898a309a08bcc3918460dcc0c3818b045601bc9724113984603bc0c3818b011701bc08b401585da526a003c2eb071a16241d883cf05ea1f2c3e687cf275a4264852885d0f6202e405d942903f64c7c638812500ca001c3328663057e0b0424980150eda0d9436084ed0eba087c1a6826904ce18cc0454105820a044c90543efa63600a498c940b01820fb6046803287ab30c41ac809721650216075808481e7131407943bd82fa4e7a139c27325c9083e10782110f850e1e9c6848325c50dd661180ef187e482c911920286bf196489984f310ad0d263a783de868f19dc42586f91bb508f62658c2301de06440c9823c866f0664780417b82f6069a083c26b020d00262c481d30012322a197c63b0cba1ae218dc39b12950bf69768a7285ef085425e42f587621e543cb8333250507f61cb826b0cb20b9c0fe40bd817a4fcc65d42f1869a36aa168c3af0cb20bb44bf414b8362052a165c38d1e7a3cdc1e7848b0f9a1e5c9d642b9899203bc08e4285a0c6420c2248e72829f04940a742778fa6548a126c34d2a4508fe3e683ec84430bb468240b1876a02c43e386ed0dde0a12109d2c906ce43d426586750b2e12dc84985b5034e18ec19b86b682d303bc2658c23241612dc6aa8cf5010208ea0a5c3a701960bfc0b481e9194e055c2ab80e502e104ee0cc8ef280830bf411f402f800a0104017814b1b061d14964819d0756084c3e687d121521fc44c1813b07d22d92109c213130630b440890a90635084e1c783cf16ca0ba45c941e187d22bfa02bc3a70196015a0dad1331545052e0028041005e052c2bf853d0b46203c40c90a50fa610648f08d8306922c120a5ca0501db132c201406987564de2017c02f00d200145ec857f0a7a13742d1402f81da06d42bf853d0b4620448548069029600bc21941b580d2052c017805d800a2f62017c041261601042cb83a1077a1d24109863b291e0174017414b80d200140a581b50afe14f42d188110f2e42a428882fa836b088456f414ba7ce010202bd1a5109a066c02b81e880d301a407689ff0082360c02080050d0e07845ec40ed82060102034c041000a03b40a58bd913fe06d4343806883c32e342068b1e80d301a4065857f0a7a168c40890a9074e0bfc1ca872b0e8a193c1558373259106d606583a7234a527c0cd83fa82972f642bf853d0b4620443cb8bb319862b3a076c757008101a658a840d170d01060a5804100d200140768beb0afe14f42d1880f214a10640da90f7165106d62bf853d0b4620643e9819796d20f9c5cb40ed832e03b450483a701962fac2bf853d185a168c409879316524efc0f4813902ae14cc0be83530369065e0768635032d03b61d58a1f006e282413882f101d9065e0cb857f0a7a16ea0cbca0517a2527c0f08c0682970104034800502962fac12689828297052c5f5857f0a7a2b641c685a310220e8c13b8a1f032e28220a5c14b0afe14f42d188110f2e0b2c56c414b8a4e2f444a88aee808301a40a58040850b1d742714041808201a400282850f9a42a48998b64850b0ec44c98b6483cb2d949b38ad4827744cc5a540df87d22aba020c04100d20ec42c0800501be14f409d40df940a037c0f287cb0f9a0d4c1d885812152336c2dc937281bf0bfc1d8858106921f2c3e687d110ba42a43f8873718ba16941ea86610a8e12fc14280cb1a8630041c780df0e550a162a383b105d612fc1fb897f01be2b9a020c069000a01040a5c53d076222c209dc38f04ed01065028041098212fc09d83b102962f1c1c782850a862f2c0478b590cb20bd2047c57901960e9c17f808e82970104260813b0b02) (ReplayFast.packedGroup 6 0x28145ec810502b607840fe82ff06b2160c1d682cd05d6132c60884c1048e2b9a0fec583075a0fa41668aae83c3056c1ac8c53216e4c6c60a8085170231e49b986cf07dd056e2c183ad005e056c51783e902e20b14526833301da2a2a0adc58303a60eb41c783e9149a032c26584031a862a2c1758a870c2a48e46148879067a25fa082c22306b2056c54e83e9020a2bfa0adcc5303c104161d182ff05a61f3419640e7871a160c1d683e706561f3400590a50f2e0a6484b409b909e215c3e187b5060a46f414640858e8a19d41f581051e89004e0718067010a039c00981fd0b060eb404d815b09960df414f825d05150df61f48b6882b7160c1d6815b07d226dc12ec2c5066605c20fec3ad000a026c1ac85c327160df41c7815b0c2a0fa44f1854118f227849b986410836130c367846924f24bda0adc9e71f7e2fea073c0e70027004c05140e7800a026c0fe815b01ce09741f18c2f0b022bf4005812887c70fa4547425d96064d9c55041fd8b86028c0add4bf100210443e6408581364d14042815b078e07f4009c00505fe039c415801283fb0f1c9a284cb001316442af829f0f2e42a417d839b03c64dfc16284850011056e1d980050136170c9c580a302b62844506884f10b221743f885e307ca282a042c0051056273c2e180e7152e07f457c82ff0027132c00980ad01260234042825c878f028c4df936713bd0ea61cd858318ea4d3c2d190e901ad0df66298164854b0e8c1c78811103221bc16940a9854a0d2c054436395fa150457d4129a956200204dd3cb0e8a1bec09485650cd2026c022863b0e310986896892f06f9088e0178a3c82cf34d484b40e781ce30c20a7c84f10b242943b481f9077a3182073c4d70b22106c262809708d60ffc294847d01ce12d2071cb85002310ec008852513d502fe1ce835902be16f4a3d8d90802310ec033801106c62e34191842f01c627ac62982ff017e0e8c1ac8b97156e2e445c982d30dca0f1c4309371245902fe2c180bf172e2e4461084d7075102fe6298359157602fc0b389ad130a10ac20b82230811038e2c1838f13d6314c55b814f00161504a9180e3079d091e04b864109e9038e4f58c5301c62e3c123825f04c24e1404b86411c750ea664582c486c7019c21d8011160a2e344f58c5303561d141d48b9101c72adc5c98535029d02a61c783a306c6168a008c43b068210bc21d83e3171a27ac22a8b91075e0e3c2c181d300222d2c5a7853509a64d448bf934f006a1a0445690b100ca190c37780a901c61412008c58308760d640d08457175e00442a08ba5012e190498c8abd004e31c437580ad0e3d115e1c7853505da45fa22ac3590b862e445a38513075e0e3c2c181a1172e00442a080bf00160bb41e740bf817e2ae2008c3af071e160c2d19351269e00d434088ad1022019432b90a900221b449b940bf812e190411b814721e602fa217c06716090f8e1a0874507522e445c983e3149100f61d78583101e20448528797212e07ec01e9098879719040a343a986b204a448285650cd2026a01ec03d27590a6606b81fa83771304584414f87460e3c1d785830b4645fc15284751021035e032814f2175019e0dd8c3701ae019c5d941bb93ea035e14c83a906b203a407785991872132c61183cb06e20d9c20c91ab01ae4a0423e81bb097202b413a84911e190ea6270806713fd0a6603384e1047f00bc53540b1876a09ac1cb81d1189e22b401a880f1022206433186570f861e5c33f80b1024e42ea033c23f00ce0ea414c949717150a66033823f085e0ea414c81f715690a661d8858100ce08fc21783a926ce05c45a282e5022507de07785991872308c1b3818703160a640fb80a1046508fe2178067075208fc22a4421899e108205ac5c9194e167c0a8855b0169115661184cb030e062c20c8299158508fe1d4842f071a0eb42658419016e4eb43cb823e883330e41b98c23187a4b9420c442f80ce00bc52e406780ce0ea4217843b01d22adc5c983d506b2115422b83a305fe0b4a22bc3d508aa1e5c84c8139071a078c05b83591872132ca7c8c3c88ab20445248b90887700bc528442f826e0012210c09725a50b3e65d8a4c80cf0ea4a4b8066850f0e2c174828682d330bc527406782d20ea4167806687970e8c61c811706e22852167c3a31872045c1b8816304460d6419f406782d20ea403382cf005e052c51942cf80ce0eb4002802f151615fc166c2eb02e30e34167897f091644ba033c1690752019c1e581b10b92032c9df8ca702ae14cc2ab80e5273605c41c782cd02310f2e0178a2680cf05a41d480ef071a0eb417f84cb023a02dc9c781e300ce32a20b4c3a902d20f2c074d0b72636031c06080e887970ea41e58168826f04dc0b18137031a024c0e243cb81de30e4a4e8c2306e20d9c0c583e907962acc5c083590d0a15fc6358b7d102224021e5c38f154e16041d684cb003a0f2c3308867255221841a58c6a87970eb465482e5079e0a84646416987520f2c0d88ca5084219840d88168884300bc1d683e9149a293c525853511590f2e1e5802f080b0fa451043cb985e00bc52243a9875227aa1e3c3a305a620446368b8e875327d41c283a9078e0f2c504436390220d8c89643cb870a0eb4175838f06b205942bf912d27f628b429d86cf0dd648b450043c781b2105c0b184608753))))) (q (q (q (ReplayFast.packedGroup 6 0x14d43b340d7a2662d4a05fca09015b07dc008c0ad0022280a056c0ad21ee435c03340b1908e2922056c0111379026e1d683b115810046a4b809b21ee004461b8bd716c630bc5c8409b95a6004687b8067013650ec1c987950f2e21743e688110022292403380ad08be31da056d355075606349ab83cd032e0d2c2c092f10dd61c040e5809301c9026e61b90f7293a026c56f80df1579004661b8011293a2f62008c1d10afe14d4269801102922d7c0ef87950f321e5c3f987f9102211fc2d0409b802215fc29a80ef1872308c1d5817d15b2026c3d9880f0b4212fc20c80b7154e2adc567821d050d026e42e87fb10ce0a54330840f05bd02160178a36802343dc033400b810a0c5414f83590016004c0338011013602b405880d70a7614d405f8b3511fa04a205fc0bf03560a7a094cb2d185e2a6a06bc3150016026c06b80128207204440c87970fa60f9ca8c40bf815a026c0428315053e0d64005801300ce004406b83410a6a2cb417480be81af15fc0c240b1815a026c0428315053e0d6400580130afe019c00894bf0162061429d853503562cb459a83ad033d02c618a800b00ce021405694bf01360a7c1ac80130afe004405885a314920d0405fc53b165a2cfc59a83ad145a4fec32083d6816320643e983e7163d02b614f852502060a7c1a083150016004c0568535010a019c4e940ad853e02fc18a800b0026026c04280670022275c0588a948137021418a800b0026019c008829f05a62be404d834115f9026e52488190fa604a2042c315053e02b40af83a5001600441d981d306b20214135931b016e026a042c14f015a0c540058011053e277498d8085216d02b618a800b00220ecc14f8359002602b413a8283058e14ec29a80d706822b7457282e9033f4fec36785b681af0c5400580130a6a14ec008829f06b215fc1cd83410766068406b921b0d9e067c2db8bee858f0a0c056831500160044009857f0b46204440c90a90fa60f9c2194283853e4c9413ac3150016004c00880ad04ea0b1c29a829f03420a0c1cd834117ae067e1f390c5033d0b1e2bf85a310321f4c1f38bdd01622b3a13ac3150016004c14f82750a6a0d042928a0284eb02b418a800b0022004c14f8525137a02c450440ad862a002c00883b3053e0d64009857f0a2606840a781ab0e8a4f9c13a853b0a6a02b45ba8aad071e4ff406b84a484eb0ecc0e9857f18ea09d406d8b6309a6165c2658675058e42c20a7c3150016004c008829f05a62d7c1c783410766053c30a8b6885a70a7c29289dc85070a7c1a08ad284eb15fc2d188190fa60a0c4ff422187ce4dd414340d7909e2164852876901ad067e1d785830656005c4b240d783f2005e85281d303f6083c06b400b853e0d0487b829f00160e940af8359033e170c17c8017038d067e87b819f1399085e5248b22833f0a7c005819f0aa642da0cfc19f00160a7c05f89fe833f0b444ee414f8a6a2d8a056cb6d0a6a2dba013c9c515de0d84574400ba1ee08840058afd151e271c0ce8b03004e14d40568362804f1604547839b0b4600d44088797215242ec0f1819f09d212149ad400b84422a9c1108b6305a60c5414f81a10562088410b8275007a0ebc2c18027001614d42a0952306960c3463886eb029e2d82186c31f17010b4e11089dc84eb0a7c13a930516bd09d631589de842f08845538315053e0b4c1e082b103422d7c01e821705f20d643a2884b1d4e09d437c85cf0679085e4f185350a820d64502821713c100f61d7839b0b06074c2d19351269e20443cb867f007a035a110d0f7053e0c341a39367136a4c1454b819d04422a82130c581076209821a3c30d0b06061219ec3c10e8a0d1a196c5350a822a740a38a9886430bb443c40ad853e0be49828097064213645a08b2f09fe009c39b8661015a1752190c147053d0c369b38ad326ce15044de8ad1053e1904267809708e611c417c835924f243ac250430595be2b6c0a3c641012e106c0a3414f812e48b40a792f285a70e741aa82d2842f4f2c37d8e8123ae085a13bc9bf075e264a0cfd21b19562a3a03fc2771031005e00b941906e20c3400b819f2832532c03f91b085a71d2ca1b42519fc63944128903e859f066477c429f805e0c5401c833113510a6640890a9051b44cc522425d800a0b3c5174145828a23ca11fd23f1021088e01783f5149d0786386842483ab10e483c41a784be098c7a640fd809649f2073d03d01fa411201dc03b145d00e60178039128626a202dc5c50b821c0a01cc01301c600bc11f822300720a340f0853b071e329453a8a6d144e31e417a864128ea4eb424582388073019c0718013005e08fc111828d0a261d140cc825d0a76039c77c851d135229b401c82ff0c82133c0ea805b034d039e00980e3005e08fc111828d194a289c45080e714890a360f0828b8a6a29ba12eca1b05d226a40768a44844700bc0fec067146d07861758a1a80c328a49b38a4680774d9c5264013802600ec4a18a048077004c01d8525000900ee03380e303fa078405189dd27ce0ecc2c1800506aa088c1f090a510ba01840fd81f918e2219c06d817d0dd61984879874f06421c7c355803a84474d9c4e2409ba2660e6432c809a83fb001429280a303c226d49b389c683c3028c05f800482b742a414f410581260fb2027c04f0395004e07180670026) (ReplayFast.packedGroup 6 0x58444581c50696053a073c03702de039a0cbc03716ca002401b80d301ce0e3c1d7858302de05840da853b16c105be0588b6282cf025c267864125a611cc11790eb1891034e0cb8037a5f600dc1c58dab01a6002c1f840d3801200dc1d78583226619645fd80d307ea213c66d82e5097e42941a5909703f605f406d81cb023a023416d40df8a820fe420981b4806f002c007803701be44cc1f4885b01c61f4c99983211639011e0b084d7008e472a081c4c107f20f942a8848e80231604008405382c2332c8e58053018205bc2f683ba81a70ebc0b34037801200dc2d682d1001e00dc00580d31632037e89980df10b5034e00780d307d202c40ce8b0a81a706741f480e2806f00dc168800f13ae0ec432c950f12fd00de0698103001e002401b816102cf44cc32c884f19b642941a58166836b4d3c16c817d21bd040e004800f0205034e16880d282f706148994129875e0e2c1f381290c29056e1d781d31492134c29a880f0fe618549a888ad0d024d3c23b847900ca183c4b74129804e1f2a069c00f09b2002c06985a5097e085c59d8b410b360f941f49239166e2c341728097235d040e0b091cb016e07b41b5836706be4cdc582406997de2ef40ad92ea80230ec416c4009820605ec0f8801101b6040c004817b001e04a40da85830f2a429403481fa836b07c43ca90a5239e28420bdc1df0022036c004817b0b061d1496483ab036a07ea0efc01101b6040c00480f102f6157c0af91cf036b081c1fb87a282f7040c0bd41a397f2435c5e1419f8b06081c2d283b310221e5c083415f876e0ecc5d0410781c650ec5cd4009820626fc0078103152e004406d80090b061d1417d884f214a4b241d581fa80130024081c1070206067c2c1801101b60ebc0fd90a50f9605b40af800b069a276a0afc1030022067c2c180db075e07ec3d190a50f960e340788519075e42943e5815f079d067e0838197801e2bda083d3670207004406d800f020626d42c183af03f642943e58277136d040e00880db0206160c1d781fb214a1f2c078824d020d040e007801101e2040a083c00b033e2a92016d2eb15a5006643087a3102200642d14011802227749b389bd00230044083802d00124d9c5af400982f6132c571800f268a065c0048ade832f2aa40058ac507220bec0c2c659109e009c01a417b801e0ee2094d36715f100b6008802d020f132c067c67524163bac3a2817b0c764d84357402d819e00b404b84cb0016190411b92d3045e107420f91031891040e1f18a90805b033c081802d020e04a4617838d03a606840bb84c11226001a094c38d185e04a42c186c316f104a60058b55030a2d72083c0e30b064d9c3618b48805b041c094802d02520e245598aab030b13040bbd4bd18520af441f412980162b1c55284c107160ba461441078b062ae455184c107e9040e067800f0646040c1c68107185e2c0c57d8581098204a2083cb1115e62c242c084c1020d040e54c8a8f15222a8426081032a75033e17c821f05f2132c1fd867904fa12dc010847d0c5a033a0a7c17d013104a600794ab225d035e29d8bd4815b0e3404c851d07e5004600880ad15ba4d9c5b640ad8022002c05681290f3e216c86b80d6815b02b429a854100220c12056c011015a160c2d188110f2e053c00880ad0b06168c40890a90f2e002c09482fa815b003c00580ac829f2b7465d8b6c825332ec0bb4027a14a217400cc4632851004600c8011004e04a4073414982920d344404129a1ae2d8a073c00b16a1009e9b38011804e2ab400885410a6a2aac0a38aae8023002c0088aa4804f2b4c0948027005b0e2c1748c29043a0ba4110848b0511009e0948027214a00b2013c129004e00b63e5802c804f425c0be8583075e07ec094838b0342039c0c28a4907ca2af40a79335004d061640890a90369039e84b817d0b060ebc0fd81290716068407385a3149215040a7819d004d053e42e806503a61cdc39a860f029e1f0c0c283092365053e136826f12dd04a61d78583029e05f40fc90a50251053e0058ac90b06053c0cb419f87ce038a0cbc3e514922b1c1b08aca829f2044854814e830b074c3e18307030504a63e5899281cf206406fc7d30059006600780190252039a00cc00f15360cb40078a9b0016006406f85a71492130454e8a990cea0ab20bbd43b16a5057e17580e2829f002c8998aa48253435c9b38afc81cf002c57a93671525037e40890a9066902b654b8b1521ae2cb200cc00f151e2a84176826080230ebc2c18389069a0b62007cd83015a00640738011003202b4502818d0b5605dc0088019015a28140078595031a466437580df13760f1a073cc911409037e0568a08808f05842bc91870a121b848e2401981be00440569339285607b41b484ad06de0d9c0b08579193a166487b81e7215a0064029804704ca143438a86db0dc21c4c38489ed06060854073849f0d6d037e094936701bd04a605689dc820f53d42d240df815a26f205fc27b09e102b6a4b80ad0022527415b81e4815b02b487b80bf01be041c2928b5e820f019c61b81d10d1e041c5c640dfa1ee02b42bf8a1f26ce05c41758b46817f4d9c5b440ada1ee004415b8ab7154e149456784cb06be02dc20c40119b0600440568a02802302b405f90f701be281400880aba6ae06342eb801b02ba02ac0d140df80ce)) (q (ReplayFast.packedGroup 6 0x7f403a8d83007501d65238a53145209ac10e80bc807700cc002802f071200ec24c857f00ea0294111401d803a00bc0199393148a4d9c513401d806600bc00e81fc80eb0014017803b0afe10140b483ad02e20fdc1129274803b525c00e40698e8a0cbc06c401d872a00cc14f802f01de308c61c84cb04d204741d58073016e00745288ca90cc201a453f8a330cfa1df2034c02f10ce21843cb81e3144d011e40c87d310220e545298a23017e296a01ec0330072001426580ef184630e4134856706ce01cc3048037007a00741e983750c82523c0f9403d805e0a2a01bc005005e29c2019c5250025005e0e381cb011a04b2009c009032e005c01b807f001200f404b803300d203b40818bf903460e6c00983590a6a011a034c033007a025c00b80370b0601fc00482ff01a60f2c93c841b00ea168c162802717b100ce0198009002e01a2019c03d006e0024061809701a60f2c1ff83fd083a107c13f812d00661b6c1bf86eb268e42d201ec017007a0024034c0ed17b900f601e801700fe00dc0538513002602a425f84c100d102a62c883b70b0616940cf84bb101e036c330855c814f00f400b807f014e13041fb8bf112562fba053c037076e00f400b858300fe00242d2819f0976204406d8797020e00fe33082ff099604d412b403d807a005c01b858300fe002417f80ed17e613042d288110f2e42a4a32820918c100f603f8037002e160c265803d035a0b1201ec583007a16942d180d701c100f61db880f1022429442e81fb263e036c330920b1dd60c6a00bc1bb006e005c25f800905fe077c123803d001203b400b807f007e13041d7858303ba1e3460180130a6a02a201fc07f002e00f401f80e3029213045d1403d802e12fc00482ff03be091c00480ed05fe005c03f803d007e30c41d7838d0b0607442608bc9042605c416287a30f9a07ec0b682b504421f0a01fc07f071a07b201ec4c1171d005e1d7807f071a160c0e881a1297a304c2d2880f102242943cb90a9212e4eb484c8065024a00fc053803d056a057c90d8017041e1f0c3688493061500f640887972132203c852909721520ebc1c6858303ca486c01e84ef002d00f61d781e50079077e1d7807f071a160c1a594b3267a1df201bc00905fe00da0ddc197001100de00481970012044c58f81bb00fe002408980ed006e15fc2c082d50026435c58e40378012044c076832300fe0e3401b809701a619041e59279083a107ca3291030f9a0f3444883ce806f0c8c0ee803701c61054100801303be14ec29a8b34840313043aa403783ba00dc2608200842f05c41c382250ef906ee004811301da06ec2c08b28837701fc004811301da0c8c10b80c30b4a06ec04b80d30c820f2c1fe83ff083a107c13f80330db60c441bf90f30dd608dc071823f045a53ba11fc3a30d0908dea2992f1165106ee191838d042630c43e683cd079e06ec11b822509822c5a112c38d03a208840798224846f130459c42258f2a213ca20909884430c5c18c91b6842f002440881e5054a084c58e864107ee08e2109c0090f2e42a4a3290990413486c88681390d9e1432103c68f17b90806191838d03a216948fc880f102220643cb87d3213250ec1e68b0b167e0c5c07941f182ee07b617a8c790535079e01382c483cb0e4c40894511031011e02383bd269d077e1d680a880ff002417f807f036b01b4a5740f3876a082204dc38905d64bba03fc00901da149400482ff0226132c0cb807f012e087c10080f30c8211c420e84af0d660a8c14b8195078a109a03fc07f0a4a2b3a03fc52500120bfc0898197036a132c04d807f15722a641c78c79001e05dc1759475271a121c1e78e871e661f2c0648407004e06b4573407f8b02130403f84c105d63cda03fc0e315220d3403f41b595c62b045748aa1071e0bac2608c28832f132c17f832480ff01fc2d2416f8186099a0b3c4df0a51057e1d7858303a60e24a5e8c290b4a0ad4408881906ca42a43e99373063236aa079c20101e601ba0a7c745042502f61cb80bc811f13140474057816a015a086c4c9052101063a7804082070ebc0af40ff8b060b02073c0e3171100e618a803880270c5400940c3818609ca017c1a1005d003e1d68614801303fc9b380e70012003c64e89bc801f003c07fc0e713b9003e00780e71405003e081800900160d6c44f83d90e9e190420085ff001e303c07f805b270a0432007c10300120f643a7800b06b6190420085ff01ce003c0a78a0505c20e641ec86cf0e5221643b4884f10ba0d6c44f86eb13ea059c638943b1389059e98b89b4829f14d4828908d04b63f42081c0e70012002c1ad81030a6a053c1d08a050e9e03fc7a9948f0449053e081854101ce002c4fc90d71381040e1e4800881cf1494004404f809e0732029c027109d011e2c1823f0b4500de3638a98801300dc5af803713fe00dc004800f008e014c0738b2d0b060fd4260814717dd039e004804700a600dc007800b2266196442b88590fde1fc4081814716564cd4265806917e5011e01b800f0016011c1fa84c102ce2f5206fc09701a7190411b40478afe160c5974037806e27740738147008e034c01b8b61071e160c26085a510321f4c178404781ce0e3c0a380d3075e160c01b80090016011c5aa80df16ad039e1c7800901a6160c01b8197029e039c5b2414f812e) (q (ReplayFast.packedGroup 6 0x15fc320802d0762256c11c94530e6a198425f85150d66193c1c38382805b004400e80bd00520024007857f058a009c9c989ce8053004400e853b005a0024010800f138200a42aa89be80531904004800f05e60ec411c84bf24120d344294013805e00e2008c037002200f400985810052168c4088797198626a2014c0130b02168c4088797006a0044009803d0042289c0d280291529004e008803d005a06a4009896114e900f601e801d189e20443cb8153215209ec483921b0d9e0c7401fc03f1e2100f601089bc805b00840098ad8802300f40168389002100b60078021000a28142bf85a310221e5c02e8009215201641cf82ef21aa00b202ec005140a00bc05889ae80b30084041403d804200f201ac02f004200740b2825c804300bc0104029a1ee003a010c037004226a2008c34d00210086007800900b2273400780090aaa008413883a70146004c01a805d18f627d417983590dca30c43428029245a0dc418792d906f500d600e80bd001e00242aa89ff0afe280c1c7815a8043003c0048059139a003c004801d13fe0e2418a80bd076200841d3816104e20ac40e980190cfe42a4194872b0e520b9432786cf068a0a9a010c01d0162280a00ec00900660592007c03713d600bc00e800f186e26a400e92b9001100760108035001e019c0308395076a1604009801d133e26ac162817103a208940798881063a02ca030c0330012059401a83b50b02003c033839501ae018462e85a5137a0744a2987350a2a085a030c8190fa6026a010c00f004200dc4d44035805e00d4009801d000a28142bf803900c201d41d682cd13890186007874f00c101d6009801d142100f6009801d0bcd00d601a80a70073004c00e89b2806b003c0338013003a001450280b11439003e01b89cd007a003c05f8013006a038c4dc89f3134a00e46618a05035a1e5201ac00f007a02fc05080a909ca069401a899e807b00f44f54047815a3d2a00cc583003100f605f800f017a00240b281a109ca26f401ac39b0766160c0e982c5041e0e6c1d9858303a60b14852885d004e50a48e787370e6a313c01a83a90302037433286630dda204432a807f09d5003e00789ea8073004c4f981a51349003e054800f0012002c03a8009005e028401e89a2801f003c05f8c9d0709003e05f802f001e00e404280a1008e269a007c0bd13fe02041c783b3001e009c29d87cb2a020f3a040c3a700ba03140b085790c8231e41c782390e52003c25f86cf004e142c3e584db09e2171c048834b0392020496940bf800a281405e80d301b2002495c80be81b30014502802f007226bc05889a681a7038c05889f0817f280c0028a05149214d44078333143627fa05ec013141102860178013136501fe3cb839302a619fc09e4013817e034c05e838f00fe002c9f3829f0026028206bc01313fd01fe05f807f01a7312c033407f806e067405f807f017e038c069816500eb01d44d3407f805e01fa069c00901a60e3c05040d3817e4f9c4fb40bf805e360c01b80bd0712028400489a881431d1487a86f5131619d4201819504fe028425f863b0ba230a205ec037266a28143a292c927ce021400484031f0e130c29d891a8153001450240a7a1fa0022052c02f134102860b2857f23c21d149f392c908060eac25f94c5225d00860108008810b00bc4d54005800a028c00440838bd6283203fc00b0012269a03ac40d139501861ef8008804301d40a881ef00c200842e340758b3e07d41b883a703d215c41e940618b3205740a881ef037a028202ec57928fd00fe1c9831504361f04410803e80a7460494881ea807f0c9c0a9403b85f2132c1fd80f10cf212dc10f8082806f00749f3803a803b00cc00e8036807b0e540bd401d866200ec1808033053e00bc00e874f008203dc01e401d805e00cc53a803b0e9e007401d8301006600bc2c18a2714a20b1426580270666168c0b99036807b297452883db148900ee019802f14d600f40ce8033005e00fc01d8a50807f03b401ec03d006600bc53a403d807a00cc01b403d806600bc00e8583007a0a6414680530b4500f60cb8033053e0074002802f007a00fc5458a5b14fe29a41f480b102be293c54484c1011e2a1201fc033005e00f400e8103053e018402e8a5f14a602c41ca8a79007e291c0c294a0807f15e4019802f000a31ec047814d14ee0564260816f007e12ea030c03d003a040c019829f000a00bc030807514ca0fa463c815f149a4bac2608a87011e2a0a03ac01d020600f40308033005e0a7c2c1812900ea290c1c7817702b61304531808f14c101d600e8103007a011c030c033005e007400280e3113a29641c480b10652295c172806102f62902030c4cb0af200cc065814d18f60564061808f02de046c0878a5500ee130461584b6807b007401981030b0600bc01e8a5b14fe0b34519403d803a00cc2c1802f007a01745298a2900c20bfc16284cb004e0ccc2d181731e6d00f6019801d007a0a7c002802f14b228bc2df81f0807b00cc14f801d0b0600bc01e8075144a0e341628027001d01d6019802f003a00f4023c395001e009c3e5809a807b160c07180471446079c627401d8066021461b8033010a43dc019802f14d60074019802f087600ee1f48a44803b0074a4f82ff0079007600e802f006628da00ec033005e007417282ff05f2) (ReplayFast.packedGroup 6 0x64010406580da020c03b80851cd5012611391810096048201dc03b00ce0ed4032403b87620eb402f40178282029a00ac01500420124084800f186e004c07780150676038c4a8834f0056132c00b90f71846047403f8191032601bc189803a802f03bc6118143023900566c1800f0116005c0078c370026038c0d8833100fe005406940178562003c0d88c370026038c18a80c90016035406182b1071e30dc05587cb0f9a21743e187972152184c00b820d18c24dfc90d81270bd21afc01e87bb0ca613aa06ac26b0079030e0248109001e30dc00981b105620324061838f01561f3485493730e5617a400b86bf01561f343cb87cb0f6e0844071831518d2035433286630a01035617582c2819330dc0e8801681870e3c07187c30f9602ae1f3803c80934d5c061818d0396071c02480f50466059c13c80fb025a02aca4e817881870634a4e80c30d32321c00740c38e1a06349ab80c30b1616cc2ac849f0415030ea4e800e81530cbc17b408b818603bc17f8c3918460dcc0c8819302624e64045400d801a1722049c34d0151021604184371cf1020e0368077089a10d4736407788a2113c0ea406d825e53cc229843d20e5015602a843f08961b7a02ed3bf0746032c0f4815702de04641d180c3194e07a411d80772405015621f8055088a10b473640559cca10e482d404f92a2039a006c0550019010e159858f0aee0b6c0ae80e50f7100ee01d803d00864b6c4e34043899a1d3418a81a1008615d494c930d25b61584502817f009e080c4b5917b08b1013e06a8ef31cfe14fc6f24043954e0c540d0817516c604fc2668b610a8a3b5a01dc03d25b6163c254805d0076013c5028747099a2a9c4f0854500862db202ec58f00761d4426689e10a8a278a027c5390a7e13345ba404392be2df201dcaa7027e0c540d08ed702ea00ec2c784a880772a9c7c387450e9e01744af8090806f16241db81b703f100ce14e824f001d005e042807f07d2020a000c4cb05fe0004019811f009e0482000c0c3020a0764049811700da023404b80170a4a00cc17f84cb0076001c1d1824b12460cfca07834301da044c248827f0c6e1acc1e28000802f00cc0618591006e0afc0218105105600ac00b40438066072c01bc033018617b404980370056058c0e64037818617b404980c9258100ce019803706b20d6c0da8006806700cc0c781bf031201bc01b92c0806700cc01bc359005500ce01b84cb023e03ac01984df0592048406581c50416010c211856a8087137c0aa857b0c9900de2c880c3012e023408291d11056137c994820b0a5a00ac1888423023606540f040178186024c2f681c70186041404985ed00da005c2bd803709be02341648043041608643b88573094e1ad438586b2806f030c08284df012617b410584950bb60dbc1c080370ee1046e08884df0126023499483bf06d200dc1554113861e0d644f2410f89964ba2026c465009a102a01fc373289e00fa002c00528ad00ae002802a8213001417e4107800a429a081c005286903ce002949881e30014a3540e3800a302a070c0052299037600293ee81b300146de40d7800a2fa2069c0051699033e0028b0e818b00142a440bf800a301205ec00517c102ee0028be6817300145fb40b1800a2dfa057c005166102b60028a7c8153001453340a7800a2f32052c005179d028e0028bc0814300145e9409b800a29ca04cc005151902560028a30812300145b84085800a2ac2041c00515c102060028acc80ff001455f4075800a2eb2033c005173d01960028bfe80c300145a1405f800a2ec202ec005170501661d8877c808f1c943938044807f0d9c91e40398bde3d1a003c013000a4b6c5dc92db000e00d60028ad6800f0014003874525b600ac01a80ed0b2e19d42658d8d0d6e1ad4067863b0cbe0b748fb4035800a4b6c5f38005262e03b45b34007800a4b6c01a857b0056132c00381d70b32308c0778c39022610640c3818b043e09f41bb80af0ae6173425a4007800a4b6ca4c8339000a4b6c54f81a1007200fc9b390d716f62cf44c88197000e2ea201fc00515d60d3446c82ed05d62ac40cb8abe8073001454f81a1128a2b3458d800726ce039c0cb8b5a806b001496d8039006a302c1c6802b022650d4140803d800a2d9a01ac00529322c9c002802b01fe00f401a834b071a0744272816d0132048c3be80b30f961f3405c80bb090a1b3c36990a5041e1fcc3cb90a91a7204ac630890700ca13dc18e803f0a2e135201ac047000a07440d08035133200ec0038bac808f001401d834d17620bac798403d800a07440d08bd3128a00ec00380e68073001496d8ad6806f0444a274035869a1614023403385fe01bc090402f821202540178285088a41a2017c45103b500b60028b71043a2f02014c00500bd009e0028b26804300145dc401da602003a00cc0050469004e0028bda802300145ca400f800a281a005c00517d900261b39128800b003c87b8005053e00cc4e6800500160a7c007802100660bcc004801d0746006486a89bc8013001414f80330179001601b89f5006e00240098011000a2814014802f0b02003c9b382c51346009c9c980a4805300bc0108a268027004c004c009001e15540088029017a007429d857f0012003c01682c5004e4e4c4e8402d8012003c1798011005202f41c981d1003a)))) (q (q (ReplayFast.packedGroup 6 0x4eec0b7401f803e003a019c00b00de00f2016c107066d005606784cb01510006016800f09960004067833101f64e3c01984b11c4a190400a800c8067003c19884cb271e00040168c9301be00cc64980fb001e033c14782491cba034c2448db71bfd00ce0678359009100b600784cb0002033c19880fb271e00cc01592892a2a1aca015c00f012e00ac26580cf005900ce007800100660cc4265938f01f6023404b802b019e488c016800f012e4a24649951501b201e2019c00f028e132c0d7859100020cc4019807b21e60b5c90f810a8067003c26580cf01f60064015802d2512324c0198242805b3c1c2508835005a00e4044901704823f7a01cc253202900b680882411fb1006603b910d001a12c400ac0c305c500260288007801e001c61b8008800f00641ac80068013003c00c8009006a360c87b803b0696132c06780130246193c00a805f05d60b2a00ac00f0032002401a8d8321ee00ec1a5839b00260f343e6879718c204e405986cf0996026c3c880ef0b32005405d80d7290a48dc0b54019805a360c00790f7000e006401d84cb019e002401a839b007201342508e5d002a016c24d87cd079a004a01cc02d001e132c87b8039009b43cc6a980568073003c0038019005a033c6c180e1026e4e84250800100b500b600790f7000e006406792970c8200b4070813701ae00e405685228073003c003801901c20f5405d402d807200b47a54039801e132c7a4402d8c82026406180891c1e003c0038641003200b401c898524924804823402d8c62003c87b80cf009a014c808922f047a03ea00cc0cf213d001e00c80630692003c87b84cb019e01a401d8109000e002401a801305d6013a003c0190012003c003800f0032002401a84cb21ee033c084834902060d7480a8069007600b422d8012805b0e6c05182a10059018e00c8009001e001e95c80068033002400780f50032001e00a80068033003c87b80f501f6040c067835d0032018a036d0f301a212da023c4d7032a4d84a8480470c8e1482029d04b009a411a028c0f101e602ba021c107059d00ce019808901aa40ca019d0230126409a016c3cf07a20ec41a780a0804b041c09d401d810602f405f4005800a03b4067874521ea4b2400e810f06e20d9c3878707280900160028025266a033c3a280f90996053c040898b08510096002856f00ca360c99a8199020e0d747774005a66a360c0128109020e06640024025a66a1494003401d819e132c04e400582ea0014766401781ca02ea006ce311e0e38941208e4101563922004c00d002e163c2bb801d00863f241e980c7018208ac0044017801a07dc007400d802e16bc00783a5001a014c016401780e204240198025003a033c0368016804b01c40128073001e15dc2c780b70066095412f826300fa03340288e8901ce3c4a03ec25f04aa0d740d394471e1101ce012808705ca01c4065810d21ee01ca012c071004a032c87b806d00e70214016406d8196460487b80330aee01cc1ae80c4804b0424019800f00da00941a980ea80e300cc03e808b0f3a01c4045807d014e12fc8b340a7814e131c79b40a78f3a00cc9ff408b80fa003a00bc017291901f60848033019e43dc082800d002e00b4042948c80e704040888205248a01f41e94071a1ee27b2036c06d00e6070c9dc8fc880db163c922912900e20d9c9de4053a1ee0214067806d01d2014a036c03300da014ea4780191e0d00b60198091019e43dc03382e701c6024403382e7014600b4783928f00a649fc910928d0af2094436b80b8801b02d4084814b21ee527c019800d002e022c04ac01300220bac48680210dae02ea03cc0a7012a41f403c9086812b032404a9074814f41b482e80a720c9041606782b880b74884944805b250d033e082874d019d041695980ce80ef01dc812903101a6392207dc08500ce0b9c04840f98baa087c257842081eb30dc00740eba2fa2eca073c7170b6102ae05580e7093e127438b84cb0b1a003a03bc0770186022472140779c8e01dc81140e78e2e039a055c0eb01561c5c72a40eb8e2e40ba073ce55018640da072c08300fe06e2071c0e900d9036632c803c819f033c06c830107d2004a06cc2f90021033e17f803c80eb033c1228074818b14c494b918480570d6c0078001001e0cc40078097037e07040d083591aa60d2c910802b002603640428019002200847d98ee11df63e84092823101c6144c0c187890ffa236406240e39f66035c28d8fb923263ec206cc0d9234a038a03bc44900ed0356223807681a7111403b40c9888601da061c44f00ed02f629f8076815b14dc03b40ab887a01da053c43700ed026621a8076812b10c403b4093889a01da021c1510085022e50f8206809b17cc0264089888201da042c2ed05d6034a041c54500ed015637b86668047015425786b68037006c011809e805f00bc2398076810302343f0407f811201da02cc0ad0132016404a4065802e024c056405b80b603e202bc47100ca01da02ac46d00aa01da012c35d1c1d003617f80cb00ae009400682a880f310b403b401786a60d440514005800a005c0404077817a4b6c500406f876213e2036c3a5001e052c0d881d700de1c8c8d2884d078601b4623819b1aaa0512037c00f029601bc009803d01c6196407092de80df0e3c1cc809080db469403c884c8033) (ReplayFast.packedGroup 4 0x3c06780090baa1494084807f01ae02f401b874f001e033ca484015816201ac0524009801e14940098007002a0424083801b06ae002402080350022037400e80d7000e161401381cf004100760038061014203fc0e7400980264b54007874f0996033c004801b06ae007200dd30f001d005600d86450e9e003c0678015279a0d5c2e9865f0b9617ec09940158036007c9888014803f006c10c86890e9e1c640078041006a0e6c00d8219073e1974067864f00061a243a784cb0d9e1cb442c876903c602dc00f82af00ae00fc6b0401f8db6147c2c8857b28d1006e3a7800f0996033c35c863b0c6e006c00e839f04b20de41b9864b022a0f740ff8d3b0089007694780148037250c0074015802600f4010800f019e01ac00840138662003a004c6b90062545489e400180120004070803300250026000800f0662038406780091e62004c17580108013001c0008009001e132c198938f078a0384067835d003602dc02c801f0c821c3c38b8015279618bc00e8024803f44f49b7829280370d7400784cb06624e3c067836d023a048415d801b0e2e1c4c386913d009622cc0b786b306fe085200dc00f000e0d7400a93cb00850026000800f09960cc407080090036023c04a805d001d006e00780cb0996033c09083a7001e032c000801b003e)) (q (ReplayFast.packedGroup 3 0x2e00180008013000c009800f0996033c0338091014601ac1179221251e00ba001d3e7001e033c956874f001e033c00485d50a4a042403f80030016010401a81b30041002e0098011001e132c3a780cf00121adc31d82290a4a006c08485d500fe000c0098007007a0b9c0369341001a027c8c88eec8007003c2928109000e009c00780cf02fa4ab4009800f019e006c008800b09961d3c00486b70c6e175435a8021000600d402080f700d600f2001c39506a2003c32780030996330c00b879509ae42948e785910416036c02a91992416011a00dc0d7001e1494084801d02fe007400d800a803b001c013401b8e9e) (q (ReplayFast.packedGroup 2 0x3b40004005800600040048003002603ec0078007019e00143a29335035600b2004c003002603ec00784cb000e033c0058745266a0034032810900120e3c03a8011045e089c91080fd251e008a008c38f000e003c0678f070052091400a400d80161d1400784cb0006004c07d80cf009203e49c7802b0031) (ReplayFast.packedGroup 0 0x600143a68000800b16cc0004003898e00060028003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32283 : (runProg 6 (evenMask 217) (s32283,get4 s32283 0) p32283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h27 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s32283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,Z7608,(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R (R (R Z4839 u8 8) u27 27) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1754,Z5768,Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z6720,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z4004 u8 8) u27 27) u91 91),(R Z7790 u64 64),(R u65 Z129 65)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨(R u38 Z1927 38),Z6102,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u103 Z2830 103),Z6918,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z347,Z4252,Z347,Z347⟩,⟨(R u120 Z1247 120),Z5217,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2180,(R (R Z6314 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3042,(R Z7342 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z530,Z4567,Z530,Z530⟩,⟨(R u93 Z1497 93),Z5498,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6472,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3412,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3774,Z7641,(R u65 Z24 65)⟩,⟨Z908,Z4906,Z908,Z908⟩,⟨Z1800,Z5974,Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4073 u27 27) u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1140,Z5072,Z1140,Z1140⟩,⟨(R u103 Z2011 103),Z6172,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u120 Z2880 120),(R Z7008 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4367,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,(R (R Z5248 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2229,(R (R Z6344 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7415 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z565,(R Z4734 u8 8),Z565,Z565⟩,⟨(R u93 Z1529 93),Z5541,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6524,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3460,Z7489,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3853,Z7676,(R u1 Z42 1)⟩,⟨(R u20 Z991 20),Z4952,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1829,Z6010,Z1829,Z1829⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6818,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z275,Z4132,Z275,Z275⟩,⟨Z1167,Z5114,Z1167,Z1167⟩,⟨(R u38 Z2041 38),Z6216,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2908 49),Z7112,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z472,Z4447,Z472,Z472⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨Z2253,(R Z6398 u64 64),Z2253,Z2253⟩,⟨Z3261,(R (R Z7431 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z605,(R Z4758 u8 8),Z605,Z605⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R Z7521 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R Z7741 u108 108),(R u1 Z91 1)⟩,⟨(R u20 Z1007 20),Z4981,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1856,Z6054,Z1856,Z1856⟩,⟨Z2787,Z6840,Z2787,Z2787⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4198,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1199,Z5143,Z1199,Z1199⟩,⟨(R u109 Z2128 109),Z6284,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2986 124),Z7203,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z498,(R (R Z4510 u27 27) u91 91),Z498,Z498⟩,⟨(R u29 Z1473 29),(R (R Z5444 u27 27) u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6434,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4803 u8 8),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1656 u80 80),(R (R Z5667 u27 27) u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2523 49),(R Z6632 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,Z7572,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7618,(R u1 Z9 1)⟩,⟨Z830,(R (R (R Z4848 u8 8) u27 27) u91 91),Z830,Z830⟩,⟨(R Z1761 u102 102),Z5846,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2577 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u20 Z161 20),(R Z4012 u8 8),(R Z7807 u64 64),(R u20 Z161 20)⟩,⟨Z1117,Z5041,Z1117,Z1117⟩,⟨(R u38 Z1937 38),Z6122,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2867 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z385,Z4319,Z385,Z385⟩,⟨(R u29 Z1261 29),Z5225,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2184 u108 108),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z542,Z4588,Z542,Z542⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z6484,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3422,(R (R Z7474 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R Z7651 u64 64),(R u65 Z28 65)⟩,⟨(R Z931 u84 84),Z4910,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z6799 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4079,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1144,Z5091,Z1144,Z1144⟩,⟨(R u103 Z2016 103),Z6180,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2884 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4378,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,(R (R Z5257 u27 27) u91 91),Z1330,Z1330⟩,⟨(R Z2236 u108 108),Z6350,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z574,(R (R (R Z4739 u8 8) u27 27) u91 91),Z574,Z574⟩,⟨(R Z1552 u126 126),Z5567,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2469,Z6536,Z2469,Z2469⟩,⟨Z3467,Z7497,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7690 u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z995 20),Z4956,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z6822 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R (R Z4143 u27 27) u91 91),Z285,Z285⟩,⟨Z1179,Z5120,Z1179,Z1179⟩,⟨(R u103 Z2065 103),(R Z6232 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2934 113),(R Z7151 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4467,Z478,Z478⟩,⟨Z1359,Z5421,Z1359,Z1359⟩,⟨(R Z2265 u60 60),Z6408,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3297 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4770 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1627 u16 16),Z5616,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),(R Z6574 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,(R Z7532 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3975 u8 8),(R Z7748 u108 108),(R u1 Z101 1)⟩,⟨(R u20 Z1011 20),Z4990,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1865 u108 108),Z6062,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2815 120),Z6848,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z331,(R (R Z4208 u27 27) u91 91),Z331,Z331⟩,⟨Z1203,Z5156,Z1203,Z1203⟩,⟨Z2146,(R (R Z6294 u16 16) u80 80),Z2146,Z2146⟩,⟨(R Z2997 u126 126),(R Z7291 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z502,Z4515,Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z5453 u27 27) u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6446 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,(R (R Z7458 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z718 u80 80),(R Z4813 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5693 u27 27) u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3649,Z7580,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,Z7633,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4858 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1786 u39 39),Z5958,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z176,(R Z4046 u8 8),(R Z7836 u64 64),Z176⟩,⟨Z1124,Z5059,Z1124,Z1124⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6142 u108 108),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2872 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z392,Z4327,Z392,Z392⟩,⟨(R u93 Z1299 93),Z5234,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3089 124),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z551,Z4653,Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z5525 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6494,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3433,(R (R Z7479 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7660 u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z942 20),Z4916,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1821,Z5990,Z1821,Z1821⟩,⟨Z2628,Z6806,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z4084,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨(R u103 Z2023 103),Z6188,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2888 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4424 u27 27) u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,Z5263,Z1344,Z1344⟩,⟨(R Z2240 u108 108),Z6360,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7423 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z585,(R Z4745 u8 8),Z585,Z585⟩,⟨(R u29 Z1557 29),Z5580,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6544 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3512,Z7503,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R (R Z7717 u64 64) u108 108),(R u65 Z67 65)⟩,⟨(R u20 Z999 20),(R (R Z4967 u27 27) u91 91),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,Z6032,Z1837,Z1837⟩,⟨(R u62 (R u38 Z2742 38) 62),Z6826,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4152,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1186,(R (R Z5128 u27 27) u91 91),Z1186,Z1186⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u62 Z2952 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z486,(R (R Z4476 u27 27) u91 91),Z486,Z486⟩,⟨(R u20 Z1427 20),(R (R Z5431 u27 27) u91 91),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2303 45),Z6416,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3309 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4774 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5642,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R (R Z7551 u64 64) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3983 u8 8),(R Z7769 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R (R Z4996 u27 27) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),Z6078,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6856 u108 108),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4215,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1230,Z5186,Z1230,Z1230⟩,⟨Z2156,(R (R Z6302 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z3020 u60 60),(R (R Z7298 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z506,Z4531,Z506,Z506⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6454,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,(R (R Z7462 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z722,(R Z4819 u8 8),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6674,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3677,Z7585,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7637,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4867 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),Z5968,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4062,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1132,Z5063,Z1132,Z1132⟩,⟨(R u103 Z2007 103),Z6154,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2876 120),(R Z6970 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4343,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1311,Z5241,Z1311,Z1311⟩,⟨Z2197,(R (R Z6334 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4673,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5532,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6510,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3454,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R Z7667 u108 108),(R u1 Z37 1)⟩,⟨(R Z985 u84 84),Z4926,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1825,(R Z6002 u108 108),Z1825,Z1825⟩,⟨(R u124 Z2662 124),(R Z6811 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u38 Z256 38),Z4099,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1154,Z5105,Z1154,Z1154⟩,⟨(R u103 Z2027 103),Z6200,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2892 120),Z7099,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z459,Z4431,Z459,Z459⟩,⟨Z1349,Z5276,Z1349,Z1349⟩,⟨Z2246,Z6378,Z2246,Z2246⟩,⟨Z3256,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3256,Z3256⟩⟩,⟨⟨(R Z591 u16 16),(R Z4754 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5593 u27 27) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6552,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3555,Z7510,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R Z7734 u108 108),(R u65 Z71 65)⟩,⟨(R u20 Z1003 20),Z4973,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1848,Z6046,Z1848,Z1848⟩,⟨(R u62 (R u38 Z2754 38) 62),Z6831,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨(R Z299 u102 102),Z4172,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1195,(R (R Z5137 u27 27) u91 91),Z1195,Z1195⟩,⟨(R u109 Z2115 109),(R Z6266 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2970 u60 60),(R (R Z7196 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z492,(R (R Z4492 u27 27) u91 91),Z492,Z492⟩,⟨(R u124 Z1455 124),Z5437,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6426,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4799 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1650,(R (R Z5657 u27 27) u91 91),Z1650,Z1650⟩,⟨(R u113 Z2518 113),Z6606,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,Z7568,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3992 u8 8),(R Z7776 u108 108),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5005,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6086,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6863 u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z343,Z4229,Z343,Z343⟩,⟨(R u120 Z1237 120),Z5211,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2170,(R (R Z6309 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 Z3030 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z510,Z4551,Z510,Z510⟩,⟨(R u93 Z1493 93),Z5472,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),Z6462,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3373,(R (R Z7466 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z747 u16 16),(R Z4828 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u38 Z1723 38),Z5737,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2554 113),(R Z6708 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3710,(R Z7596 u64 64),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7611 u64 64),(R u1 Z4 1)⟩,⟨(R Z773 u80 80),(R (R (R Z4842 u8 8) u27 27) u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1758,Z5773,Z1758,Z1758⟩,⟨Z2574,(R (R Z6733 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z130 65),(R Z4006 u8 8),(R Z7797 u108 108),(R u65 Z130 65)⟩,⟨Z1111,Z5015,Z1111,Z1111⟩,⟨(R u38 Z1928 38),Z6108,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2831,(R (R Z6932 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z380,Z4314,Z380,Z380⟩,⟨(R Z1248 u84 84),Z5221,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2181,(R (R Z6316 u16 16) u80 80),Z2181,Z2181⟩,⟨(R Z3051 u91 91),Z7347,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z536 u27 27),Z4568,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1498 93),Z5502,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6474,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3413,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3793,Z7644,(R u65 Z25 65)⟩,⟨Z926,Z4907,Z926,Z926⟩,⟨(R u103 Z1808 103),Z5976,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z6793,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4074 u27 27) u91 91),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1141,Z5088,Z1141,Z1141⟩,⟨(R u103 Z2012 103),(R (R Z6173 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2881 120),(R Z7016 u108 108),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z406,Z4368,Z406,Z406⟩,⟨Z1323,(R (R Z5251 u27 27) u91 91),Z1323,Z1323⟩,⟨Z2230,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z567,(R Z4736 u8 8),Z567,Z567⟩,⟨(R u93 Z1531 93),Z5544,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6528,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3462,Z7490,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7684 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z992 20),Z4953,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z6012,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z6819,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z4134,Z276,Z276⟩,⟨Z1170,(R (R Z5115 u27 27) u91 91),Z1170,Z1170⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6222,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2921 113),(R Z7117 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z4448,Z475,Z475⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨Z2255,Z6402,Z2255,Z2255⟩,⟨Z3263,(R (R Z7432 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z612 u80 80),(R Z4761 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1595 93),Z5607,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6564,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7522,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,Z7742,(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),Z4984,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨Z2802,(R Z6841 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4203,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1200,Z5147,Z1200,Z1200⟩,⟨Z2133,Z6286,Z2133,Z2133⟩,⟨(R u124 Z2987 124),(R Z7214 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z499,(R (R Z4511 u27 27) u91 91),Z499,Z499⟩,⟨(R u29 Z1475 29),(R (R Z5447 u27 27) u91 91),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3326,(R (R Z7453 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4806 u8 8),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1657 u80 80),(R (R Z5671 u27 27) u91 91),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2524 49),(R Z6642 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,Z7575,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R Z7622 u64 64),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4849 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,Z5856,Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4022 u8 8),(R Z7818 u108 108),(R Z163 u8 8)⟩,⟨Z1119,Z5046,Z1119,Z1119⟩,⟨(R u38 Z1940 38),Z6130,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2868 120),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z386,(R (R Z4322 u27 27) u91 91),Z386,Z386⟩,⟨(R Z1278 u27 27),Z5228,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2185 u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z543,Z4649,Z543,Z543⟩,⟨(R u29 Z1502 29),Z5520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6488,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,(R (R Z7476 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R Z7653 u108 108),(R u65 Z29 65)⟩,⟨(R Z932 u84 84),Z4911,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6800,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,Z5092,Z1145,Z1145⟩,⟨(R u103 Z2019 103),Z6182,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2885 120),(R (R Z7070 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4380,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1335,Z5258,Z1335,Z1335⟩,⟨(R Z2237 u108 108),Z6354,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7420 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z575,(R Z4740 u8 8),Z575,Z575⟩,⟨Z1553,Z5571,Z1553,Z1553⟩,⟨Z2475,Z6538,Z2475,Z2475⟩,⟨Z3489,Z7498,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7699,(R u65 Z64 65)⟩,⟨(R u20 Z996 20),Z4959,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1834,(R Z6026 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6823,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z287,(R (R Z4144 u27 27) u91 91),Z287,Z287⟩,⟨Z1180,Z5121,Z1180,Z1180⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6234 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u113 Z2939 113),(R Z7169 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z480,Z4468,Z480,Z480⟩,⟨Z1413,Z5425,Z1413,Z1413⟩,⟨(R Z2266 u60 60),Z6410,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u120 Z3299 120),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4771 u8 8),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1628 u64 64),Z5632,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2511 113),(R Z6576 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,Z7533,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u8 8),(R (R Z7753 u64 64) u108 108),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R (R Z4991 u27 27) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z6066,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6849 u108 108),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4210,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u20 Z1206 20),Z5173,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2150,(R (R Z6296 u16 16) u80 80),Z2150,Z2150⟩,⟨Z2999,(R (R Z7293 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z503,Z4516,Z503,Z503⟩,⟨(R u93 Z1486 93),Z5454,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,(R (R Z7459 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4814 u8 8) u27 27) u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5697 u27 27) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6666,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3651,(R Z7581 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z7634,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4861 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),Z5962,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z178,(R Z4047 u8 8),Z178,Z178⟩,⟨Z1127,Z5060,Z1127,Z1127⟩,⟨(R (R u38 Z1949 38) u46 46),Z6146,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 Z2873 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z395,Z4329,Z395,Z395⟩,⟨(R Z1304 u91 91),(R (R Z5235 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2189,(R (R Z6328 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3091 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z556,Z4656,Z556,Z556⟩,⟨(R u29 Z1506 29),(R (R Z5526 u27 27) u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z6496,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R (R Z7481 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7661,(R u65 Z34 65)⟩,⟨(R Z962 u27 27),Z4920,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1822,Z5992,Z1822,Z1822⟩,⟨(R u20 Z2644 20),Z6807,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u65 Z233 65),Z4094,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1149,Z5101,Z1149,Z1149⟩,⟨(R u103 Z2024 103),Z6192,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2889 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5267,Z1345,Z1345⟩,⟨Z2241,Z6362,Z2241,Z2241⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7424 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4750 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5587 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6546,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3527,(R Z7505 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7719,(R u65 Z68 65)⟩,⟨(R u20 Z1000 20),Z4968,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1838,Z6034,Z1838,Z1838⟩,⟨(R u62 Z2743 62),Z6827,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z296 u102 102),Z4164,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1190,(R (R Z5131 u27 27) u91 91),Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z6248,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2953 62),(R (R Z7193 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z488,(R (R Z4487 u27 27) u91 91),Z488,Z488⟩,⟨(R u20 Z1430 20),Z5432,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3317,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4777 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5646,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R Z7556 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3984 u8 8),Z7770,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z4997 u27 27) u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z6080,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2820 120),Z6857,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z340,Z4216,Z340,Z340⟩,⟨(R u120 Z1231 120),Z5208,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2158 u46 46),(R (R Z6304 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z507,Z4532,Z507,Z507⟩,⟨(R u93 Z1490 93),Z5463,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6456,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,(R (R Z7463 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z724,(R Z4825 u8 8),Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5716,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6680,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3704,(R Z7587 u64 64),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,Z7638,(R u65 Z21 65)⟩,⟨Z883,(R Z4883 u8 8),Z883,Z883⟩,⟨(R u103 Z1796 103),(R (R Z5969 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z4063,Z189,Z189⟩,⟨Z1133,Z5066,Z1133,Z1133⟩,⟨(R u103 Z2008 103),Z6156,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2877 120),Z6972,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z402,Z4345,Z402,Z402⟩,⟨Z1316,Z5242,Z1316,Z1316⟩,⟨Z2198,(R (R Z6336 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4675,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5535,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2424 109),Z6512,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3455,(R (R Z7486 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R Z7668 u108 108),(R u1 Z38 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4927,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1826,(R Z6004 u108 108),Z1826,Z1826⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6812,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u38 Z265 38),Z4119,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1155,Z5108,Z1155,Z1155⟩,⟨(R u103 Z2028 103),(R Z6206 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2895 49),(R Z7106 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z460,Z4432,Z460,Z460⟩,⟨Z1350,Z5292,Z1350,Z1350⟩,⟨Z2247,Z6382,Z2247,Z2247⟩,⟨Z3258,(R (R Z7428 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z593,(R Z4755 u8 8),Z593,Z593⟩,⟨(R u93 Z1582 93),(R (R Z5597 u27 27) u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),Z6556,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3559,(R Z7511 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7735,Z88⟩,⟨(R u20 Z1004 20),Z4978,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1850,Z6048,Z1850,Z1850⟩,⟨(R u120 Z2764 120),(R Z6832 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨Z1196,Z5138,Z1196,Z1196⟩,⟨(R u109 Z2116 109),Z6270,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2975 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z495,(R (R Z4494 u27 27) u91 91),Z495,Z495⟩,⟨(R u124 Z1458 124),Z5438,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R (R Z7447 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4800 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1653 u80 80),(R (R Z5658 u27 27) u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2519 113),Z6610,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,Z7569,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u8 8),(R (R Z7781 u64 64) u108 108),(R u65 Z126 65)⟩,⟨Z1091,Z5006,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6090,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),(R (R Z6868 u64 64) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4231,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1241,Z5212,Z1241,Z1241⟩,⟨Z2171,(R (R Z6310 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3031 124),Z7308,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z511,Z4552,Z511,Z511⟩,⟨(R u93 Z1494 93),Z5489,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6466 u108 108),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3384,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z748 u16 16),(R Z4831 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,Z5738,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3716,(R Z7604 u64 64),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R Z7612 u108 108),(R u1 Z6 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4843 u8 8) u27 27) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1759 u102 102),Z5838,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2575,Z6736,Z2575,Z2575⟩⟩,⟨⟨Z139,(R Z4008 u8 8),(R (R Z7802 u64 64) u108 108),Z139⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨(R u38 Z1934 38),(R (R Z6110 u16 16) u80 80),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u103 Z2832 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z382,Z4316,Z382,Z382⟩,⟨Z1254,(R (R Z5223 u27 27) u91 91),Z1254,Z1254⟩,⟨Z2182,(R (R Z6318 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z538 u27 27),Z4572,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u93 Z1499 93),(R (R Z5509 u27 27) u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6476,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3417,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7645 u108 108),(R u65 Z26 65)⟩,⟨Z927,Z4908,Z927,Z927⟩,⟨(R u103 Z1809 103),Z5978,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,(R (R Z4075 u27 27) u91 91),Z194,Z194⟩,⟨Z1142,Z5089,Z1142,Z1142⟩,⟨(R u103 Z2013 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2882 120),(R Z7026 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4374 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5252 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2232,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z569,(R Z4737 u8 8),Z569,Z569⟩,⟨(R u93 Z1532 93),Z5545,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6532 u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3463,(R Z7494 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3855,(R Z7687 u64 64),(R u1 Z45 1)⟩,⟨(R u20 Z993 20),(R (R Z4954 u27 27) u91 91),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1831,Z6020,Z1831,Z1831⟩,⟨(R u113 Z2708 113),Z6820,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z4140,Z281,Z281⟩,⟨Z1175,Z5116,Z1175,Z1175⟩,⟨(R u103 Z2063 103),Z6224,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2927 113),Z7122,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,Z4449,Z476,Z476⟩,⟨Z1357,Z5418,Z1357,Z1357⟩,⟨Z2257,Z6404,Z2257,Z2257⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4767 u8 8),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1604 u91 91),Z5610,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2508 113),(R Z6568 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,(R Z7524 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,Z7743,(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),Z4985,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1860,Z6058,Z1860,Z1860⟩,⟨Z2805,Z6842,Z2805,Z2805⟩⟩,⟨⟨Z328,(R (R Z4206 u27 27) u91 91),Z328,Z328⟩,⟨Z1201,Z5150,Z1201,Z1201⟩,⟨Z2136,Z6288,Z2136,Z2136⟩,⟨(R u124 Z2988 124),(R Z7237 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z500,(R (R Z4512 u27 27) u91 91),Z500,Z500⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5448 u27 27) u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z714,(R Z4807 u8 8),Z714,Z714⟩,⟨(R Z1658 u80 80),(R (R Z5687 u27 27) u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2525 49),Z6654,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,(R Z7577 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7626 u64 64),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4852 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u102 102),Z5954,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z172,(R Z4023 u8 8),(R (R Z7822 u64 64) u108 108),Z172⟩,⟨Z1120,Z5050,Z1120,Z1120⟩,⟨(R u38 Z1943 38),Z6132,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2870 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z389,(R (R Z4324 u27 27) u91 91),Z389,Z389⟩,⟨(R u93 Z1286 93),Z5229,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3085 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z545,Z4651,Z545,Z545⟩,⟨(R u29 Z1503 29),(R (R Z5521 u27 27) u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6490 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3427,(R (R Z7477 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,Z7654,(R u65 Z30 65)⟩,⟨(R Z933 u84 84),Z4914,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,Z5986,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6803,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4081,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,Z5095,Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z6184,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2886 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4420,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5261,Z1336,Z1336⟩,⟨(R Z2238 u108 108),Z6356,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7421 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z580,(R Z4741 u8 8),Z580,Z580⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u108 108),Z6540,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3495,(R Z7500 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7705 u108 108),(R u65 Z65 65)⟩,⟨(R u20 Z997 20),Z4960,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1835,(R Z6028 u64 64),Z1835,Z1835⟩,⟨Z2731,Z6824,Z2731,Z2731⟩⟩,⟨⟨Z290,Z4146,Z290,Z290⟩,⟨Z1181,Z5122,Z1181,Z1181⟩,⟨(R u120 Z2073 120),Z6238,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2942,(R (R Z7173 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z481,(R (R Z4470 u27 27) u91 91),Z481,Z481⟩,⟨(R u20 Z1424 20),Z5426,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2268 u60 60),Z6412,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7438 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4772 u8 8) u27 27) u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5633,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6578,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,(R Z7538 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3978 u8 8),Z7754,(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),(R (R Z4992 u27 27) u91 91),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,Z6068,Z1867,Z1867⟩,⟨(R u120 Z2817 120),Z6850,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z334,Z4211,Z334,Z334⟩,⟨(R u20 Z1212 20),Z5177,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2151,(R (R Z6298 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3011,(R (R Z7295 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z504,Z4527,Z504,Z504⟩,⟨(R u93 Z1487 93),Z5457,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6450,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z720 u80 80),(R Z4815 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5701 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6668,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3671,Z7582,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7635,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4862 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z5964,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z182,(R Z4048 u8 8),Z182,Z182⟩,⟨Z1128,(R (R Z5061 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u103 Z2004 103),Z6148,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2874 120),(R Z6952 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z398,Z4330,Z398,Z398⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨Z2192,(R (R Z6330 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u124 Z3093 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4671,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5527 u27 27) u91 91),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2421 109),Z6500,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7663,Z35⟩,⟨(R (R Z983 u84 84) u91 91),Z4923,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1823,Z5996,Z1823,Z1823⟩,⟨(R (R Z2649 u56 56) u60 60),Z6808,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z244,Z4095,Z244,Z244⟩,⟨Z1151,Z5102,Z1151,Z1151⟩,⟨(R u103 Z2025 103),Z6194,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2890 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4427,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5270,Z1347,Z1347⟩,⟨Z2243,Z6366,Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7425 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4751 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5588 u27 27) u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6548,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3531,Z7506,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R Z7722 u64 64),(R u65 Z69 65)⟩,⟨(R u20 Z1001 20),Z4969,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1845,Z6036,Z1845,Z1845⟩,⟨(R u62 (R u38 Z2751 38) 62),(R Z6828 u64 64),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4165,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1191,(R (R Z5132 u27 27) u91 91),Z1191,Z1191⟩,⟨Z2107,Z6254,Z2107,Z2107⟩,⟨(R u62 Z2964 62),(R (R Z7194 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z489,(R (R Z4488 u27 27) u91 91),Z489,Z489⟩,⟨Z1451,Z5433,Z1451,Z1451⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6422 u108 108),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3318,(R (R Z7444 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4778 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1639,(R (R Z5653 u27 27) u91 91),Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R Z6600 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z7560 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3990 u8 8),Z7771,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R (R Z5001 u27 27) u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6858,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4227,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1235,Z5209,Z1235,Z1235⟩,⟨(R Z2159 u46 46),(R (R Z6306 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3026 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z508,Z4534,Z508,Z508⟩,⟨(R u93 Z1491 93),Z5466,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6458,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R (R Z7464 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z741,(R (R (R Z4826 u8 8) u27 27) u91 91),Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5732,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6688 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3706,(R Z7590 u108 108),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,Z7639,(R u65 Z22 65)⟩,⟨(R u20 Z894 20),(R Z4888 u8 8),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1797 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2603 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4065,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1134,Z5067,Z1134,Z1134⟩,⟨(R u103 Z2009 103),Z6158,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2878 120),(R Z6975 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4347,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1317,Z5246,Z1317,Z1317⟩,⟨Z2199,(R (R Z6340 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7411 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z563 u91 91),Z4691,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6516,Z2435,Z2435⟩,⟨Z3456,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3850,(R (R Z7672 u64 64) u108 108),(R u1 Z39 1)⟩,⟨(R Z988 u91 91),Z4931,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨(R u120 Z2666 120),Z6815,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4120,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1158,Z5109,Z1158,Z1158⟩,⟨(R u103 Z2029 103),Z6210,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2901 49),Z7107,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z465,Z4443,Z465,Z465⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨Z2249,Z6384,Z2249,Z2249⟩,⟨Z3259,(R (R Z7429 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z594,(R (R (R Z4756 u8 8) u27 27) u91 91),Z594,Z594⟩,⟨(R u93 Z1583 93),Z5598,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z6558,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3560,(R Z7515 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,Z7736,(R u1 Z89 1)⟩,⟨(R u20 Z1005 20),(R (R Z4979 u27 27) u91 91),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1851,Z6050,Z1851,Z1851⟩,⟨(R u120 Z2773 120),Z6833,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z314,Z4195,Z314,Z314⟩,⟨Z1197,Z5141,Z1197,Z1197⟩,⟨(R u109 Z2121 109),Z6272,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,(R (R Z4495 u27 27) u91 91),Z496,Z496⟩,⟨(R (R Z1460 u84 84) u91 91),Z5442,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2316 109),Z6430,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,(R (R Z7450 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z671,(R (R (R Z4801 u8 8) u27 27) u91 91),Z671,Z671⟩,⟨Z1654,(R (R Z5662 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2521 113),Z6614,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,Z7570,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u8 8),Z7782,(R u65 Z127 65)⟩,⟨Z1095,Z5007,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6094,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,Z6870,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z345 103),Z4232,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u120 Z1242 120),Z5215,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2172,(R (R Z6312 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u124 Z3033 124),Z7309,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z512,Z4563,Z512,Z512⟩,⟨(R u93 Z1495 93),Z5493,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z6468 u108 108),Z2382,Z2382⟩,⟨Z3385,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z767,(R Z4837 u8 8),Z767,Z767⟩,⟨Z1752,Z5742,Z1752,Z1752⟩,⟨(R u113 Z2556 113),Z6718,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3725,(R Z7605 u108 108),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R (R Z7617 u64 64) u108 108),(R u1 Z7 1)⟩,⟨Z776,(R (R (R Z4844 u8 8) u27 27) u91 91),Z776,Z776⟩,⟨(R Z1760 u102 102),Z5842,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2576 49),Z6742,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z141,(R Z4010 u8 8),Z7803,Z141⟩,⟨Z1116,Z5036,Z1116,Z1116⟩,⟨(R u38 Z1936 38),Z6118,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u103 Z2833 103),(R (R Z6934 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z383,Z4318,Z383,Z383⟩,⟨(R u29 Z1260 29),Z5224,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2183 u108 108),(R (R Z6320 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z539,Z4587,Z539,Z539⟩,⟨Z1500,Z5510,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6480,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3418,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7646,(R u65 Z27 65)⟩,⟨(R Z930 u84 84),(R (R Z4909 u27 27) u91 91),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1810 103),Z5980,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2614 113),Z6795,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4076 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,(R (R Z5090 u27 27) u91 91),Z1143,Z1143⟩,⟨(R u103 Z2015 103),Z6178,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2883 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4376 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1328,(R (R Z5253 u27 27) u91 91),Z1328,Z1328⟩,⟨Z2235,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7418 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,(R Z4738 u8 8),Z573,Z573⟩,⟨(R u93 Z1534 93),Z5550,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6534,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3465,Z7495,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,Z7688,(R u65 Z62 65)⟩,⟨(R u20 Z994 20),Z4955,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1832,Z6022,Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z6821,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z284,(R (R Z4142 u27 27) u91 91),Z284,Z284⟩,⟨Z1177,Z5117,Z1177,Z1177⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6226,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u113 Z2933 113),Z7148,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z477,Z4452,Z477,Z477⟩,⟨Z1358,(R (R Z5419 u27 27) u91 91),Z1358,Z1358⟩,⟨Z2260,Z6406,Z2260,Z2260⟩,⟨(R u124 Z3296 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4769 u8 8),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1606,Z5611,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6572,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3596,(R Z7530 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3927 u27 27) u91 91),(R Z7747 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z1010 20),Z4986,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1863,Z6060,Z1863,Z1863⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6847 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4207 u27 27) u91 91),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u20 Z1202 20),Z5151,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2139,(R (R Z6293 u16 16) u80 80),Z2139,Z2139⟩,⟨Z2992,(R (R Z7277 u64 64) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z501,Z4514,Z501,Z501⟩,⟨(R u93 Z1484 93),(R (R Z5449 u27 27) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R (R Z7455 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z716,(R Z4812 u8 8),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5688 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6656,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3647,Z7578,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R Z7629 u64 64),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4853 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z174,(R Z4027 u8 8),(R (R Z7831 u64 64) u108 108),Z174⟩,⟨Z1122,Z5058,Z1122,Z1122⟩,⟨(R (R u38 Z1945 38) u46 46),Z6136,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u120 Z2871 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z391,Z4326,Z391,Z391⟩,⟨(R u93 Z1287 93),Z5230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R (R Z6325 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3087 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z547,Z4652,Z547,Z547⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5522 u27 27) u91 91),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),(R Z6492 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3430,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3822,(R Z7659 u64 64),(R u65 Z31 65)⟩,⟨Z934,Z4915,Z934,Z934⟩,⟨Z1820,Z5988,Z1820,Z1820⟩,⟨Z2626,(R Z6805 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,Z5096,Z1147,Z1147⟩,⟨(R u103 Z2022 103),Z6186,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2887 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4422 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R Z2239 u108 108),Z6358,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3211,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z581,(R Z4744 u8 8),Z581,Z581⟩,⟨(R u29 Z1556 29),Z5576,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6542 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3506,Z7501,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7712 u108 108),(R u65 Z66 65)⟩,⟨(R u20 Z998 20),Z4965,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1836,Z6030,Z1836,Z1836⟩,⟨Z2734,Z6825,Z2734,Z2734⟩⟩,⟨⟨Z294,Z4148,Z294,Z294⟩,⟨Z1182,(R (R Z5127 u27 27) u91 91),Z1182,Z1182⟩,⟨(R u120 Z2075 120),Z6244,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2946,(R (R Z7188 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z483,(R (R Z4475 u27 27) u91 91),Z483,Z483⟩,⟨Z1425,Z5430,Z1425,Z1425⟩,⟨(R u45 Z2302 45),Z6414,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7441 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z618,(R Z4773 u8 8),Z618,Z618⟩,⟨(R (R Z1630 u16 16) u64 64),Z5638,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6580,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,(R Z7546 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u8 8),(R Z7758 u64 64),(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),(R (R Z4995 u27 27) u91 91),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1868 u108 108),Z6070,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2818 120),(R Z6855 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4212,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1229,Z5182,Z1229,Z1229⟩,⟨Z2152,(R (R Z6300 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3016,(R (R Z7296 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z505,Z4528,Z505,Z505⟩,⟨(R u93 Z1488 93),Z5458,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6452,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u80 80),(R Z4816 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6672 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3675,Z7584,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7636 u108 108),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4863 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z185,Z4055,Z185,Z185⟩,⟨Z1131,Z5062,Z1131,Z1131⟩,⟨(R u103 Z2006 103),Z6152,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2875 120),(R Z6958 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4332,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨Z2193,(R (R Z6332 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u124 Z3096 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z560,Z4672,Z560,Z560⟩,⟨(R u29 Z1508 29),(R (R Z5531 u27 27) u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6508 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3452,(R (R Z7484 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R Z7666 u64 64),(R u1 Z36 1)⟩,⟨(R (R Z984 u84 84) u91 91),(R (R Z4925 u27 27) u91 91),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1824,Z5998,Z1824,Z1824⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6810,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z247,Z4096,Z247,Z247⟩,⟨Z1152,(R (R Z5103 u27 27) u91 91),Z1152,Z1152⟩,⟨(R u103 Z2026 103),Z6196,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2891 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z455,Z4428,Z455,Z455⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨Z2244,(R Z6374 u108 108),Z2244,Z2244⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7426 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4753 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5591 u27 27) u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),Z6550,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3536,Z7509,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,Z7733,(R u65 Z70 65)⟩,⟨(R u20 Z1002 20),Z4972,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1847,(R (R Z6042 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u62 Z2752 62),Z6829,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4168,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,(R (R Z5133 u27 27) u91 91),Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z6256,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2965 62),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,(R (R Z4491 u27 27) u91 91),Z491,Z491⟩,⟨(R u124 Z1452 124),Z5436,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),(R Z6424 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R (R Z7445 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4783 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1645,(R (R Z5656 u27 27) u91 91),Z1645,Z1645⟩,⟨(R u113 Z2517 113),(R Z6604 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,Z7567,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3991 u8 8),(R Z7775 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5002,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6084,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u120 Z2822 120),(R Z6862 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4228,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u120 Z1236 120),(R (R Z5210 u27 27) u91 91),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2161 u46 46),(R (R Z6308 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3028 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z509,Z4550,Z509,Z509⟩,⟨(R u93 Z1492 93),Z5467,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6460,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,(R (R Z7465 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z746 u16 16),(R Z4827 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6692,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3707,Z7591,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,Z7640,(R u65 Z23 65)⟩,⟨(R u20 Z898 20),(R Z4893 u8 8),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u103 Z1798 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4072,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1139,Z5068,Z1139,Z1139⟩,⟨(R u103 Z2010 103),Z6170,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2879 120),Z6982,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4352,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,(R (R Z5247 u27 27) u91 91),Z1321,Z1321⟩,⟨Z2211,(R (R Z6342 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4733 u8 8),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2440,Z6520,Z2440,Z2440⟩,⟨Z3458,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,Z7675,(R u1 Z40 1)⟩,⟨(R u20 Z990 20),Z4936,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1828,Z6008,Z1828,Z1828⟩,⟨(R u124 Z2668 124),(R Z6817 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4130,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1164,Z5110,Z1164,Z1164⟩,⟨Z2030,Z6212,Z2030,Z2030⟩,⟨(R u49 Z2902 49),Z7110,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z471,Z4445,Z471,Z471⟩,⟨Z1354,Z5297,Z1354,Z1354⟩,⟨Z2251,Z6392,Z2251,Z2251⟩,⟨Z3260,(R (R Z7430 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z599,(R Z4757 u8 8),Z599,Z599⟩,⟨(R u93 Z1593 93),Z5602,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3561,Z7516,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R Z7740 u64 64),(R u1 Z90 1)⟩,⟨(R u20 Z1006 20),Z4980,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1854,Z6052,Z1854,Z1854⟩,⟨(R (R Z2785 u102 102) u126 126),Z6839,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z317,Z4196,Z317,Z317⟩,⟨Z1198,Z5142,Z1198,Z1198⟩,⟨(R u109 Z2122 109),Z6282,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z497,(R (R Z4496 u27 27) u91 91),Z497,Z497⟩,⟨(R u29 Z1468 29),(R (R Z5443 u27 27) u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6432,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3324,(R (R Z7451 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z692 u16 16),(R Z4802 u8 8),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z5666 u27 27) u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,(R Z6630 u108 108),Z2522,Z2522⟩,⟨Z3641,(R Z7571 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4002 u8 8) u27 27) u91 91),(R Z7786 u64 64),(R u65 Z128 65)⟩,⟨Z1107,Z5011,Z1107,Z1107⟩,⟨(R u38 Z1925 38),(R Z6098 u64 64),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u103 Z2829 103),(R (R Z6917 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4251,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u120 Z1243 120),Z5216,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2179,(R (R Z6313 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3037,Z7321,Z3037,Z3037⟩⟩,⟨⟨Z519,Z4564,Z519,Z519⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6470,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3390,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4838 u8 8) u27 27) u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1753,Z5746,Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6719,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3726,Z7606,Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32283 ok32283)
