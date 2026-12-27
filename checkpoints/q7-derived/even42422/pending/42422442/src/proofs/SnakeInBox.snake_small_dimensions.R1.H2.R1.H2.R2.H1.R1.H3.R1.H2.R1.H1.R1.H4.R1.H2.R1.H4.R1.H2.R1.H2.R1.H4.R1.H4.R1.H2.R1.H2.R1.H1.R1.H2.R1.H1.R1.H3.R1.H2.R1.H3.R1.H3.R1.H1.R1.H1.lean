import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 9076770938758344933388) (lf 57349)) (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140750441922748) (lf 918829986595848222) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 1130534357749841932) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205143287027277830) (lf 3408207) (lf 101165136543766) (lf 9740205143287027277830)) (node (lf 61026184060943) (lf 1135030259721961539) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 7379481350381815316524) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1130537657895387172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187980) (lf 116561319460899) (lf 1062958370958917680) (lf 1187980)) (node (lf 134702322573461) (lf 7527136352371890192400) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 7084369478396991160372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663525096) (lf 1044943975603830854) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 31337759285257) (lf 116561319460894) (lf 127556637229126) (lf 31337759285257)) (node (lf 499763) (lf 810731501045317656) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 8855392024062220468288) (lf 6510321749) (lf 6510321749)) (node (lf 14020088509751603462204) (lf 11006148616) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1335431) (lf 3522861) (lf 17181032462) (lf 1335431)) (node (lf 15570616484) (lf 105558351306816) (lf 15570616484) (lf 15570616484)) (node (lf 97926681115941660810297348) (lf 1135006070465789982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 16845488142) (lf 1892455) (lf 1892455))) (node (node (lf 3020005381) (lf 3490139) (lf 9076545771971115532324) (lf 3020005381)) (node (lf 1071961176664227982) (lf 8264825971336519286800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 7527136367765052981292) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091565) (lf 140748629696550) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 1080971122617221136) (lf 1099009158747635760) (lf 46732801155093)) (node (lf 65424767508519) (lf 9298077826646756917264) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 1080962874132250676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 16846274670) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269899) (lf 810742495423397932) (lf 130856380121176) (lf 1269899)) (node (lf 1466523) (lf 864774696573861912) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 9298167929425630068808) (lf 1826911) (lf 1826911)) (node (lf 141304224686273) (lf 972878680487821320) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 1107966880112836628) (lf 4630814725)) (node (lf 1417261) (lf 109962102227016) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 1080969471201902622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 10403086356) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 3391851) (lf 1153055656032239652) (lf 25840603766799)) (node (lf 3691421747) (lf 6420241635954756255760) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 1008900880974135340) (lf 7718232147) (lf 7718232147)) (node (lf 7449960527) (lf 1130511270958104632) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 89620398915608) (lf 17181376568) (lf 1237015)) (node (lf 135801968418983) (lf 864774695634059288) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 9298023804341949300790) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986667575) (lf 1099009161364930670) (lf 7986667575) (lf 7986667575))) (node (node (lf 794641) (lf 1080971124496269356) (lf 135256305746036) (lf 794641)) (node (lf 1024061) (lf 8855355973274968883224) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942040) (lf 9298240000213807661152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3449251) (lf 14496235528) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 135249863294996) (lf 2617434119)) (node (lf 130303739125925) (lf 116554004594755) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 5772001310) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 1130537656955863062) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1187857) (lf 3187075) (lf 9076870032243798425638) (lf 1187857)) (node (lf 29140480991253) (lf 7084360451406527102992) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 8265006131814288850990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 13154607172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100065759912070) (lf 100066497314846) (lf 8781541999571487998020) (lf 100065759912070)) (node (lf 4362543157) (lf 774702704563159064) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 900825484362317888) (lf 1827037) (lf 1827037)) (node (lf 7852597305) (lf 9932275720) (lf 7852597305) (lf 7852597305))) (node (node (lf 88255274414894044026257412) (lf 819754099167117364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516143) (lf 783720896249823262) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 698139315498287116) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 140753863868424) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 90169483231246) (lf 90119)) (node (lf 12282290311) (lf 954863187500105782) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 1008901980485435422) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130538755796418572) (lf 7852564517) (lf 7852564517))) (node (node (lf 9814001136676590682123) (lf 3391829) (lf 1153030366324899862) (lf 9814001136676590682123)) (node (lf 91277957943850287122169894) (lf 1135039060579942512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 7379508371979579588652) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 91269867372582) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 107212047630352) (lf 15570108464) (lf 10134659219)) (node (lf 134702591025317) (lf 8265006115321614434320) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 7822284277342989189172) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 1130537660177088582) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155865) (lf 123151745048606) (lf 135253218738246) (lf 5973155865)) (node (lf 417835) (lf 8855247886883911794712) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1135012667535835200) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 11140382728) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3522863) (lf 82473304375316) (lf 1597579)) (node (lf 1400875) (lf 105558888177728) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 100060793061406) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1130534357884059662) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3408225) (lf 101166076067876) (lf 95117487743115)) (node (lf 35737416622097) (lf 783705503086919696) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097415308) (lf 900814488709169196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127393965) (lf 108862053597232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 83567380250648) (lf 140753863868464) (lf 99516071190675)) (node (lf 65424633159703) (lf 8855391997673941401616) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 8855392017465150701620) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461525) (lf 16846340214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777367054) (lf 900814494413422636) (lf 129757942218856) (lf 10551960982613777367054)) (node (lf 2056347) (lf 8855301930079440338968) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 9298167931624653324364) (lf 6510338079) (lf 6510338079)) (node (lf 141304157569216) (lf 13153894408) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 8707691946493453205524) (lf 11074183301)) (node (lf 59926403964941) (lf 1080973874818842696) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035937878814244998) (lf 954873077803057182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 1098963531162615828) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863536651) (lf 3342701) (lf 140748628820006) (lf 43433863536651)) (node (lf 92487031301390908245950482) (lf 7379472327789397770256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 9298167914032467279916) (lf 16309182611) (lf 16309182611)) (node (lf 7449927727) (lf 16845832248) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327059) (lf 1008913529116033048) (lf 9076770962947600744504) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 954846689523646488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866671304) (lf 9298059833138968330294) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805928259766) (lf 140753461534830) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 303139) (lf 819750800632234030) (lf 9076843038133824847960) (lf 303139)) (node (lf 12685058221) (lf 1080947480969461784) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 90170355646472) (lf 140752589668568) (lf 140752589668568)) (node (lf 3383707) (lf 16375513096) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 1153051256911921172) (lf 11208351879)) (node (lf 130303739076749) (lf 1135023665269669972) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 116554004594718) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742763) (lf 90170355744804) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973577) (lf 3416479) (lf 12348489776) (lf 1140973577)) (node (lf 64325255864357) (lf 7822230214356251344912) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 900815588757667886) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577312605488510992432) (lf 1130533261996294212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13745439023113) (lf 105557613084702) (lf 129755526299716) (lf 13745439023113)) (node (lf 106115288719541) (lf 7084333434206809341976) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 918839882334961728) (lf 1810587) (lf 1810587)) (node (lf 1693418338862825528) (lf 1098959680723648520) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12148056197) (lf 98966985883700) (lf 12148056197) (lf 12148056197)) (node (lf 12819292335) (lf 900814488306286622) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 85221546786828) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 90169349013516) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1107963581577953294) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008906378532118582) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 864790088797028382) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 747682759824424974) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3408215) (lf 130851950936086) (lf 11476787339)) (node (lf 131403384971407) (lf 6641512492847125954576) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 8855247897879028072492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 11141341222) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161207443) (lf 878300893047848976) (lf 16509747248) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 900799095546380304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 9298023803242437673012) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 140754334302278) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007063) (lf 131952334995486) (lf 8781623065464292442182) (lf 119309428007063)) (node (lf 1548459) (lf 7527091320773662916632) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 1080973869248528456) (lf 761933) (lf 761933)) (node (lf 9445872513899808129212) (lf 108856349163528) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3309873) (lf 9002686729286012026900) (lf 1089541)) (node (lf 3154468875) (lf 1008913531800387648) (lf 3154468875) (lf 3154468875)) (node (lf 8412670172896167502018) (lf 1080963973643681822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 1130485979774369812) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552868493) (lf 3195235) (lf 118758262374436) (lf 112711552868493)) (node (lf 62126769446957) (lf 900799095143383056) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322920488879339946054) (lf 8855337969871575646252) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368015970476) (lf 138003205521456) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108257235077) (lf 810737553325326360) (lf 1153029269094957112) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 1134986279256768528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 8855446060660679245876) (lf 5973401625) (lf 5973401625)) (node (lf 1135041812513980596) (lf 1108004265991782488) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 794655) (lf 918841537910636588) (lf 17181769832) (lf 794655)) (node (lf 4362575917) (lf 900803494129762328) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 1080987063388209230) (lf 778319) (lf 778319)) (node (lf 1157563658807279808) (lf 1071964470836232200) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1105927) (lf 3522875) (lf 9002893894868871446548) (lf 1105927)) (node (lf 59926403915789) (lf 1008918479804039244) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 1135017065582231582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 738675561106538518) (lf 7584161865) (lf 7584161865))) (node (node (lf 96216999387275) (lf 3457393) (lf 1153030367398641702) (lf 96216999387275)) (node (lf 12282388627) (lf 8855211853688846254096) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 7084369475098456277038) (lf 46734814781461) (lf 46734814781461)) (node (lf 131957436268774) (lf 1130534360702631992) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 84023517438318590189256710) (lf 1134996726496591896) (lf 9076870042139403075640) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1134990677302820888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627771322520) (lf 8265096208204882935862) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 135805928259766) (lf 140754334695542) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1351843) (lf 107214061289518) (lf 1153052362060709992) (lf 1351843)) (node (lf 4362592311) (lf 8855392002071987912728) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 108862053597192) (lf 827459) (lf 827459)) (node (lf 3260681) (lf 1062968266563715080) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 7305658333195195957270) (lf 13356032135)) (node (lf 1062952877763674252) (lf 131948912230467) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 127556839325892) (lf 123151745466398) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726059) (lf 1130512369127571492) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 3539325) (lf 1107986671322202160) (lf 26939175837705)) (node (lf 93091568025198314593337380) (lf 9297969740255699828752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 8265060175009817395246) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 1130537660042870852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410071) (lf 109955995164702) (lf 17181474884) (lf 3825410071)) (node (lf 106115288719513) (lf 783709903817916440) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 9298077853035035983936) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 82466593488904) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565637) (lf 107214464008244) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575921) (lf 94563771711518) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 1130511268005314572) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 108861046964236) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 127552879132686) (lf 1335429)) (node (lf 15637880999) (lf 1135007172595253302) (lf 15637880999) (lf 15637880999)) (node (lf 46734412161093) (lf 954862082686615582) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 882790748645785614) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167489035) (lf 3359067) (lf 9076770944255903072278) (lf 5167489035)) (node (lf 855780147877691534) (lf 7526956208386795044880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 819749695953223724) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1071947981182058534) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677893651) (lf 954842291477176336) (lf 1108004263508508720) (lf 1677893651)) (node (lf 9002857885867424645268) (lf 9298059812248247402512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 8265060178308352278580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679221) (lf 16846225512) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850667668) (lf 138546787147806) (lf 9076870049835984470086) (lf 972878684850667668)) (node (lf 1564843) (lf 8855256894083166552088) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 9298113886230101524552) (lf 16980386013) (lf 16980386013)) (node (lf 210014640521278) (lf 134148203610120) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 91269397528596) (lf 4630585349)) (node (lf 15772000427) (lf 918844280247222339) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 105558351282206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 828747553519894548) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401546) (lf 3178857) (lf 134151425392676) (lf 918828891648401546)) (node (lf 11216124826914795126800) (lf 79170608807952) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12322920488879339913230) (lf 8265060173910305767468) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211051) (lf 138005084799024) (lf 7584211051) (lf 7584211051))) (node (node (lf 954862087250813074) (lf 900803493190197272) (lf 118759604551736) (lf 954862087250813074)) (node (lf 101717107859607) (lf 774702701744472088) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 864791189248278582) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 204817) (lf 94563771899948) (lf 17181802604) (lf 204817)) (node (lf 499765) (lf 918817892102406168) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 9298167936022699835476) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1044943972181000200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 127553281785876) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 5772001347) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 1008918473160097822) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 891797948437413910) (lf 15638257865) (lf 15638257865))) (node (node (lf 783705509597364358) (lf 3408249) (lf 130853024677926) (lf 783705509597364358)) (node (lf 1482805) (lf 783705505234534416) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 7379562416274619760686) (lf 51132995510293) (lf 51132995510293)) (node (lf 131957436235950) (lf 140749837656120) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 819738705199775878) (lf 95662008287262) (lf 108864805060676) (lf 819738705199775878)) (node (lf 3825655861) (lf 7379472332187444281368) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 9298167919530025418806) (lf 778323) (lf 778323)) (node (lf 7986815065) (lf 675621309442588680) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 1153056760509939822) (lf 1351717)) (node (lf 4228309039) (lf 1134990677303279640) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 138004682096648) (lf 1892581) (lf 1892581)) (node (lf 3522827) (lf 1108013059601661960) (lf 3522827) (lf 3522827)))) (node (node (node (lf 9739988966106397196292) (lf 3457357) (lf 972859988790083606) (lf 9739988966106397196292)) (node (lf 61026184060971) (lf 1080987066810892384) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 1135030259721961502) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1044925283906158628) (lf 1941613) (lf 1941613))) (node (node (lf 9731948684) (lf 3441023) (lf 972885277557686320) (lf 9731948684)) (node (lf 101716973740181) (lf 819734302790434832) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 1008901980485763118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731837160) (lf 140754334285892) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846103) (lf 5235040286) (lf 9076770969544670511172) (lf 48932092846103)) (node (lf 12416622745) (lf 6715425574329711493144) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 1080969471202017344) (lf 2056395) (lf 2056395)) (node (lf 1711436585663037532) (lf 972859988789870600) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 56628540203047) (lf 1080962877555081268) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728441) (lf 810743593928343582) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 972862741059141644) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 130851279847436) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 1153051256375050252) (lf 90117)) (node (lf 12282355879) (lf 900827140072210486) (lf 12282355879) (lf 12282355879)) (node (lf 140750441922744) (lf 95662746484766) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1098963530625744908) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143287027277828) (lf 3457359) (lf 8781478923887937257494) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 1135030264486920288) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 7527055302971760164908) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1107975678689460260) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 878285499884830736) (lf 1107994367903711280) (lf 1204243)) (node (lf 103916265447589) (lf 864770298527350800) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 8264961099116549947444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1990771) (lf 1071965573368102982) (lf 1990771) (lf 1990771))) (node (node (lf 48929945329673) (lf 10939449374) (lf 129755660517446) (lf 48929945329673)) (node (lf 499755) (lf 7822230218754297856024) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 9298113881832055013440) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 1071946878649925640) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3359023) (lf 9076870019049658892302) (lf 1597575)) (node (lf 127555698213028) (lf 107215269249088) (lf 127555698213028) (lf 127555698213028)) (node (lf 97926681115943859833552900) (lf 864791188308672542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 972862741193359374) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167489029) (lf 3539291) (lf 11006246948) (lf 5167489029)) (node (lf 35737416622125) (lf 8855121781696298680336) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062962225558880396) (lf 864785692227010604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 140754334040102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3556941829) (lf 1134986279256612880) (lf 1108016358136594480) (lf 3556941829)) (node (lf 65424767508503) (lf 1080943082922950672) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 1135006070466002996) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 16375832692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 172045) (lf 878300894926897196) (lf 134154915053656) (lf 172045)) (node (lf 2056371) (lf 7822284261949826400280) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 9298239987019668127816) (lf 6510338135) (lf 6510338135)) (node (lf 141304224555201) (lf 1062950674377408520) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 140747420860436) (lf 10000375941)) (node (lf 26941055131685) (lf 109956934729795) (lf 26941055131685) (lf 26941055131685)) (node (lf 126457260597442) (lf 1135012667535654942) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040911015) (lf 16845537300) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 3195245) (lf 1153056755543883812) (lf 43432789811215)) (node (lf 3557187603) (lf 6641602564839673528336) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 1080958476085805100) (lf 5839151123) (lf 5839151123)) (node (lf 7449960495) (lf 891813891691561016) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238650343447) (lf 83568655622168) (lf 8560262128882793775160) (lf 30238650343447)) (node (lf 135802505322663) (lf 900803493189894168) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493337) (lf 900819986267308086) (lf 123709622493337) (lf 123709622493337)) (node (lf 65428660084791) (lf 1130537662861443182) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 794689) (lf 1135001675037114412) (lf 17181868148) (lf 794689)) (node (lf 12953559221) (lf 9298077831044803428376) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 85221546491912) (lf 123709958095064) (lf 123709958095064)) (node (lf 3482023) (lf 15570108424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 17181081620) (lf 4764917767)) (node (lf 130303739125901) (lf 116561319477332) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101532535098123534404) (lf 123151745400862) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1925227) (lf 1107970730551590934) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3219847) (lf 9076897053841562697766) (lf 9346855575561)) (node (lf 64324987412517) (lf 7379508356586416799760) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 8855301942174068244526) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913457) (lf 16845930564) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100065692762246) (lf 100060054863902) (lf 1153030369411907652) (lf 100065692762246)) (node (lf 3825639449) (lf 8264916047727113371672) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 8265042170506912530496) (lf 1810643) (lf 1810643)) (node (lf 7852466233) (lf 972858889278226440) (lf 7852466233) (lf 7852466233))) (node (node (lf 12148121765) (lf 864790095440904244) (lf 12148121765) (lf 12148121765)) (node (lf 516127) (lf 810742494416699422) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 698140415009931276) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 78074720927756) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 9529851918) (lf 155655)) (node (lf 15503646887) (lf 100066497577014) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1080959575597105182) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 698139315632504846) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3424597) (lf 118757322850326) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 684626310210977808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153092) (lf 7527082324569524437036) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 1130504672680280102) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 774698305241579536) (lf 15838576688) (lf 12013707411)) (node (lf 134702591025301) (lf 8855301925681393827856) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 864790090273521716) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 1107994370387132486) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846089) (lf 123156241842206) (lf 17181491270) (lf 48932092846089)) (node (lf 1414164371881738282) (lf 9297969744653746339864) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389369941) (lf 8855446067257749012544) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 1071947978161569800) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3178801) (lf 7969669061156398088212) (lf 1335443)) (node (lf 3154485291) (lf 107215269314624) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 954863182198259742) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 1107970730014720014) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787531) (lf 3490145) (lf 9076626836764408348708) (lf 112709673787531)) (node (lf 62126769446959) (lf 810727101253795856) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028197556295) (lf 7822320301741961707564) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 138001997414448) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108257235091) (lf 107212584501272) (lf 140753998102576) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 9298113855443775946768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 9298113875234985246772) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664461493) (lf 2097307) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253977) (lf 900814488306475052) (lf 130857453863016) (lf 253977)) (node (lf 9224227824150015983770) (lf 9298023787849274884120) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 1008922871206674510) (lf 6376054863) (lf 6376054863)) (node (lf 141304157438144) (lf 972885277557686280) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 8781478922788425629716) (lf 13221666949)) (node (lf 26941055082509) (lf 1135017065582231619) (lf 26941055082509) (lf 26941055082509)) (node (lf 126457193447558) (lf 109956934729758) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908841) (lf 1130538756333289492) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3285391) (lf 107763280150566) (lf 43433863667727)) (node (lf 12282405043) (lf 7527046280379342618640) (lf 12282405043) (lf 12282405043)) (node (lf 1089987672217763986) (lf 810743595673223214) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7449731119) (lf 1130522266074546232) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 1080953530968047640) (lf 9003056044246666379320) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 83568655319064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866671256) (lf 8265060179407863906358) (lf 123159866671256) (lf 123159866671256)) (node (lf 16577872054) (lf 1108019659154571380) (lf 16577872054) (lf 16577872054))) (node (node (lf 319523) (lf 819750794189783086) (lf 9076870059731589120088) (lf 319523)) (node (lf 16980091061) (lf 1134990677303214104) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652184) (lf 10402267144) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178761) (lf 16509747208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 9076897043945958047764) (lf 13355835527)) (node (lf 846771849111306380) (lf 1135023667417153620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 1008922871206674462) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355938164705535279146) (lf 828752501791981604) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 26939175854089) (lf 3441021) (lf 1062950674377408560) (lf 26939175854089)) (node (lf 64325255864341) (lf 810727103535677456) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 8265042160611307880494) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792662171696) (lf 1071964473856475204) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 31337759301653) (lf 107215269134366) (lf 130855037943876) (lf 31337759301653)) (node (lf 12416639157) (lf 7379481339386699038744) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 7822338327135587500096) (lf 1827027) (lf 1827027)) (node (lf 1693418338862694456) (lf 1107966880112607240) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 15369412773) (lf 954862087988478004) (lf 15369412773) (lf 15369412773)) (node (lf 105565935550638) (lf 918828887084204062) (lf 105565935550638) (lf 105565935550638)) (node (lf 1990891) (lf 828747552983023628) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 9395634188) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 107761669537806) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1008913531129298998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 900818886352863262) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 85221681004558) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3424599) (lf 134150485868566) (lf 13624270987)) (node (lf 105015105872015) (lf 6715299469142098378768) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 9297969755648862617644) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 16845684774) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 2097200) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 900799096083251216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 7527172400960118521908) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 14496784472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007061) (lf 131948912074782) (lf 9076770970644182138950) (lf 119309428007061)) (node (lf 1548443) (lf 819738700300075032) (lf 1548443) (lf 1548443)) (node (lf 1024093) (lf 1135017065582280776) (lf 1024093) (lf 1024093)) (node (lf 9335178535360133824700) (lf 393224) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3195187) (lf 90169885884436) (lf 872488965)) (node (lf 7181033515) (lf 1080969471201927232) (lf 7181033515) (lf 7181033515)) (node (lf 7822338331541218279556) (lf 1135007169977434142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 738675560972320788) (lf 7986798631) (lf 7986798631))) (node (node (lf 774698310208405636) (lf 3228003) (lf 127554355527716) (lf 774698310208405636)) (node (lf 62125695672337) (lf 918813493921300496) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322848423038629232654) (lf 9298059827641410191404) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298226494919463764140) (lf 127553751547952) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 819744752580083736) (lf 108863999754296) (lf 117110136316053)) (node (lf 101717107957927) (lf 8855446040869469945872) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 9298167918430513791028) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 1130538760896692312) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 2080579601) (lf 94568939372588) (lf 130857722298476) (lf 2080579601)) (node (lf 532541) (lf 8265042148516679974936) (lf 532541) (lf 532541)) (node (lf 6375989279) (lf 1135030259721961550) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 140750642249736) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 108861583835156) (lf 1006706695)) (node (lf 90671650296583557193433100) (lf 1080976073842098252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 112155421147166) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 747682760361295894) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387271) (lf 3482023) (lf 118758396592166) (lf 96216999387271)) (node (lf 16308953267) (lf 9297933711458680799248) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 819750794927980590) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080995317913796782) (lf 1130537659237564472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546404981246148614) (lf 1135014318682636312) (lf 1153052358839484472) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 6420241640352802766872) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1008906378532274230) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 9395339272) (lf 7986913385) (lf 7986913385))) (node (node (lf 1368227) (lf 954858789453594670) (lf 9076897090125446414440) (lf 1368227)) (node (lf 4362592303) (lf 9298113859841822457880) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 1269768) (lf 827427) (lf 827427)) (node (lf 3293449) (lf 1071975465952673800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 891803995751956615) (lf 3375433) (lf 91269531746326) (lf 891803995751956615)) (node (lf 1062952877763625100) (lf 138549404860502) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 127557845983430) (lf 131948912230430) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943819) (lf 11007123492) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473613) (lf 3359103) (lf 140749836845104) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 7084369458605781860368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 95663283617838) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 1107993270875504708) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5972893719) (lf 109964249595934) (lf 8560262135479863541828) (lf 5972893719)) (node (lf 12416639129) (lf 8264925054926368129048) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 954868679756595264) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 828744798566531080) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 1008900880973791262) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 891797947766325260) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 7969885229540465754124) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 130851414065166) (lf 1597573)) (node (lf 15637880997) (lf 1135014320695902262) (lf 15637880997) (lf 15637880997)) (node (lf 46734143692805) (lf 98961818288158) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547845) (lf 1130511268139532302) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020038157) (lf 3391835) (lf 9076843001849941131286) (lf 3020038157)) (node (lf 1071961176664260774) (lf 684626313432203280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 8264961094718503436332) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 1130537658029604902) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3556941843) (lf 107212048089104) (lf 140751984590896) (lf 3556941843)) (node (lf 1499191) (lf 7822338300747308433424) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8855355988668131672116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 15838961772) (lf 8389566549) (lf 8389566549))) (node (node (lf 118759605084310) (lf 138551552344094) (lf 1153056757825585222) (lf 118759605084310)) (node (lf 1564827) (lf 9297978751853001097240) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1008916274136924232) (lf 14832804045) (lf 14832804045)) (node (lf 210014103650366) (lf 135247849455624) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 9932505108) (lf 2483134469)) (node (lf 11745452171) (lf 918844288233209928) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 954868679756480542) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 882790749048438804) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3211625) (lf 135250937036836) (lf 918828891447050372)) (node (lf 11216124835161333678096) (lf 1008885487810887696) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100949364644899552838074382) (lf 9298077842039919706156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 135250333057072) (lf 7584211023) (lf 7584211023))) (node (node (lf 7822230218758660702340) (lf 89620398850072) (lf 127555697705016) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 783709901133430808) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 864791189785149494) (lf 6510288969) (lf 6510288969)) (node (lf 974963) (lf 1108013062084804712) (lf 974963) (lf 974963))) (node (node (lf 532505) (lf 1008900885470511148) (lf 134156391448686) (lf 532505)) (node (lf 8389107765) (lf 7822338305145354944536) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 9298239993616737894484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326211) (lf 1062958370958917640) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 129752305074196) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 123151745400899) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 1080976068271767582) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 10403102742) (lf 16175145189) (lf 16175145189))) (node (node (lf 95667176464522) (lf 3424633) (lf 135251071254566) (lf 95667176464522)) (node (lf 31339638579237) (lf 783705505771405328) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 7527136368864564609070) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 140754334187576) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83573018345606) (lf 107214061027358) (lf 7969885260326791331908) (lf 83573018345606)) (node (lf 4362543159) (lf 7527046284777389129752) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 7527172407557188288576) (lf 778315) (lf 778315)) (node (lf 7986815033) (lf 747678904554258440) (lf 7986815033) (lf 7986815033))) (node (node (lf 10773132750418740527108) (lf 1080959579020197934) (lf 1153056760912593012) (lf 10773132750418740527108)) (node (lf 4228309023) (lf 8855446045267516456984) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 138005084798984) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 140753326931976) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 1062931982679670806) (lf 79791760533807327459983364)) (node (lf 26941189316623) (lf 1080987063388209219) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181279307) (lf 1135039055815114782) (lf 7181279307) (lf 7181279307)) (node (lf 62129722712141) (lf 1062939682415673380) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731948684) (lf 3473791) (lf 140750642249776) (lf 9731948684)) (node (lf 134702591025331) (lf 8264961079325340647440) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 1080959575597432878) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507124990184) (lf 13288824902) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1677893641) (lf 13086867486) (lf 1153040265016705092) (lf 1677893641)) (node (lf 12953526425) (lf 7084360455804573614104) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 1135012667535769664) (lf 1663131) (lf 1663131)) (node (lf 1711436585663037500) (lf 1062931982679457800) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10846928735012479320070) (lf 1080962874132160564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624304824) (lf 819750793317302302) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1044920335097200652) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 134149814779916) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 9076870017950147264524) (lf 286725)) (node (lf 11745419399) (lf 918841538581725238) (lf 11745419399) (lf 11745419399)) (node (lf 140750441906360) (lf 954858784151683102) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1130537656284774412) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3539279) (lf 107762206408726) (lf 1138699)) (node (lf 61026049810471) (lf 1135039058432458864) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 8264925065921484406828) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 140748495478820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 89619861585936) (lf 140750776483888) (lf 1543675923)) (node (lf 103916265447573) (lf 7822284257551779889168) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 8855256909476329340980) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913395) (lf 1130534361642156102) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410057) (lf 5771911198) (lf 130855172161606) (lf 3825410057)) (node (lf 516147) (lf 810731501582188568) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1008911876090413120) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 140748494503944) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3457327) (lf 1153056754067488782) (lf 1204363)) (node (lf 15570763942) (lf 954870336271843392) (lf 15570763942) (lf 15570763942)) (node (lf 117111747322053) (lf 900819985864507422) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 1044920335231418382) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167751181) (lf 3318163) (lf 1071946878650023972) (lf 5167751181)) (node (lf 26941189365777) (lf 9297843639466133225488) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472097464460) (lf 8265006130714777223212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 138001057775664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704687637) (lf 1135014318145765392) (lf 140753461166128) (lf 5704687637)) (node (lf 30239992635415) (lf 954842291611795472) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 954862082821095476) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576213) (lf 16846323828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072875734794252) (lf 819749701120606252) (lf 135254426697816) (lf 1279072875734794252)) (node (lf 1400987) (lf 864774697110732824) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 1008918473160179788) (lf 6510338127) (lf 6510338127)) (node (lf 141303419248833) (lf 140749836845064) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 101165002326036) (lf 11074117765)) (node (lf 59926672416811) (lf 109964249710664) (lf 59926672416811) (lf 59926672416811)) (node (lf 109964519030918) (lf 918844280247222302) (lf 109964519030918) (lf 109964519030918)) (node (lf 16577781959) (lf 1044920335634071572) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863553039) (lf 3244397) (lf 11140464678) (lf 43433863553039)) (node (lf 7717953587) (lf 6715389541134645952528) (lf 7717953587) (lf 7717953587)) (node (lf 16309199059) (lf 1135001672419557420) (lf 16309199059) (lf 16309199059)) (node (lf 61030076637231) (lf 1130512370469748792) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47830836387863) (lf 107212584960024) (lf 8781623057767711047736) (lf 47830836387863)) (node (lf 135801968320663) (lf 918817891967811608) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307448473) (lf 8265042165009354391606) (lf 119311307448473) (lf 119311307448473)) (node (lf 7986667575) (lf 1108016360619688046) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362280977) (lf 1135014320024813612) (lf 17181884534) (lf 4362280977)) (node (lf 12953559213) (lf 83568655712280) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 85222083428360) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3514795) (lf 15838576648) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 9076843000750429503508) (lf 4765048839)) (node (lf 103915460010125) (lf 1008922877850550356) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125765) (lf 131948912164894) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 1130538756467507222) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973581) (lf 3375485) (lf 1153055656166457382) (lf 1140973581)) (node (lf 64324987412501) (lf 7527082309176361648144) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 9298023799943902789678) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695729) (lf 1130522266879852612) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 107214597963806) (lf 118760409858116) (lf 1253401)) (node (lf 4362543129) (lf 8855211858086892765208) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 7047159865) (lf 1062930883167813640) (lf 7047159865) (lf 7047159865))) (node (node (lf 11611185285) (lf 918833290969448500) (lf 11611185285) (lf 11611185285)) (node (lf 12953575607) (lf 819749693805658142) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 8781289767206029213708) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 1071934784022118414) (lf 548871)) (node (lf 15503515783) (lf 107214598225974) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 1135002771930857502) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 698140415144149006) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3539285) (lf 127553416003606) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 6346364587667236257808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249052438445024641036) (lf 7822230229749414133804) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016824881924623630434348) (lf 882796796832153638) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161191059) (lf 878296495001272336) (lf 15972810800) (lf 14161191059)) (node (lf 134702322458773) (lf 9298023783451228373008) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 8265006135112823734324) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 1130538759688732742) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 123151745310750) (lf 8560262136579375169606) (lf 101715094462613)) (node (lf 1564861) (lf 7084369463003828371480) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 9298167925027583557696) (lf 761941) (lf 761941)) (node (lf 9445872513900345131196) (lf 101158828245000) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3211569) (lf 8707538824106122330132) (lf 1597587)) (node (lf 3020251147) (lf 1008911880586788928) (lf 3020251147) (lf 3020251147)) (node (lf 125908377247941) (lf 100061329932318) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 140747891392526) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3514795) (lf 107763145932836) (lf 95117487743109)) (node (lf 62125695688721) (lf 819734300642754576) (lf 62125695688721) (lf 62125695688721)) (node (lf 61029271330887) (lf 900814489246040108) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368016167084) (lf 1269808) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 774708756306296856) (lf 107764488110136) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 1008885487811346448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 1008905279020646452) (lf 6510288983) (lf 6510288983)) (node (lf 139104664330421) (lf 2097403) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253969) (lf 900827139401121836) (lf 134155988795496) (lf 253969)) (node (lf 1548349) (lf 7527172385566955733016) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 123151745466446) (lf 778327) (lf 778327)) (node (lf 1157563658807279808) (lf 1044942872669356040) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 9076626827968315326484) (lf 13221798021)) (node (lf 59926672416805) (lf 1135017070347386952) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 1008916274136809502) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 140747891441684) (lf 7584161893) (lf 7584161893))) (node (node (lf 81604190059559036492267526) (lf 3375473) (lf 108862791794726) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 7822194185559232315408) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8264952088618760306734) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 1130531062167699512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832446984199) (lf 1080947480969371672) (lf 9076843020541638803512) (lf 47832446984199)) (node (lf 9076626847213796245654) (lf 1008889885857398808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311240331416) (lf 100061330128950) (lf 119311240331416) (lf 119311240331416)) (node (lf 135805928259766) (lf 1130538762775740532) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 352291) (lf 900815593925050414) (lf 9076897081329353392216) (lf 352291)) (node (lf 16980091053) (lf 954846689658306584) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 138001057775624) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 2097160) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 1153055654958497812) (lf 11208417415)) (node (lf 1062952877763674276) (lf 123151745466435) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258756) (lf 1080980466318344222) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 882795697320525860) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288473615) (lf 3473789) (lf 1071957873766367280) (lf 3288473615)) (node (lf 64324987297813) (lf 8264952072126085890064) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 8855337970971087274030) (lf 134705007239381) (lf 134705007239381)) (node (lf 1657386792662138928) (lf 1130534361507938372) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48929945346069) (lf 109955994902558) (lf 134153572876356) (lf 48929945346069)) (node (lf 101717107974297) (lf 7527055291976643887128) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 8265060184905422045248) (lf 1827019) (lf 1827019)) (node (lf 1693418338057388088) (lf 738672804676943880) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 15369281669) (lf 954870335466537012) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 94563234840606) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1130504670935449612) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 1107962482066325516) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 108861181181966) (lf 1138821)) (node (lf 12416508069) (lf 1080963977066709046) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 918833285130780702) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 828747553117241358) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 135249997512726) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7084234350616960499728) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 7379517379178834346028) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1130522264866586662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 1062968266563715120) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 8265042144118633463824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8265042163909842763828) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 16846094424) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 131954482479134) (lf 1153040265150922822) (lf 101165338640532)) (node (lf 2056381) (lf 819738700836945944) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 8265096218100487585864) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 118753161773064) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 11745468587) (lf 1080971125838446656) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 900825483422728222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 747682760227078164) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3309923) (lf 129753378816036) (lf 918813498284261508)) (node (lf 62126769446929) (lf 79170071937040) (lf 62126769446929) (lf 62126769446929)) (node (lf 12322920480632667160590) (lf 7822338316140471222316) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298240007367613317292) (lf 130852286480432) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810731505810817156) (lf 864780748853870616) (lf 9076689898154307928120) (lf 810731505810817156)) (node (lf 101717107957911) (lf 9298167898639304491024) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 9298239976024551850036) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 1071984265065775208) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4362330137) (lf 954857689941966892) (lf 134156257230956) (lf 4362330137)) (node (lf 8389140541) (lf 8855337958876459368472) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 1080980466318360660) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 13288128520) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 9076689878363098628116) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 1135019269370642508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745223) (lf 954875276826345502) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 882790749182656534) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783705509597364358) (lf 3252619) (lf 127554489745446) (lf 783705509597364358)) (node (lf 16308920467) (lf 7084333429808762830864) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 8264961095818015064110) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 1107986673805738040) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 94568939094046) (lf 9076897063737167347768) (lf 100615582834835)) (node (lf 35737953558581) (lf 6641602569237720039448) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1080963973643943990) (lf 761939) (lf 761939)) (node (lf 7986913369) (lf 9529573384) (lf 7986913369) (lf 7986913369))) (node (node (lf 1400995) (lf 95663283527726) (lf 1153055660864077932) (lf 1400995)) (node (lf 4362592287) (lf 1008889885857857560) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 2056200) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 1108004263508508680) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852209159) (lf 3375437) (lf 891795194289455126) (lf 40133852209159)) (node (lf 1433647) (lf 138546787303491) (lf 1433647) (lf 1433647)) (node (lf 127557845983428) (lf 138546787303454) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040943787) (lf 16845668388) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473609) (lf 3383707) (lf 891820483057057840) (lf 3288473609)) (node (lf 93091568025198314593222676) (lf 7379517363785671557136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 1008901980485697582) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 1130538759554515012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759301641) (lf 112155286855710) (lf 8707836088069808390212) (lf 31337759301641)) (node (lf 12953526453) (lf 8855220865286147522584) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 105558888267840) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 891795194289242120) (lf 2056427) (lf 2056427))) (node (node (lf 1368103) (lf 1008905279020490804) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 1080958476085461022) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 10403020812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1153030365653811212) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 134149948997646) (lf 1138823)) (node (lf 12349391012) (lf 900825483422752832) (lf 12349391012) (lf 12349391012)) (node (lf 97926090784102505085681668) (lf 1008905279020367902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 891797947900542990) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167521805) (lf 3440987) (lf 1153056754604359702) (lf 5167521805)) (node (lf 1071952929991475342) (lf 7822104113566684741648) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 9297978762848117375020) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 1107976778201088038) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3556974613) (lf 1008895936393117712) (lf 1099008059235991600) (lf 3556974613)) (node (lf 31339772796967) (lf 8265060158517142978576) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511405016791359471638) (lf 9298077846437966217268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 16846258284) (lf 8389566517) (lf 8389566517))) (node (node (lf 118759605084308) (lf 783720904101576748) (lf 127557845188696) (lf 118759605084308)) (node (lf 2056383) (lf 7379562404179991855128) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 1135017065582346312) (lf 16980353237) (lf 16980353237)) (node (lf 1720439936224313406) (lf 17180262408) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 1062930883168043028) (lf 2483200005)) (node (lf 15772016811) (lf 109962102161480) (lf 15772016811) (lf 15772016811)) (node (lf 47834058006599) (lf 105558888153118) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 1130511268542185492) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401540) (lf 3309929) (lf 17181212708) (lf 918828891648401540)) (node (lf 11216124835161333661712) (lf 1080943082922557456) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 1008900880974069804) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 138005219033136) (lf 7584210991) (lf 7584210991))) (node (node (lf 954862087049461892) (lf 954852741401444376) (lf 130854232637496) (lf 954862087049461892)) (node (lf 135802102669463) (lf 810731499300306968) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288921) (lf 8265006136212335362102) (lf 6510288921) (lf 6510288921)) (node (lf 974935) (lf 1130534364192292972) (lf 974935) (lf 974935))) (node (node (lf 794649) (lf 1008913530458210348) (lf 135255903092846) (lf 794649)) (node (lf 499757) (lf 918817892639277080) (lf 499757) (lf 499757)) (node (lf 141302345490649) (lf 1080987063388209238) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 1071965570347876360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 130851816718356) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 123158389325902) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 1135019264605519902) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 16845553686) (lf 15638241481) (lf 15638241481))) (node (node (lf 95667176464518) (lf 3449251) (lf 17181229094) (lf 95667176464518)) (node (lf 31339638579221) (lf 8264925050528321617936) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 864786791201767470) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 891820488761327684) (lf 1974385) (lf 1974385))) (node (node (lf 100065759912082) (lf 98966985670686) (lf 8560181070686570725444) (lf 100065759912082)) (node (lf 3825655833) (lf 774702704026288152) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 900825483825446976) (lf 680011) (lf 680011)) (node (lf 7986683961) (lf 828743699054886920) (lf 7986683961) (lf 7986683961))) (node (node (lf 10773348923200854310916) (lf 1080971124630487086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516151) (lf 9298167903037351002136) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 17181138952) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1099009158747635720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3539277) (lf 1071939182068629526) (lf 9740205138888510980100)) (node (lf 61026184060967) (lf 1080987068958376032) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214667) (lf 6641611587432091074604) (lf 5302214667) (lf 5302214667)) (node (lf 62129722712109) (lf 1071946881670430756) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731948684) (lf 3506559) (lf 13288128560) (lf 9731948684)) (node (lf 99517816152213) (lf 8855256889685120040976) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 8855446057362144362542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663541484) (lf 16845946950) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3825410069) (lf 116559171977246) (lf 1153051260133146692) (lf 3825410069)) (node (lf 864792845495992472) (lf 7379508360984463310872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 954868679890862144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436585662906428) (lf 1098960780235292680) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10847144912193109418018) (lf 1135006073083625524) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 864786790262095902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1062934733606715404) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 135249326424076) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 81373390077966) (lf 548869)) (node (lf 15503581351) (lf 100066497511478) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 95663283355678) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1107970729880502284) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3375445) (lf 108861718052886) (lf 1006739467)) (node (lf 61026049777679) (lf 1135039055815114819) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 8855220876281263800364) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930162339885) (lf 140754334023716) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5570224147) (lf 79169333739536) (lf 14496235568) (lf 5570224147)) (node (lf 101716973625493) (lf 864770299064221712) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 7379562419573154644020) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577896691) (lf 1098987171132375110) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972893705) (lf 13086933022) (lf 134153707094086) (lf 5972893705)) (node (lf 516139) (lf 8264952076524132401176) (lf 516139) (lf 516139)) (node (lf 794717) (lf 1080969471202082880) (lf 794717) (lf 794717)) (node (lf 141304224653501) (lf 891803990382395400) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3506479) (lf 6789077440436839301140) (lf 1335435)) (node (lf 15570763940) (lf 105564055715904) (lf 15570763940) (lf 15570763940)) (node (lf 112713432342661) (lf 918834384642424862) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1071941932995690510) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 140748494602276) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 774698303697960976) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 8855301941074556616748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 138001863180336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840614172431630340) (lf 89620398456856) (lf 1108019656671526960) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 8265096187314162008080) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 8265096207105371308084) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576181) (lf 16510050422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080563215) (lf 878301994438541356) (lf 17181638744) (lf 2080563215)) (node (lf 2056363) (lf 8265006119719660945432) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 8855446073854818779212) (lf 794719) (lf 794719)) (node (lf 141304157569248) (lf 891820483057057800) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221601413) (lf 3309881) (lf 7969822183543728963604) (lf 13221601413)) (node (lf 59926403964965) (lf 1008916280780783688) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 109956397858846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 1071941933398343700) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794827) (lf 3309933) (lf 1107976775717486630) (lf 43432789794827)) (node (lf 7717969971) (lf 7084324422609508073488) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 8855446056262632734764) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 12349300792) (lf 7449927759) (lf 7449927759))) (node (node (lf 47832447000599) (lf 1008889885857701912) (lf 9002983986652628320312) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 83568118448152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622395033) (lf 8855337975369133785142) (lf 123709622395033) (lf 123709622395033)) (node (lf 16577872102) (lf 1130538762373087342) (lf 16577872102) (lf 16577872102))) (node (node (lf 10625756967207314849808) (lf 810743601377476654) (lf 9003056061838852423768) (lf 10625756967207314849808)) (node (lf 16980123837) (lf 1008889885857792024) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 85222217662472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 15972810760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 9003074038853966594068) (lf 10134610055)) (node (lf 130304812884133) (lf 1080980466318344259) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 138546787237918) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 747687708499165220) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175854093) (lf 3391869) (lf 1153056755678101542) (lf 26939175854093)) (node (lf 31339638464533) (lf 810727102998806544) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 900815588220796974) (lf 134704738771155) (lf 134704738771155)) (node (lf 1657386792662171752) (lf 1044942876092203076) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1677910037) (lf 105564055535646) (lf 127556503011396) (lf 1677910037)) (node (lf 11511056563710617616408) (lf 9297933715856727310360) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056413) (lf 9298059838636526469184) (lf 2056413) (lf 2056413)) (node (lf 1693418338862825560) (lf 1071938082556772360) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15369347237) (lf 918841538447507508) (lf 15369347237) (lf 15369347237)) (node (lf 12953575599) (lf 864785690750451742) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 747682759690207244) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 9076437672385918910476) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1098956382188994574) (lf 155659)) (node (lf 100617059360903) (lf 1008906383028650038) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 819754091852234782) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 738675560569667598) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3359063) (lf 129752439291926) (lf 13624254603)) (node (lf 96218744414351) (lf 6420151563962208682000) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 8264952087519248678956) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 891803996086911014) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 810727101253836816) (lf 16375513136) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 7527172381168909221904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 8855301945472603127860) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880243) (lf 140750777180230) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507029) (lf 123158389325854) (lf 8707836089169320017990) (lf 119307280507029)) (node (lf 1548467) (lf 7379517368183718068248) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1008916274136858696) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 107756703318024) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 8781325800401094754324) (lf 7158066364012550996100)) (node (lf 7181017131) (lf 1008911876090257472) (lf 7181017131) (lf 7181017131)) (node (lf 117111747289221) (lf 1008906378532012062) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 698140415546802196) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 3162467) (lf 108862657576996) (lf 112709673787525)) (node (lf 35737416605713) (lf 864770297587548176) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028197523471) (lf 8265042159511796252716) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855504637150434525356) (lf 2056240) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190661) (lf 783715955561054232) (lf 7969876246530466807864) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 1080943082923016208) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 1080962874132316212) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980628) (lf 1130534362850115672) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 532511) (lf 918828892922937388) (lf 135255500439656) (lf 532511)) (node (lf 4362575925) (lf 900803493592891416) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 131948912230478) (lf 6376054815) (lf 6376054815)) (node (lf 141303352131776) (lf 1062957271447273480) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 882795696851353733) (lf 3473723) (lf 107762072190996) (lf 882795696851353733)) (node (lf 59926672416781) (lf 1008918473160097859) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 1080973869248479262) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258185) (lf 140754333892628) (lf 7047258185) (lf 7047258185))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 8781541983078813581350) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 8264916043329066860560) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158341) (lf 8855247898978539700270) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192058031) (lf 1071957876786708536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84022336846697872777953286) (lf 1080971123154092056) (lf 1153051259327840312) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1080947480969068568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866572952) (lf 1008906378532208694) (lf 123159866572952) (lf 123159866572952)) (node (lf 16577773750) (lf 140753998405750) (lf 16577773750) (lf 16577773750))) (node (node (lf 417827) (lf 900827139535339566) (lf 1153056759033544792) (lf 417827)) (node (lf 1564735) (lf 8265096191712208519192) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 107762541953032) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 1044953867785797640) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 90170020102166) (lf 13355901063)) (node (lf 1062944631225090188) (lf 123158389325910) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118760746303684) (lf 1135023662652096542) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 891802896575283236) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 3506557) (lf 1098979471933243440) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 8855247882485865283600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 9298059828740921819182) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107241) (lf 1098986071620747332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910025) (lf 109962102112286) (lf 135253084520516) (lf 1677910025)) (node (lf 12953526455) (lf 783709903281045528) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 8855355995265201438784) (lf 2056415) (lf 2056415)) (node (lf 1693417238545760312) (lf 747680004065902600) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 99517413499013) (lf 98966985949236) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592305) (lf 954857684640038942) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 882790748511567884) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 9076626823570268815372) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 118756785979406) (lf 1204357)) (node (lf 15637733541) (lf 1080963973643788342) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 98961281417246) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130504671069667342) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3539287) (lf 8781623039076013375510) (lf 1155085)) (node (lf 131404458745999) (lf 7379382255796850196496) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871693) (lf 7527091331768779194412) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 1044926383417786406) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 918841536031588368) (lf 1071975465952673840) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8855337954478412857360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 8855337974269622157364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679253) (lf 15570526312) (lf 7852679253) (lf 7852679253))) (node (node (lf 118757524684948) (lf 138549404860446) (lf 1153051260267364422) (lf 118757524684948)) (node (lf 1564851) (lf 8264961083723387158552) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 8855392028460266979400) (lf 15101305037) (lf 15101305037)) (node (lf 210014640652350) (lf 129749620228104) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 1153011674492731412) (lf 2483101701)) (node (lf 11611234443) (lf 1135012667535679552) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 918839882200645662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 85222083657748) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 130852890460196) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 954842291477135376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12322920488879339945998) (lf 918828887755554860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1957999) (lf 138004682096688) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 878307490654584856) (lf 1153030368606601272) (lf 954846693886673028)) (node (lf 105015777091735) (lf 9298239956233342550032) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 7379562420672666271798) (lf 48933972287513) (lf 48933972287513)) (node (lf 1135041811574325428) (lf 1099005862830047336) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4362330129) (lf 94568939438124) (lf 135255768875116) (lf 4362330129)) (node (lf 4094074925) (lf 9298059816646293913624) (lf 4094074925) (lf 4094074925)) (node (lf 1835231) (lf 8855446078252865290324) (lf 1835231) (lf 1835231)) (node (lf 3195139) (lf 972886377069330440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 1153030366190682132) (lf 2617319431)) (node (lf 90673421184014633310388236) (lf 10939449422) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 112155958018078) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145191) (lf 1130511268676403222) (lf 16175145191) (lf 16175145191))) (node (node (lf 79174434898054) (lf 3375481) (lf 129753513033766) (lf 79174434898054)) (node (lf 8929043885775664726162) (lf 7379481334988652527632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 8855256906177794457646) (lf 64327403610133) (lf 64327403610133)) (node (lf 131957436268718) (lf 1130538758749208632) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 100615582834823) (lf 95668450738206) (lf 1153056756886061112) (lf 100615582834823)) (node (lf 31339772813337) (lf 7084324427007554584600) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 8855446061760190873654) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 1098956382188716040) (lf 7986913337) (lf 7986913337))) (node (node (lf 1466531) (lf 1008901984982138926) (lf 9076897093423981297774) (lf 1466531)) (node (lf 532543) (lf 1080947480969527320) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 130852286480392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391755) (lf 140751984590856) (lf 3391755) (lf 3391755)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 10066722838) (lf 40133852274697)) (node (lf 26941189349415) (lf 138551552344150) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 1080987063388209182) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 972867689868099620) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731948684) (lf 3408255) (lf 13153894448) (lf 9731948684)) (node (lf 101716973740197) (lf 7527091316375616405520) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 8265096203806836424750) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837160) (lf 140750642962500) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48929945346057) (lf 10939383838) (lf 8781623064364780814404) (lf 48929945346057)) (node (lf 106115288703129) (lf 9297942723055982067736) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1008911876090347584) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 10066509832) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 1008913530995081268) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744825) (lf 1135001672419213342) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 16845471756) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 135249460641806) (lf 1204359)) (node (lf 127555698213028) (lf 900827140743299136) (lf 127555698213028) (lf 127555698213028)) (node (lf 97926681079912863791333380) (lf 1080962874132037662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 10403037198) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3473755) (lf 91270471270436) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 684626313969074192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464516) (lf 7379562415175108132908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 1130538757541249062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704458261) (lf 1008913528579162128) (lf 140753326932016) (lf 5704458261)) (node (lf 31339772698647) (lf 8855355968876922372112) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 1008905279020580916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852564533) (lf 15973179502) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269907) (lf 810742501865848876) (lf 129756868477016) (lf 1269907)) (node (lf 1466539) (lf 7527136356769936703512) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 8855446071655795523656) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686305) (lf 12348489736) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1071938082557001748) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 109964249645128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 1008911876090232862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 891797948303196180) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3342697) (lf 9076843009546522525732) (lf 1171471)) (node (lf 1466419) (lf 1134986279256309776) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 8265096202707324796972) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 882806692436803640) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087250813060) (lf 954870333587488792) (lf 134152767569976) (lf 954862087250813060)) (node (lf 100617327796375) (lf 819738698689265688) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 8855301946572114755638) (lf 5973286937) (lf 5973286937)) (node (lf 974903) (lf 1130537662727225452) (lf 974903) (lf 974903))) (node (node (lf 532497) (lf 1080958479508570156) (lf 17181818990) (lf 532497)) (node (lf 8389107757) (lf 8265060162915189489688) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 1135030259721961558) (lf 141302345474265) (lf 141302345474265)) (node (lf 3416479) (lf 140750776483848) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 134150351650836) (lf 4764852231)) (node (lf 95119232770189) (lf 138546787237955) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 116553870327838) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 1044920335768289302) (lf 16175145161) (lf 16175145161))) (node (node (lf 95667109314694) (lf 3539321) (lf 1153051258119880742) (lf 95667109314694)) (node (lf 64325255864371) (lf 8855220860888101011472) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 7822284274044454305838) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 1130512371275055172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819738705199775878) (lf 98960543219742) (lf 8707755023276515573828) (lf 819738705199775878)) (node (lf 35737953542169) (lf 7822194189957278826520) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558297154291384394) (lf 7822320312737077985344) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 7852597337) (lf 891794094777597960) (lf 7852597337) (lf 7852597337))) (node (node (lf 10773348927598900822020) (lf 1135002774548742190) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 9298239960631389061144) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 17181925384) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 1108016358136594440) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205143286557491204) (lf 3359055) (lf 1107967979624464406) (lf 9740205143286557491204)) (node (lf 61027123601455) (lf 1135030262339436640) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772262603) (lf 7084333445201925619756) (lf 15772262603) (lf 15772262603)) (node (lf 62129722662989) (lf 1130534359360454692) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1187982) (lf 3539327) (lf 972886377069330480) (lf 1187982)) (node (lf 134702322573477) (lf 7379562399781945344016) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 9298167915131978907694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753663541480) (lf 972886381565771846) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5972893717) (lf 116553870237726) (lf 118760544075846) (lf 5972893717)) (node (lf 516157) (lf 7527082313574408159256) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 8265096213702441074752) (lf 1810525) (lf 1810525)) (node (lf 1711436585126035516) (lf 1107967979624251400) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10847144907794593103878) (lf 1135014320561684532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 900815587817930782) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1071941932861472780) (lf 7047258149) (lf 7047258149)) (node (lf 3244321) (lf 17181016076) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p37667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad42ed86b0a6d316643cf85c6a6cf23b440ec8d310394d9638e87211b054d8e3d485c89043217441053618c3e07ca2abc2b30aad4d7e33686d2a48f0acc923535d811602ca9adc7070e614d662cc87a8a6af0fa41a353558bb2176c36953538c2e127435a535190ee23a4440533d90a622fa40dd351103507760e4803b04a20772805c10902753f8e99e8fe301e6402a884c08b016d1d3e38387348e971d2c2f2874e8dbf442c88686df22114bce1f083c124560b041c592f311c94d4647488f6a69f191c109534d837206b45a7534587ce4a322e5c1c1268917262e585610b914d2e47f8851871621744285349865a4d1e47c884391ba210a9a2c1b9035a2d329a1c5d90da54d061f386d2a67f06fc0dc81ad16814cf607680e51fd54cee04580b4a673068405a4713898a1c4a99bc08b01ad4c06980910885f30be409a533583aa08dc0175333951606c45505331a61e0202989c05926254cbe8f2837b02694cb631b86d0a6570c8410051cd87ce0fea8a4c635087f102421f475fa39a1d843af9148a39b45543b291cca65310240328440a64f0b2c1d551438eae1d548a15325809604da991c1d30c8617d2990c1cb02de0ca403c931f84024c7636b87ca965704442654af196562bc438d8ae896571c743908b2aa63701f4401c8032633238c3e6482f91aa20ba98bc65303fe1b5c45c531591c220aa986d2f9261a01f2989c409087e4c4603e930f90d24c3647087ca91e723cc47a8886a617007c01280d6a6131d4c7945307846a0a62982c4dd260723ac445c8dd11154c06887875322214bfe58592fd835e2af297dc5f50ee61c342be52f98812072c406886904021d0422052f788d6198297acb33035a31da979c8f510914bc60e4927303c14bbe2a087b0a5db0f4c1fa52eb91d6236e3b587c18f82236a974c407083d4b9e4708868a5cb15a42bd84a0a5c707240ee52e1837e06e45d452df81de03d47f5502782f605bc0c29026a5bb2a2c0d78a94a5b70a6436a52d9953e2a4c0a58a8a9b8f4b5c6e381671b894b5e0bd816f1c5d4b5631b86608e131dcc384857ca5a71cb43c752d1821204da05ec4790b06123205cc0b9002a02f2967c59b084a1282966c7290e4a17d2965c73d0f294b261df86890efd4b1e2c7868123dd1e4693a87f8880b167c3c8413f8ee21e3c3c887070c2a17d209cc139002e04fa201c405071a100a962c04b08651ee600887b90f6d4b0e0379288a58347a445352bf8c2210c295ec5ff03b94aee1a292a8a5730b4c1d552b785960d2295ac02502b54ace1e583cd03e54ac620781d1009a00ba957c467254d38a611a826a9c4f38a4713857ca55b187c026843490cb229443252ab91c6200a954c7070e994a9e31d92a2a54b042c1d5480b82120124186813a8f7b1ef4405409583420252222c41108894a8e2088446a5431904324829aa533104494c529f83ca00ba94ec391053d4806012816291074804441529b8cda1b4294cc649088d4a5e0e98212a52b043c0ac52938212056243fc87f11ea229a948c12b026200ba947c5eb0e614a3611a829ea517166c27d52898c8a112e208844aa50f1044942c64908951f7646a87dca5070f1c200528191ea21fa3f2c8cb0fc9231646a88c4907b1c1c39747c78f8e20f293fc7710f21218e4718860801b003400086030d16107c46288d510c5223e47a888ea4fb1fb445447c38f86220a93dc8e9103549e68f688a8a4ef223c47a88e4912b22b444a52758f82224a939c865114a2022938c59f094d49be1e29234a4db20e446e87eea4d7218447188baa4d3068406b52678e3a0eec3be52658cda1ab2931c35307f5492e92586eaa4c320e446e88eaa4bf23cc47a8834a4bb08d414d525b8c72198292cc60f0e62179433052578bb21d2292ac5e50bd61b42929c5d90bb61b42928c5b123e9493e31f8748a49b1aec91f86ed249723cc47a88cca4931aec923d2170d0623b437588d18f86234290bc3bd242d2c4658881ad188d49163cc9243a3d22392920c8f723da48aa91fc5b10d761e5291ec3c507f548ae1dc922aa4770f141bd83faa3c70ddc8f1523986c20fd291bc1d503ae0eaa91ac23504e148ce40688e110bd48c61c8829aa45f1dc41e686a90f2548b603380d6a457164c38e877ca4530f4490847ed91d21fb2913c7bf07e948960f183c904d520de4748836a447104c20a857ca4430b04179521f8a5212fc270521d897e146a90dc06f088d48663418258a42f164c341877e91cf0b2c3e4c23507920eaa3dfd1ed10ad155e1df86830dd6233446787c90f7e21fc473877f0aa6155a90acb1101962ac2909c1bf035e2ac2908c2c10659483e1b9819aa41b164c3be520b82660672904c60f0cc1481e30d84368db3200436bc8e11019037636b85e30db1036e06d801d01b9481647f83f510b71f1c42d48298f8e20a2901c6bd0e7e1e5a457c6bb0b621cfc3ca47b58f6a22bc2eb520191a623ea8ffc157033547f63cd91fb851623ec412c8d3104947e635e91f78b6a1e6a8fac6bb0f3547ce14588cd104723d441151f1821200ba8f7c6eb0efe233c8f6c8e911cd1fde47a87f6a3d723f43fdc8ad0ff547a647a88f2a3cf0e3c1a445578aae12da8f2c37523c70f0c1fd51e1879209b23f9c8f311ea21523e2c7c50fe53fe67fb8feb0dc23fe28efc47f093d477633b83a50af9) (ReplayFast.packedGroup 6 0x214c438938504264e249e68660a70b4ebc85d863d08120d14837850b088218b485b86ef0cda080c36a52f9812e0402362c40f2709107e8578059083e42a410c909f0c6a4e3c3a1831b0d8a4f0c3a593948d8b18d40e58059271e07fc13a840900fa4c4c3e687cb11c6238445892f9217618e49da85eb0e06175c36290b727671bbc36a538f80b2102440b880d10a6238443887cb0882020403e8531278642c220fc059277242c49e1807d0fa61f2c45288e1102a107c84f86350e864be418d93ac883f01649dc90b1278601f43e988a51062211c3ea885310e21f344718861081218340e9863d271e0c6c1ad821304ea428c15b82bb04821b7497b90ad083e121435785eb0cda42dc31684410e821d3485d538f8c7a4f0c204860d279a4bdc8568421083e133424293b321761d5c85c90bd0f064e3c35553b38c7a4f3485193c308124f449d9816502ea0604837929320654ece204860d25ee42b421084cd27654f469e1860d0c7a4bdc8568421099a428c1a2906f02ea4ece85e93cf21721c849d953cf8e0e1e0c39753cd8dea42f29e5c74d068a41ba331d0b32662198a9c5d0b704fa428a3a7c4070e9d240631d8411120201f23a7c03908424e2c26a874f21720c2c81953c9843242a29dbc23d0755112631d841108921d342338707215a4edc85c53c7a15a111e2338446a6334c6443053b780724e2a3a7c03908424e2c26690b90c1e1d3a480c44900722402998c63b0895240623390ac8faf072c31983290401199e31d841108d2111a331d0b5216642bc204805926624f0c03e87d50fa6214c4528871102a199c18d8743213e198c854833b067242ec9bd906e8cc742cc02c93c300fa1f4c45288150cce0c6c3a1909f0cc618b485b93b72179198e02c90b3278601f43ea885310e210243eb906f26f605d43e988a5102a199c18d8743213e211c3e688e310c222c485d90b30c7a0c6c2048203214642f4331890121724f063838746920324049d9c3f306cd240639082eb0e32108481985d7215a031c4808611270b012c9e047d780b24f0c03e87d3114a2054333831b0e86427c3ea885310e210249e290bb0c621cf422046638cc6199485b86f30da91d0e0e586350401199e02c93c300fa1f5442988710812199c8378669a6f64eb2333c7d3114a20c43e688e310c21f2c47093852152064433387432765199e3e988a5102a1f5442988710f9a238c3db88b1081218e49e2909f0e9a057c0e5863522921c0c01281030bae11040ff90a30022199433386690b5609d413d9009096e0364440810111d2025c3eb8088a70b10243a590bb0c624be43ab909f2172183c85183f30c7a074c851821304ea0aec15b86dd0d0a19849c2841f2159031e26684f3084242b2042c14f0022021406380df20114f161a2874aa78700c401c803527851d0e85d8635039610243e687d50fa6238c42988a5116221c440a8441040207fc3a182750bae198c33290b70c6e1b6a9e1d033215a13cc2078611278311ac21b531f839605d418f931f01014cc685790b521624ee485493312767086484f5331a16242bc02c84090c6a4e5499890a3277242a419e86390c6a072c02c818701021f4c9d993bf914a20540ff827d216e4ef637990bca77709ec0ff53b980b210240c5875d0ec6020485e90bb21721f543e986390e0e214c4528871102a4ed484f874d068a41bc28584410c5a42dc9dbc6f3040603729dac1cb0c6a080418d874ca66341bc2858177266211029d9c635039610243e687d311c62294458881503fe09d49d95395a15e42c402c90bb275e21a447087cb27294ece3a685eb0e061b542eb8665216d4e6613a84af273242da9d8c04325a14ebe20486310a1211029d6c74b21754eae00980230c3613c421b53a989e604da9d3c013003e13d4185813aa74b229440a53a38ada127a9d0c7030e8d4e7e31f924f273b17ac369539b839618d422b84092012061c07480810faa1f4c42988a510e2205421f844103fe12bc2848275216e42ec9ccc63f0ea2001e2f586da800b01b484f806f215e18d4033900900020014003827b03fe205c4298871088214240ae833d21754e5e01c90ad08d642c42269393272b061c040539381ea428a9c8c27d03fd4e3e2f5872ea71b101c15d82b70dc2090485a90bd0f061ab435885eb090a1cbc266841ca717101c30384d308414e26103820308de11cc308865f270b428c7c08275089a39d4739846708d642bc858840900b2062c9c290b70c5a0fcc07a80810faa1f4c42988a510e220c4220843f05760adc28484af0dc2090485d9009216a42f43a68293051e17ac38786ad0f0e0eaa9c3c2eb024d4e167c090b1031601648518295201203ac04087d510a621c47c08059081242c49c384410c624e129c3d0b10a124e1685d87490e0e1d8c85c538380e24a629c0c7070c3617d2903c40f240d4dfe194936e90db00dc0198fe882a310242208151063221b29bec1770a162ec29bdc6310a2a11029bcc07f069f22943e9434d869a0e5c1a7405b80b6021c00853778e5e0b3c35a536f83964dba3f0c8d50fc14dd600b801302b14dce009815aa6e3072c0ff931d00fd4dbe314806104014db62088442a6d7054c409831991961fa218ac06b088d058618c838f062905760b0801f02b91cde08481348e6716542a085c28d6b1cdc2ee87328d63)) (q (ReplayFast.packedGroup 6 0x14401190a308d242c40bb80eb018e000419487cd0fa642ec47188a510c220549cd85cd0c5e1d3c85b90ad277a0212234c4690c76110a18fc06f00e23e04028806b2012427c854906f02ea0c7c06390a2810b18ec04240c7839603ac13d8001263a07ea002d0b30102031c7c08503213e42bc31a886b2726428c033900900a203ac9cd880d11c21f2c03e93c3000a42c29cdc1cb27754e4e7c0906f02de140c83790af213e18d42048051272642c4285844110d223843e590a31f024e6607a8000a7273e049e1805100fe1f543e98853114a21c440a9392a72b13342a6539380a241bc857840926f642ec31c8503213e18d4220886b03961d0c0ff93b52146052c13a85eb04fa42dc36a865f168521ae0b290af1f02031c028886b00ce06440ab818d201242c481980e9006a01ec3ea885310e24ebc9d6486ba15e140c84f8f81018e0144837886b27263e048578635081242c4285844110d223843e58165000121ae0b293c300fe41bc20487d510a621c49bd90bb06e61d2a281c219018d112619d874a818f42a485780511f02140c06390b10316112484f886b20de019c80480e900ce42bc8588f8100a200043e988a5102a1d0c18d939a90d7142c43544499f0201a480480e9215e3e0428180c721624ee485440c7a1520144063806d00ce427c80493c3030a18d49e440c7a78642a4028906f0892031c84f444982ea4e92063d0a920de05d49e1840900a2004c00f8069201203a403d87cd0892238c43080c7026d1076306866d0dde1aba063c41d018d39ce31684af087d1126819810500d2402431e90a90812014401080230f9a1f54471885310c21f8c438937b217639cc23590ad278e1334210812705d617342fb8603217210fc85a8707095e11242fa4e738c7a4e5438382090e99140e85780510a0601b40338157213e42a47c09009279642c473990bb0c6a072c0b280e900021f543e98853114a21c440a9149273207fa9e5c63502ca4f0c9e4d37104f6428a435c40910d54f1e81993c72172181c26d8420a78f183c38387350e5e1d3416583cb061d140e28190aea74b01fc98e93a48a07140c0cd486b8c6a21ac9d2450380a242a483781651f024f0c03f87d3114a20549d2909f08121f54429887126f6140c85d53a5863e1d0a281c2090e9502060408f8089ff13fc2b185029ce701947395397878a09aa9cad033215242e40b082eb16f94e36207843690d71e2422040cf819e1f863f0886aa7171d5c85c538583fe0aec98ad31510194cae31c93c081034e4c040449b881e011c24d441d89e613d420e90aca61b0cf40ae4e75861613d439a4e73a75e1e24041c1cb01052406332868a90db09d406c484788120ca49bd87430f134e9443745d18822183402384670937127421a4447893612542be40858c224f5a040d0b3010a020220ec60721710d0e9878000868301649d740858ba61734223808506860d0485d80850cce42c410c875d2151084e13a831b04250d9e38583aa8683173422380850ba60d041a1d09f00ae24021a0d3c9088e021433390b1031600049e687cd11c621840e985f7088e021431d84111cea39cc3308467215a00e430390b90e0e17d433883670e920d041a183aa86cf17dc2e887890e621cbc1e484cd0d62121420e40858b9a42bc02c930d215e02149ca8059088e4f0c03e8367213e4f1c8514367888e17dc99590a300b24f0c03e82192152074c3e988a510621f344718861088e17dc30390b906ce084c13a93cd07e64e34331d29b216d0d9e8518059278601f43e988a5108e1f344718861088e4f3410c90a9278617dc33081850636181c85c85f70ba242f43c186630bd61aac242841d099a1ad41f982d906cd198e3c187310cc60b641f68366810b42bc22385f7010a42c49c2909f271642b420780590bee428c9e3807d006221b424e939708694f1e2e985cd0fa6229440a81ff04ea09f485b935f8dde4d7a9c5c0590072181c03e93c721714e169e481d3216242bc02c9384810b016422385f70ba617349e1931300fa1f343e987cb11c6229447087b7102a1f9c042909f03fe4ed438390b90c0e42b49c592f6810b4f249e185f7010a42e4303932ba15a4f3497b40858bee174c2e887070e9a0c6c101834520de05d40428105206613d49e790bc888f42d430190ad081e4cac31d8446a6571734857805926564c3631e8639213e42ec9ca93c326194cae02c90b50c0642b430090b90bee4cac85893cb0faa214c43893af21764f1e38393c6a797061c00053c78ba217343ea87d310a62294438881508824ed428593cb213d4cae207846b09e21b1421b9033008e068c7f452ef91c622c42eb46638f064bbc397441f89ee0c2c39a4081a166198c040841e889319b485b4081889242ec04090a90432427c0e580570c66240648087d3114a20540ff938b04ea18ec851827d26be42da041c6332655020633390b108921d7485d40018102000404144498cce42c431d84110892427c02b89010f9a238c43093d521521d3c9e353d788ce1982224d3c90cce42c40c593d700020154041906f0f9a0d14471886108914f5e33390b112021f34471886127ab18ec3068763217a42e437a93cf0cc2133423390ad27a7101c01c8420a7171bbc9c553d1831a4a4a9c7c6ef0c6e1b529c4c6ef2535107e859841f0cc54e160c580810faa) (q (ReplayFast.packedGroup 6 0x7240f041db8392076a0efc1c903bd108e203842290bb0d5491441fb839607ea220c409088107fe0e581fe83fb072c0fe408990ba0222422c85d10891ff642e87fc8feb21743fa484d915a213243dc8ad1155214e456887a8f77214c3dd47d590a61f52437c8a510dd21e646988789073237441c466b91d219aa425c8e910951ece47487b290ef23a443b484f91ea213a41fc8f5107d1ffe46a87fe8fb7238c3ed401191c20042335c8c10cd5175e45b85d6913f22d42eb489d9166175a2afc8a30abd226e44e855e9133227c2af484f9132157a426c8a10abd212e44d855e871721341c547d9909e0e2a3d9c84b071502263ec808880231ecc00847bb8f760042857c5eb0d5942b6320936c9ce7017c73950a983264e9a3a1c0650e850d0622b8340862b104418a50a383a24d82389c7730e25077630281dc96571054595509f80ca4522202c771080941be20792c4a0670f9c91e500983a24aca7f4c40f257d04560cf8114847f075411f44838826120a0f9c1d103e510ce20784328873103c21c46778eea19da3c7c7710f1d1e363b8878c8f171dc43c542d783ae0b5a265c41509951e4e3b887929f030f049064435881e10d2218c40f08612466322800e921f103c95648e78b3e48ba139c39f07320d22137c26f072209ca465c0250165230e32092a2917f19b4355449b8c2e126a458c3e911cd224e279854c902f214c40b48898c7e1d1a435c1cb04fa1b8c98b486991d22222424c40910912186086857c90674e743a3468d83960a1c0ff4421880e1082100c1cb0401038e071807c8cc701b40e98345269d001600290a2868718549e7400586861044002864b0d1a08822e7c035030601fa1a1c0051f020d0c291864b215e11cc419822100b20014313846110c240cc01a818300fe173c3ea93af10a642ec45f866290c30014230886126fa41bc03683392525218602c80050c4e10242308165031a173c83788498a161102419c00506861d94854480d83964e423f4c55f1126237444e47e78c524e6a3f1c06b08951f7e2fe86230dc6194a1a1c34321611f4e078807c883f1c1c30d841e8cc7191c19d86632552194c2fd90b88cc7001436e86e50dc6198c85a47b78c8e1d1a1a1c0050c96089c1a1906f0f6e08823e8c04b25a11ede19c819102b90d0e7c0816f06851d3e07a807c86870014325822106861b16208868d80e24a122e9c66d0f061aaa1a1c343089a3e0402a80050c96089c11090af0812173c9bd8449217513a63ea933d0ca50d0e7c080050c96089c11083430636174c2744669a67a1f522e9c055000a102422c86690b9f001422c886911c21f2c9cc45038dca194a1a1c4e90a0640cc082803500aa001422c834300fe0dec1b987cb1a6e23843f381af029d140e0c9834309d34e0c857434380aa00142048459171e0cec1b7820321762e745b5937b05520d0a221d31d00f10c8e40b85d710a622da13fc63b089a4a8a13cc06f0ccd016e274857c801f104490d4005a166003c31d841100b60012040c59b09f9016e2268442801f3e040078051215e0014859845708a642c485693c3018e40cc02d86210c7a18dc31c909f216e42ec0e590a304fa09fc0ff906f101a019c47090090f9603ac191405ba15e001422990ad08ae42c400790b3018e40cc9e1805100b60864851909f0c6a020485d827f20de019c80480eb2736203447087cb064502060078051000a42bc22b90b108a642b4859844d0c22198402d90a30432427c31a93ab2172102404090bc82a7238c461408183961bcc37a90b7216a09f4332860103fe203c47188b12742175a02dd0a9000a42bc22b90b1001e0144851821d00da01a4837815300b642ea007d0af000a003c13c808088d323843ef4437849e180c244890084f3428c00290b31f02016422993c3215a031c81982790c4218f431b909f216e072c13e81ff101a23843e580f5064705ec03c427f80b205a4082827e84f33e0485180f521463e048598005089a114c85686110432427c31a81cb0cc2031c81993c300b205ec13c42c9a62a0ae215dc191261909fe194851526d61d0a13cc079277e1f4a040c0812161084e0e59384801f003c85740c78c22031a007c00f043902161278489014d003e04290b1001e01647c04085800a020622b8f8080b7402485190b30c7a074c8548409000a113422993c301d605d48568079081e184497b87cd11c61edc3ed87e3010210dc95f86c5008e12148198fe901f60414043805b014e24641278125216a243c348938102c1003e85190b3215202149e290bb001e183c9c5400fa16642a40028f8108a642b400781812066031e27986c4801f103c8598005089a18f47c093c30cc21b740e990a9018e10dc95f8047090a3fa407880790f9a1f4c47188a511861f6c419883107e60aec10987570dba42f437a86f3216a42dc332824f0d161a3415c80a7057a173c2e983c104fe09e4906800f06c22394164831f91ea21241c540c7818e42a20a9c3230a2a001422690b308a64f0c0ba90ad081e184406384370d8a011c8198fe9020a03c40a980790fd2232c3e840c789e24e2a042d0a320de42cc85480051f02114c9e18175215a184407a80790f9a238c3f180810d8a001422681950a99020626684f309e240cc85c8105270d00168598081000a0c7c03590091f0201bc8378071213e) (ReplayFast.packedGroup 6 0x1c541894ae3952e506c54b837b15c552666d18d471a2e4904a124ae38f4a1e8c2da83c515c6368c1fd839707ca351ca1288f723da3e0491587150e36345c18981331b2d2b8e81985b507c62b8c5d6879a9b3b478c6a4c133072e0c4a571c8fd0ff61e8c2da83e3078a2b8c0d68b1907f60f946a48d9d292f06a4a4ac0bf01fd36760a58d9ca91b11e425b4ae391ee47b457183c10b261dfc33c93809a2748642524ae3812e23dc8f687ed078a0fec1cb94931a2602c41e081ad1f0248ac2c981a50e2a523457154938b1e1a04a48c3c10efd523e09983129a2747b43f68f8124560f042c981a50e2a344ca46c1170625521e034802ea9071af47304bad8d7a1aec6734a9783562ecc0d59483176a0f141f185b5035a2a5ca438bad0802100ca1883e516d62e3c06e879b224a23e442188f706a60dd439f8b7d05820ee43d9948b84ee0caa5d6d4870f462edc1e085930f3623dc8f6877f0d022eb4a44c0b10201521e35d8baea90706aca418bb2a90b1a8493f5483878a1e9420083e5171e1cfc0ae874b1762052c84e4bb383622ecaa40c8ef10f616eaa3fc73f287a5092a3ec58b24cd492e39f832c9b1f032c6c74e61a4961e6a6edcddb02de3982a3dc877091d51dea3b9479837606bc5a15477973a06ac61a5475836206bc6b15473989e1a0462254718d06485c9b38254a8df2094144546d8e8a50ce1609432a8d70f841f18bfea8d30f1ca1847fd8c8a4db2289c0cb0b661b2c25b8881110a1f0c42587fd11f606a4289879ca8cf220c25854658b62518e23c9450a8c319e4247545f83b209aaa2ec6cb0f35516e39e9244a8b3510425854578bc61982930c2c107761c74933811d24c20bcaa2ac8f728a747b493354518f36513e44184b6a89b0c5c1cf826ca897105ca2586790915512e20b890f091a512604b826ea88f025c0d254458b161c6c3be50718d1241c2a21c71b1f015106441879ca87f490c3be543d8ed650ee3e088f8a873490ca125437897e1e74a1ac84d11f950ce9a5879ca8630f9c20051938a5e464a273c4e70af950be21e851ea85b12fc28b4247848e1ecaa15c7450f3150a68f49424a84f16c4a12c3dd28471cfc3cc54218ad613e2a0fc3b70b120294a0ec125034917162ca85c4a8370dec201482990522212a0cc7c111d5505e44a88fca82b214c4775413890615f2a08c8ed10f2123aa07c26b04721aaaa06c4fd09f2502e02590baa81349b417a540787c606a43cc81410e720d2aa02c203053141c6052848e9f0f01bc2224f7587ca0dc41ff4f6fa0e23dd403280631edd3dd68388f8700c23dd2838c05500ae016483854038c1600eaa00ca9b151e032c54553ff80a603ac03c53fd83024eb44018000a3e3019c8f853fb8c6a07fa9fcc03b01e24c6a9fbc3ab02160b5a9fac06926f54fce0458100a7e300dc078931b27b94fbe32087e2a7db03bc000534fa69e1f329f5c06b11854fa60228100a57b136c95e53e78dba037244cc4b70f8622620edc2e703b54f2630f93c8a7cb2054226834f00f94f8e30482ed00f2200c0ef53e1848203fc05c53df8e160b5a219c04708654f762ff803aa7b7187c0268438a7b30f948f153d78c4e116401b86758bfe13a211fc675047d4f5601c807ea79f17ac2ed8734a79b17fc31186e3274a00ea071c03300a6038a9e5c46525314f26026938c89d313a403e4127824e077a9e3c5fd27854f16279906e89ab182c26a520d809648329e1c42125d2162425f848f277f21e444c480d8c5e20329ddc2e927754ef630592e8a77718240ef467788fe19da9dcc2cb069512a631d8314824f12a409353b580fa4c740ff530f85b2078203dc0531ce64c3c03d53af87ca4792935d2e924d6194a15ec3f3057900ee01d824b25c54eb601f82e703bd226e445889aa75702c425153a787ce47929d2d2ab1176194a9d0c4fb273b15ac2e153998082182c26a82e72727219c3de81dea723019431a880c89ab1354210538b88b64e129c3c44d27094a1631b9284a70b182c971927308414e061e283fb100f0e6413847e5a6961e5a254c7e5100d128e2518565095121b631a80650dae21b40ff537d8d461bea9bdc2950c864a5a277c4c90e1e045202dc4ef00b521260318848a577191c95d537186e20fea9b5c3e507f91f6640e87d8819f017c7398281019d4d86165830ea69f218c974533d847a17d2990c73d17894c5e27b8438a61b178c35552f78c2e10e2969c3e707fd4b46320844aa597165c24f52c58cda22d295fc12d02294af63038420a5670e341a852ad8c2210d2954c56d0b8d4a4e0d88d14a50b1bcc330522f99e6052c6694ae795ce0d84581522985a2045290dc597094248662b685c2a41b13dc9034e719cde39c42be51dda28617f401f88bb10c610823f3c05d0fcd452631481fea28717f4329509fa13e1e263c48742a17b183433048e991d2427a85dc617086942e692992d4a16f495444450b58f4a100a859c8f723da485a858d2530cc123d631b929a91d321c440b81fe91c7165428048e1974e06bc5a648dd80aa4c820a8c06302a1235602b937090d718a443545038bf2140a419c63f1065234e3ba91dc91830efc90c48b780a61f9a21bc6e1086d22d62079380908f019442348b388124dea17cc10b05f122b63a991429157072495e48a58ee24b4a451c5ad2595228630892f683c3)))) (q (q (ReplayFast.packedGroup 6 0x1fce009801f07020afc6278157032a547c0cd8bff0a861af409e8c4b29d61fcc4515521a42607daa8fc20f26ad53ae1e48c4f295e54741558bff03c653aaa57c35b295e3092a8ec3d707e9546e2a19362aa33122ca4283ef18a152160fb848b079a5214a8bc1c318990fbe24581f7038631341f78c1328e61654a8b46938d3a1a4c2fa5473a8e6545e624944311ca47a4625951587ae52ce2d694b2aa171e64a83c73d189551ce2a1813328e6170c47b856b23da13f4a82c7151f010fbe24581f7038631343bb82d906c248ac38e88e523d20fbaa39c54321d3170c6258f8d8b421cf44b6c3d70f310fbe24581f721d244fc1f786b50b2a150c2e18c4b0b4252ca119d251188d07de2458c35078a51cc62681bd16864dc461283dd0b4e161c39f879911ee47b40fb8c4f06f607e620183fb0f420e5c62892671f02510ca8241f7891651cc6268c35078a06f45a181c126e230942d382412a0e3144a85839707320f9c5ff837b080607dca558c1283ef0f7439f879911f21f0442188f712e225b41dc82c106b207dc3d9832b0e3e1c6411981f904ee4bbc7c687cd0001542e2458c3528e631340de923b16854dc61f29370a8e7122c61a83c528e631443d194850b32313c3c787152a163094a86c3e50801542ea4f8bff0d7a51ac4b8896d04821cfc3cb88f711f2210c3e081f7182619361ba840283ef20dc1dc82c106b21ecc17882f306561da4118803d023607dc326801110024b8aa39c48b186a54342c983c1078a542c81983fb216a2ffca3583e5189e1af4612873f0f2e23dc8f6877f0cf251cc0589380aa17122c61a950b2a1f0dbc612550b89160d4c61a950b2a1e2d0aa89c8d70ed9543ea87951186ea304aa87c59324c154362458c35156206e45a1950baa0e313ca84c37b2169541e1e2837b20660fec5ff946b072e0f9435e8c250e7e1e5c47b91ed28863e04915950598921c54a478c12aa074ebca128c24a8f7505c28d48cf9cc21bac2ad947b119d54061b783faa9f7078c166830e952f169ca12483b8e7e1daa245c1ab152e20ec0d7848b173953e625f94ed8a521cf427088f30f31122ea3a848b29da359ca7c88870b320f342a18d5f0b1a358425f85af0a460f8c39e879911ee23e442592750a360504a7d87930e2a53fe27094fd822e0652a7dc6a929a6356aa7ccd6129ef16bc8f494f587c652caa76c5431abe516c6b054d388f23572a2dc5af07c61cf466cd24528852bfe1e69484891706b457f9475091633646b285c90f3e0f8c2da8d670782164ca2d877ca9a301bc0cd51f58b2e170a66cc48b19b247d2a25c0ad29d947d66b383c10b261df447291e9099e357266cc6dd09161664a738d5b1aba164423c85b50d76133c47b88f911f621dc42587c10f8612f425884b701963364a258d610e7a12fc2828d5f0ed613e43968d0706b2538469b448b8916359c38a871d29a21c6ca698d06899f16cc1f191f489171c541e68599290a539c3c98d651ab619e46ae859108f20f8c2da86bb0f3623dc43b884b0916512c25e84cf09f2357aa75c22729d60872a79c1e3061d52be16594aea9e318f433054ef8d7a1e6aa76c0a9005d53ae31e82350cc2183413654e983c60872a73c0b10d52344aa72c56d0949538e20b84a0a9c308d41f48203043a089414d81e725a9537e3fb81a8a9bb185c9c654db8e822172913d2270ef922363e3888ca8bf08a4a2f483b835e20eaa6cc5b52849535e34087bf87ea1efc3bf54cf87b635840a58745065a4d1c3cc54bf88f2122a41dca9728ea2a5c41d81ab173a52fc2a18d5f0e42533aa5fca971076534438a81ab173a52fc1ed8d5d0b660de4683871d0e42359c6af88e71ab6164423c873f0f3223dc43b884b289612f427c54d5a9a21c5438d94d39abe04cc9ce84fca9a316542cc8d5f0e36359a41dca9703562e7441d94cf86f2341aa66c5230a8635846af85af02961d0490e483b952e06ac5ce883b1abe51d42a183b9152e35742d994bf058206ac5ce83db06a61cfc3cc88f711f220dc42182f3065a045c0a081969077163454b94bf058204941a981ad07722bfc179883b29971f14a6054c983ea0caaa50c3bb29411fe61ed85af02961d040d4832d10861fe2a42c5992909531e94084b6a98b1cfc3cc943b0ed1530e0d781ad15fd530697c81a4a8930764a2454bf952e51dc0d794bd86e634daa5dc4c7022952e60698298a96f1fd4446545ba8b63582a42c79f290952d63cf85c8a9671cf43cc54b191ca499aa57d4a903c6089c10e863d241152b62d980cb0351528617988391a2b23ac3be4b15836206b458a4ae38782164c33c877e952f0f14a508ae31a2a0fec1f28399072e1b7420187a70b6a0f8c6a2873f0f3223e442194ab25260d641608a970656192c0fa8224a957078ca5494a78f0609b254bc3c515c652841fd83e51a8a16d41f1873f0f3223e43e08843072e2a5c3b687690a461c54a5494a7252552a60f18310a94f0b041968141033552861bd8a96a93f0f14a184d15952e506c57194a715c62a5ca4f837106ee351468a94a0a94f1e84a52c1b11b3d527ea4f94a0a9471c843b5549fa93e0f141fd83e51a8a34562da942511ee47b40d8922b1a29527e1e283fb07ca3514a4f94a1836236826a2c1b11a89527e1e283fb072e16d4a1288f723da510c0d88d959b2a3e04a4ec1332937) (ReplayFast.packedGroup 6 0xe2c0d58bb4871707ac3f990b506a61e942e485230f8e0f1c1e1838b03562ec45db8c358e3a309639e8bb3a5d63e025c7c73d16fb1daca1d87988f8f07aca18840107ca1f1c0d585b507c62ebc5d88b6b0e7e032c3658b4382961e74413d1eb03511fce0d58bb28f8f06ac5c7438b83562df2119c843071507e63fd882683d71fcc61a8233189e1f1c1a981eb24422d0a0f5c7c706a608cc62787f3186a311c3e38233189e07ac62887f3186a16141a985a7184a304c1e1950311ee47b40fc4c25a4ce0d644728c2523d20f949b883912a0e1e643ca946b0d6e548a3e3c233189e07dc5f481eb18a20efc3f98c350f8e2d0ca758c4d0b0a0dec2d3950f11ca23ac47791e910721f14a128c2507ca0fec8f1839118261c740e08ab12a4a0bc41c2950aaa4b076410e820328d60404a9280972a230b840d2550f8466313c3f98c3503d631443e38b4329d631341bd858524ce304c1e181f8a9d754245a147c78466313c3f98c350f8e48860de8c47a16a31323e3c7f3186a543c3f98c35188e07dc5f481eb18a20efc39f9511023a1c7416087c6988f14c4625423383ee2fa40f58c510fe630d41198c472a2142ce47c88eb284a154c3bf4c4786a61a0c1df871d0ef623ac41c837b06de2d0c612811d24412ffe247855b0b7508ce0f58c5103ee2fa43f98c3504660fec1f383e5184a42cc39f8bfe846707dc5f481eb18a2485c472882323d20e341c78233184a53ac1a48739247e311a5ffcbff28d61af43cb54eb83ea080c5ff946b04560a9ca755525a3d20c7c3cd822b0d6e2ffca91c203053508ce0fb8be903d6314490b88e523d20f74119551985820f7438e83590e7e0bc43b4832b03b2192c0fa821ea9db0b041ac82f083d707dc5f483bd03d5538631f86d298931e8420141eb8fe630d41e381f717d231243d187a1189a313c0de8b432a32304c1bb94ed07f64ebc1e783e7184a2ffca70822b0d7a23dc47d87b3104a0a240fa831d043a089487681eb250954663f98c3518921e8c62681bd16860f1c0fb8be906f65462a90c5810a6616eaa8cc3fb26e20f3c1f38c2517fe5384160822b269553b615383fb07ce2ffa909c3770805312662487f3186a0f1c2cf878f0e2a484c5ff94ed28d61fcc61a84030fe630d41a9837b06ea0dbc5a18c13184a1cfc160879711ee23e441b87c105e605fc3b5551781ba4742909d469186931263f98c45189223dc9098c4d186a1e8c1e3950d184a0f7439f840107ce2ffc3cb94ed8d96311aa75c6bd0511484e62488f70fe630d40de9213168553862d39422a4270f1c9b88a97184931260fb8be9014a1fcc61a887718921e8c3d08c4d189e160c3429212a95f08ac153825898931fcc61a840306f62d0c6248599037a3132624c1f717d21fcc61a8c49189a1fcc61a840306f606f45a14c498fda0f1c3d180a50b220694201837b1686047408f8c13114a3122a42c6890b1e1e02a3cd1e924a151ce2c792c88fe71fcca8b524586e6087291cc38904860bc2909c48f08f2311a874c20304493e3623c848e8fe707dc5f483b10fe6165c62280a50afe166462892c911de1f140d2811711d61f04472888f0b2a3124a3c90e90a46312c39e8f8d0b56311a874c1f717d20ec43f98597188a02942bf859918a24b2447787c5034a045c2ca8c49283e304ca3c885986f206723f9c7f328f207dc42c8be89f1b12fc7c6851b06a6237e0a0819490b3311c1eb83b10b622164627879f18a2237c2a18c4918961c6c2c5873d248a1df246fd0e911ee47b446f8f809f1b14a438d876a90b316c41eb83b105621aec92888f711f623fc468885b10b20fd24b7c4bf0a52146a42cc86905621bac37686790d061a146288c4506c21d943b08c1307961e4c3968c490b1a312c25f884b09ba11dc20b849e8fe751e462385c70b921fcc2d085230a86312c62483d70e7a163425f879911ee23e48f6884b24ea510c23c851718a23114255927f237e471434f90b68fe7171c2e485a10a86312c62483d71f1a163425f88f723da510c62883cb1826049439094ec89170f5c1f7c6bb0b6239820fbc1f707da51dc0fb921303ee122ca8b848b07de0d4c0fb83b30fe65214628859311be3e0447288ef23d21f141b98379184a304c1608859294243a409285951891237e38e871b182631242ca947290b3150c6248101024a511a3f9c48b03ee313c1f7835306e60de4612948918261fcc62247c785e61dac3e388de8fe7164416083d102ca311c39f82330d7616c423c88f711f223ec42588430f86217419584b1020e144431a815087df122c0fb951907de3144a9081c3189a1fcc1e6896f10b204024b9c88b09c125be1b094af182521666278599016231142c8809707ae0ecc42c82ab17fe5384612896f29d6304c4b98117024a06742a18c4892e70f340d287ef10720bcc177871503b21e4c113821d0d4e53c24b7c85510ae20fc3f681a5022e06540a08c4b0e820cb242cc3d70766548a3f9c48b03ee0fbc6289521038631341e6951912e625bc3f99525012e02c4a258c450b220e041c282bf189e549c60982c1184a0554a70819517fe045c15581a50f8a216491c5527825253caa92c1012a41548e1fa885523d208ca3f9c381057e0f343f98c250582304ca75885710d2548c03694e8aa4706540cd81170266148c6248c4b0b1a12fc27087152951)) (q (ReplayFast.packedGroup 6 0x9f4317805705724c540ff4c838342067c9588ee0918f093c2448603086e320c64588c704fa21949748423024a38d46e2821708be39126fece7b266237f273dc24b049e39eaa08d411050209ec74c54118af615c42b485771c2209f4713531d8342037a051cead1e36028c1278df4937f197c23849af8342037c934827501c24ed233fd31d00f9028e78d8393074a09c42bd85690146129c0f6819f034226bc4d8802e83db50e46fa40a39e360e4c1d28271282215ec0cf85690342103c958802f0bd251dc25289af28ea11342f785e90be6067c0d081ed137e19fc6fa8dd3000a3bec051946aa8ef06840cf840f005e17842bd8569094a10d2a3ad2a308ce0882a08c19f0342074c0178f1b0ad215ec20784a728ea50429d2d3a5115551d62b4857b081e129c12689b11bea103ca1c546b80b24fe2a08c411081e504412789b1287312247705411833e37bc6f98de50c06085410b8deb1b8637ec01c845f00b21b943138653117622f4431834f084201fc2668165030204dc6f05331849a3792964c0e124d122962ce83cb11494a4e1018373044906660998379033107b632f822103a200bc0f685f48d231a4434d85f4a4c7169c2c3884aa42b082c110487d861a21f26d1c23b053d36862078413093d36662c18f8c9b2f1c9c39585f484bb08ac062825c9acb17942ec87349ac311d4998846e84bb0a941f086cb23f9095e12e838304ad357e0e08d5d83622aba6add1671f86114c8c04d4784060a721c5c5d90bc61acc37d41eb871607aca3b4d078cde120a413c58f282252120fbc3e3104d07ae1c581eb03ee51d264fc3b10546341a56bc391071a0814a5c487d8c3a07ca2bfc20504390a861b9820904390a761508399053912462c19481259107de1c581eb03ee2b5c0d78c9f10fa15fc2cb8d5b0b32359c2ca8d5f0d1202941de8d4711ca23b447788790f8a06942488d5c9a0f08ac12c44918b6611e442784d1092121f60d78c9f1a0e36646b0887d1ac935860d794b51ace365c6b0487d9aba11e40528591077a1a14247887d0fea069408b819c9b3306bc2a18d5f1ac212fc2c885af07c61cf43cc88f729a6212a683c1af1ab636646b38d61193e0ef46838d9511fa1fec0d78d6107c616bca61819b0282525a69bc09701f1341e0d783e31ac216bc29185431abe163425f873d0f3223dc47c87ed10d2212c93a8477299a146c69b81411a0e53fa6cfc69f093d341e6af858d0e2a1c8468383cb05960c4c1888793022e04bc30c81a5271a025c2504d99835e358464f8d979a8e53dc4724d958b5e53d26a3c593077a06bc3be8d4724ce53546834d47835e150ca218d5e9a8b12fc4274d17828202fc0d44273840609cc14d4cef8c2607ca659c799287632ca675c2b119d31a142454cb386c2528a658c73d12dd32be44891ed28852b5e1bc838b15ae07aa5d7c73d097e11e42c494350f312b5e0d78d0706a635842d794bd0582533a564c71d0e4236621c5c1f703d60e2c5648ad6975b0b043fc4b178b322eba58ac6b703ea2c4e1f3829a962316149334ad786f62b5c65890b5195d2b5e1bd8ad716222c4c6248b1507864a4a58ac37b26e20fec1cb83cf25260ef46a281b10b6a1cfc6d0879911ee47b4a228d9496275294588c37b216a345c1bd95071b2e506c2da93af0f46351c6d1943928852b5e1bd82d915ae506c3d287a31b4616d4a4c81ad24560f949b88b1711ca0e3c3fb91e901fe02fca034ad783620dec6cf8c491b420f8c2da922b11ca47a43cc873d1b352b260f58bad162a07ac1c58bad15ae2c4c0fb81eb175a2b2490b88e523d2133c5884b1396262bd61e387a31ee92b5e0f58bad15ae06b457a4b1987ce498a56bcad70d762eb45884b13835a2c6256bc1f703d62eb45898ad699570f1c93f4ad7959247dc47b91ed035a2b5c1f39217163232261e387a308012c4e0f58bad19122d0c0d68b12991307ac5d680c124292b260d68ac8968716d41f1874516852eb61c581eb03ee33ac5d68c88992b0f0c1bb83fe991333a46598cef19021af48fb88f711f220dc8f688430f820deca358c952a063224a8394431955541e2a1920aaa070eeca8c546ba75e48ac6444cef87c633a46598bb519121c747c088e528f232a2674c7a328352eb6a0d8ce919d62eb43d188f723da485c6a18cef054e51aa6a1c37b23992eb65d683710b6a133ca128d429b27246494c8348975b33a48e68bad23ed25ce4b988ea99d333ac1c683ad07220f1c1bd8d93242e164c47288ef0fee47a43e28ce9032a530608b94c099d305041f185b50f3247dc0d4873d0d6e1af405f829f19d153ae85b8348a3ef0f8c8fb4d93a9d61aec6c954eb8b6a0f8c3cd88f711fa1fb43fd810101fe025c05f81a90282066c0ca8543022e36642c681a4a8d716d41f1822b0d7a1e6c47d88250516032c6c952218a861722675cceb06f60f1c36e8d8f8f4e100a675ccaf06f647340d88ceb07be0a9c11585b50d7a1e6c47d88251b1e0a2a8fcc371239947ae1ef91f8995f06c46574c47819620a61458829096d2ed61f391e297630ef4a0f87230fea23c4a424baf8f4649fa5b5c58f0efd2d6639f82c126961e623f9c24305dd0e2e1c581eb03ee1fcc0d58b5916d62edc90b88e523d2133c5d74b6b87c60f1c3d19431175e2eb45b5925104560a9c06591fa8f8f0f0c1ff438b83d6) (q (ReplayFast.packedGroup 6 0x247568dd31bea320c37f86dd118e10442bd819f0ad206840e892b1005e12840248c7d1dd638ec3118c970ca617ec77787830c3207a40f287310bd61aca64bc033117a0d3c6504c7d882200cc64b88bd069e31f4650d3ed0076059415e8e5a992f450c310844a99071b74463890b082200cc0cf81a10cda1bc43208a2d0f9a0d3c43188bd1d0a074430c92b118fa17d477b9143257a189479187071e4d31f60cf81a103a200bc0248e40945b00cc9f680e300fa059402b8055057a394c0a98e0c9217092c9ee93f1100a20240298055105e0d3c15c93ed04ea059415e931d1c1919a63349142918f03c46fa483180b24f5a073c08701ce033e25780ce8fbb190494d47db8fb6190c31f8e9c8fb73d143238e988ba70c3409e44a7894e4a6c7a044a78c2a129c7a285d31e9d129e30a870706863d2475084678cda4c8a1fec33b0e910af60cf815a849f07bc13541ed931606bc516418386361d0a08cc1e50d5d029e30686ef0cc100260048eac8147200c03c400980123c6a01dc05502d201e2004cdd3001237d2006c635135d002600480f1049e028c0188393074a09c42bd8569094a00340f68f17009a1b9400281c927ba20044028809105e0d3c15c8275263a03ec70f805307fa4ffa006c57b0ad21294078824f07260e94138810115950026078824f001a028c0188393074a09c42bd856907420af40ec81c90c0a00ec4008809069e060c2528009081201649fc807908a63b84791804b062e39041768c8b0132046400840098af615a425281830c0a00ec404834f1002072431b80f1049e00c41c983a504e2002422680a700f20ff407d93eb094e1bcc78743fd80622b2c48581ed0132012c00881191c81029e02983fc8013181401d8809069e20143ee80f1049e4fe40718009014e07b470f8efb08ce4faa253c56907261e4c302803b101221941278031074a09c478387db0af615a445084a71dba1224211871b19751f6e78381d9072615a41d085771dfe117476e804b062e38fc27e82ed09ae32320c1c605007620143ee80f1049e00c40c180a700124fe4226860f250a3caa274cefb08ae3c4a0c1c605006207b40258183089a119c9fc80591df5060e2428605007620241a78fe909e23904789818327da4ffc22b83fd9c3e4fac77d42bd801a03c412780a300620e4c1d282710af6067c2b481a1057a001495880490c2607a410d84a709d207b431b83930ad2322c1fe927f0de6482422687db1c6a38ec71c80570c060d8c9a780788fb715a42bb8125023a32d45ad854509f50ff66458393073615a42bb87db024a047465a8b5b09f6151494283fd19420d8476c47db99160e6c1d08e390e620d643838349192d13a62b4857b094e0e4c2bb87930a0207b46458cbb196a1c8c0928e48886f4c6403e42bd842e00120a9c1a1010b0a5406f400d874a0e6c15e829f04ea028c0d0800d010a375c0a98dc283bb4aac41641538dc2093c15c882d02a64aac21b81dd1b9e01346e4400d874a0e6c15e829b053e09d40518031001a37f4274860525c6201441787db05721b8478f47db874a0e6c964829e801b0e941cd82bd05360a7c051839304e215ec0cf856903424ac4253800d010b038406b400d809206840cf92b104ea00c400680850dc21f6c463824f057220b44188153069e10dc03c8e3b02ca05a40c08e551d7e234e19c9374918f37bc2298c7c8fb71b840d0819f256201f43e687cf10c620bc46940859bfe3bac127848903d2080c10a8c8b192e0d64767400d8342067c9588009118e003400087cd0f9e218c3ed882f190637fc0428eea99071b84469c2b9049e37bc30181ed25d1003602a81a1033e4ac40b288d302b61b843328de31caa093c244800c91a7391c0c082151d9d231e02c844d18fa234c4638f0298fb11344638df291a71b8412782b9105a054c21b8edd118f192418a44e9806215ec2b885690aee37f46f28e7d01e21b8427482b9105a20c40a9834f086e39b40258e330d164fb403c844d00b231f2345c19f02ca06040b48e6b1ca20ce40ac42bd918e37f478f86e10d16234c6e480f1057a371473342bd918e234c3458dc901e2028c78f86e11bfa00c42749297190608647358e450f9e20bc15e4e4581e200c42bd85710ad215dc722807d27da016402a818b1ce2394413c8e769c8b03c4018857b0ae215a42bb844d1c8a01e402c92991ce139160c0818b02ea38cc73b8e51009609e473684531cdd320e01886e11b9203c427482271cf20ce47288055190601f403c845f02d239b40258e329907188c2fc86e10af615c42b485770f9e0d3c41788bd1906194c707844d08b231f618a8e7089d31884324863d1cde39e402c85f908b213a2334c66900f9234e34588c71e3e37f437081dd100a23144178c83086e068446980df1c31234e051804b0342037c0d18e0a8d170e4c1d282710146231c78f8dfd0ad215c42bd857711a600c46f28dc30c0a4b8c40086d70d16379c4d0c05710191a2e33286e11bca181401892e3100a231434592ab117620047228dfb0c7a08640f68deb1bca072400c801b07260e8402586111bc20c3c2fa82e70e06268463e86c90f6939163118653089a116494c8df299070a0407382b8918f028c02488c71bfe068c72348c78ad215ec0d0819f2562129c0518393074a09c4024803103d237d44638c829b8b) (ReplayFast.packedGroup 6 0x3a223edc1eb0012020c03380690022004c78d85710ad211cc1128e390fb64f6c35181f306f2171c98e47db8a82151498e44a78012020c034802100463c6c2fa86190441112636e863f1df6039c0198f170c421164418807d0f960d3c97388bd0ca6450c2fd8e5b0c4222cc4248e831d3a3cc47798f4b263e13c476a83091ac9039e6fd8de31bce381c22c8846810f3b64041c0111df6021c008800900a2370c78b84590c4e020c6fa803300fa4c4c3e687cb069e218c97388bd1c3e002403684af1cb6014401088b301ce07d43ed8f1b1dc23c7c793866d116a3c8c3b084491d8d039e0fa87db0c4e3c6c01185fd22864ba421086dd090a1334253821501cd129e3ed8f1b0ec2129a073c6dd25363b3a041c083006637d2041c39b074a0a64004807308b201446e18f1b0af615c42b4857700fa1f2c36b8ca11c26384440687431c4e0c6c0ae80831c5618fc0738e2c810701f43e586d70682020c71181911c29328622c800900a2370c03e87cb0dae3ab43f38e908dab17f497440e78cda1bc43694087802200240288dc3074a0e6c43e93d700fa1f3495580e7010e081414c40e79e023aa465d88ab1cdd021e0048221041a370c028887d00224f5c03e87cb25ce039c36a8ebf1062021c9f886e31bfd1b5678d866d0daa1b7465040e780120884106806d1b86014443e8f1b00224f5c03e87cb25ce1f3495580211d6639e46fd8e251cbe500c9fc80e711663b9c3048f351e764b1479b53d79df64c5622c8f169d7f383c7398e7c810f3afc7548e131d663ad4311803b895e4c4a008c00900e201ac03780510026370c75693151c3e113478d8f17192e118472d8df51d2253747898033010e09ec27980111c821f2c01d531580a201c4071c06f00d6387c72d8df51d22038c019808704f64c52071c00101c64e3a71ace351d114f362e187a6a79702cc0099336a63b371c98e53a9809637a29c7c16f1bc54dee0d7897a9c1b06bc706534f92d6070c4c753318382357a48ec91d035a262a917c287095e48bc601532383562ad296ed33f25b94c762e593329ca7067c0d08e52a637067c0d085ed0bde00ba2e9c4f70ba5049e30482ed024d4c5600887ca91bb18cc46e53118db24b8a972c3a50726068405a80b9008a09b22eac19f0342074c038802e88d3182c020931b25c505262bd8569034202e40598047093d00460e584690dae07fc0fd80cd0baa052400852d58a8e4db2964d2b1187206ac5d052b1837606bc5a352af81c2036a94cc01301bd4a3e0d88c368bf317e4329528780d2037a7a7c1ab15753d067568f1f101a3a42795c59329213bfe0a587451cc53b6608080da9d7f3acc22c8ea8926b24d40d589669abf357c0e181af157537a60cf93a883bb077415c4dcb8dc20b2613e82c91019370e6e18de901de372a6e1c0f501e6370a4adc1b112b53a863718a489d0b06ac5464e55835e2a9a6afcd5f1611394e2ef85e1005d39460d581bb037a30fa722c12503bd38360d88a30997715ec2b885690aee37cc1258e70918f19b49c741db874a0e6c7064119929206ac4c7400d88a207aa004cead074a0e6c0d08e451ba63bec46380091e3e003414d8e9101be09f407d8e1f095e2b62006cdd31c8a3bec02c8e851d5a231c6fa81191e2e067c0d081d3001a001412582191d8e076c728802f081e3b842298cba9ca30164729804b08a63b820edcec71c82394405181da9ca7092c03e93f90f9a182c9558ee103b6394a006c119042e3c5a004cea1001219b408c8e451e2e1bbc31b86d51ba63bec02c8e85074a0e6c72a8299001a3a4272ac00902323c5c1d283931caa085c1354e558dde183420e8e5525c93a8608c8f17001211347354e85833e068443e92b11bdd39ee31b93889cef0de410e4e6b8c1a1bbc96a4e55881e18dc0cf81a103a600bc21386609c8b4a1c7224e499e2611747704e459ba637d4722827f1c91394e0258e409ca339040c08ec68887015c221880c9c933ab44638e4500121834208857b074a067c1c98569034239242508e510cda1bbc357826b03a24a7a728c0331d22015c03e87cb0dae203478f4e49a55e391608c8f169c73067c0248307032604d271acde71d323a3c0738e109c1b0a6c98e4def806600e46f74dfd994a06c45f34de587e63b626ebc39307360fea56acad51b9e2b1c1538b0a9b9f0a8c1558ad095ab2b0456a8ade9b934a3c3564ad585622b5265dc60b27f132d630694570d5d230e36c880c90fb00dc0198de4900b012443e434180b24c441a041199ba60464402844d08b2230c77d48058232067c0d088052562325e6e9845f1dc1201608c8ead1ba6118422f8459118e3b847898df51e3e001477d86e304964f74402882f057209f49e58e90945b00ec720490b8f9a01e208ccdf50c96067c0d0890b25620464334c47103d504662bd85690342067c48592b10942002430c81d10cd210440178a2d0cda0462516c90b1d5a374c4638a2c98fb02945b24a2d8342067c9588f1f1dc21b8c63e490b9d5a374c463800527ba4f34404834f145a3c7a334cead1ba61b744638df5121619a464b8ca19062001264bc64b0af615c42b485771ce24fc49e6805700a601547818e8f1c3a39649bd8339044d320e76e88311cd919a6463819f03424ac477080331df6189c02c866892173ab46e98df5118e1b7448580050c96))))) (q (q (q (ReplayFast.packedGroup 6 0x3afa0a9d3131e3e12bc70f407b887638d4a0893fa80774ba493992e28063121458740119d5a004c00480450086011c01880030022076c33381530d1608643a780590b9e00ec0c0807b00fe0ae43e592e71d7d01ee7758e1901d601ea01dc0130012010c0188e470592382c316803a8b9f3b3c70a862d0b9d0ae615c818126f220223a7cedd1c7e39bc70e8ec30c1603ac9fe468b80260024023801102a61a2c23781ea8d17000c00881db02a6004c00480450086068493480df015a02bc345865f03d51a2e31e8f1b0c1a1abc35885eb0cc2080c10c839307420c3c8e6868b033e1d3c0b2815925ad1d3e0cf87490f5e151c0ac874f07e63b1a3a7cb8d16823bfc5d2468b833e0e4c2b885690f1e171c6f287350a8a058c6e3867591c206c45a046678006076c31e84d5a7123c6a0edc4d500223c6c0018e7b002600240238e8d1d1e114c0188e9903b618b470885cf81d600ea26ac0111e36000c0a98e7b09a915de31a88e889ab07d4018801303b6387c224c05703ea03ac15ec07d0f961b5c7a041538026002402381219dc2114c77d40118026002400180110cce010c0238ee11c82011c7248057008a00c409087cd10c6001426a8f128243173c78940119d2200440018013001201140218047024208640a942b98c164eb213fc125023e2a420a9cee11c82001476393991e25048600986668023004c13f80039e360044001844d0936325c78b408383a2011401740039e2e004478d81a1000600c401c80370105000e00180110242054c15c84110baa011c770415380a201c40a941218006048415e805102a701ac75681531d210af609082b99d22015c7568629135e054e70f80eb0cfe22da090c0030822004403885d500860ae4070815301d604849348e0a82a70384038926901d2384a090c15301c210442ea804500e217f478f84490c461b8c45d88bd23ba4aac1a7812100fe49a415e415380e2054c75684a781d6387a164ce3701d6382a15cc011000610442ea80431c82000c20885d50022010c02285fd057201c478d82c90f9a218c95586750842129c0a9800527c222aa253c4110baa01142fe84a71c8a39a2253c7df1e3d112678f87df1d590b260bd8000857b014c70f42b9802622ec45e886325560d3c210807d000201540b28121057a38ba090c68b019f04840ef400380223c6c0018ead057200c401c8037006a0b240d080bb04d239b47198617093610e427984728107020c06742b99e3606842bb844901c202d40598675048209a443382b9000911262bb80971e36068477d805900fa1f3443192ab0cea02ec12088ab0892129a33ac4850fb515de78d866d002615dc33a8485015e1d3c43187db8daa020a2bbc045008e004c04b857b0ae215a42bb8241015a1d3c43192ab115639c473680f508911d3e3ed87cd0e9d1f6e0d0805900ae014c7478e1d052a035233ac0450086011c04b80b901c219d43e6807d0002016402b805502ca3b7471f8e6f1d1e39642fe93fd11a63b0a33acf1b255619d471d8c831cda1b742ff81df0d5e0bb430a8eee8ceb4aac4318f1b0bfa108426684491c7e39bc95e81df1e0e0b64090861500021cd4357834f0e0e1b7445e8f0b0c4a450a224c0590c4e01f498987cb25ce212422042b98f7a22aa001c01100063ab40708efb1e3e189c78d86e30572020c99c80b90062011c02282411cda17fc9d242b98c4e016404b80390fbe22ec45c886325ce10fc22084ad09564f1a001c011033e0ae40e98ead00061f6c78186230dc611243ef85fd117622f4431834f084201f400084cd00a201540b28e5902b20ce47618181276238fa224cf1b033e068476e840f008e00bc22480510ce91f6e04b8f1b03420164313931300fa1f343e5834f10c64aac97388bd088220c445a88491dd61f6c24e88ab161f090405d48498b5617f442492e8916b16ac04b8047008a3bac73e85fd277a212623c93c290633c6c37187df1062129c02380451905129e04181a1019f02ec13480048007074c78d819f034200c40018039006e1f6c22480cf094e01a4017840f1dc111262bd85710ad215dc0d08e7108923b723edc1a11dd6112473e44a7834238642248e0e85730ae47564449893a09a405d42b99d22004415c8f1e859307ac24e84708573015c78d81a10dc6203443582c9102a17f4120834f00fa00c4073c0bb01071274770401181060044043c009074a0e6c034829b1db100460438f1b0cda0024041806700d200449eb80e705723c0474b8e5f108e538479d42b98022020c9eb800900ce01440098dc3057220541a7886f00fa00046f78033006a05946f98de31bc237a431388491bf10ae60088083010e4f5c0738f1b0cda0024033806929c20ae47478e5926fe3c2a15cc0090106019c0348e911cb6211c79340e78012019c034805104ea039c7808e8f05724522073c00900a2370c0738dfb1d2e00cc31a93b481cf00240288dc301cd0ae600480511b8620541a7807d000200cc9c740e79bea3a44019867f2291021e78d866d0012020c0338069002201446e186f10892129c787808704ea034c98a800900a20044041806900ce1b7478785dd057237ec6f380e70c4e452438386d71c0622e42fd865285731b74004808300d200440288dc30af615a4019807d0f961f3c36b882f04421f6c2508471161e029415c8eb32292) (ReplayFast.packedGroup 6 0x47326d3c6891b4d47ee2aa851aa3bb051c0a18c70a293109494551478c2a1ab2851c1d503a60a6a7a5c8d10dd13d069b3825a9e7718643564f37840e0a7279ac7450f393cc63ba93b6851f0a3c9ab4f278b36109427c4f238bc61ab278fc8e50b6250a211fc01301b10246048823e9e2f505c28b4f13828207d41a3482987c2031436585b108f220a2785c3bf04b24d9c3c04f038b3e1a7c3c94f01a3d21a2a411c61924c90c9e1f08823064d39660978e589df7019c0ac43d991ee3b0a142c3d923d220fc142831e9c77045c71d4ef38d7a0f848fd88e88a73163429c4eef87c20a2e35e828a8a73047c29c84e29dd7166c24f4ed59daa094a773c741097e14a40a5851a919f0ab41f086bd119d3b8632a86fa9dbb16c4a284ed9812e517a76ac1d91d193b3e0ab951e9d8f0e7c17f826c9d870f649014ebf8bce17b436846f98f421a8437c4487890e1372759c6bb1aed3ab639e8d529d530f74a3c4e9d88a23ed274cc2cb068d0046008826a9d2f23948f4862c9d231cbc1884e8f8cae17d23f2c31d0fc93a3608b830e9d1319443764e8387c252ca73ec6cb1b611f961ec832105061f9273dc5ad11d114ae295921c9cf3050c1964e7382820d42738c1470e8a0cba736c23904d939ae1da877c9cd302fc6a34285850a1e5a733c1e304dd397e351826e9cb70f2ca554e5983d20582724c12f061d101634f84049c8f16c4a2e4e45808e13ea720c067032d38ee0ec81609c73075c7084e378ac25392193c327051138d61cb949a850b0e24142832a8f93067c16687c89c67148c0cd4e2f83de04bc0b04de1a8e650546f04e2d8cbe124a715c09d10f23e32713c59b1bcd389632f90e89c4710942514de18b1e1a246f043d587a60f546044e1f812e327a70ec35b185d37fe1cf8391074a37fa70ccbd502962d3270ac39f07220c4253ecb971aa605146174a7994f229f42fa4e138d0632e2708c2cd005d383e2cd8425197613e2705d4c90535381e23c8d769c0704cc6f24dffa46e4cf41d54dfb87aa0f446174df9808a4d726f9c3d31be537d60f182209be70f4466a4def8bba495a6f1c3c91bc537ae02384389bd31c342fa4de7884a127a6f2c4250a8a13fa6f1c26d05ef0bdc1d54de1813e3e326e9c65f0df5373e40e8c9e9b87078c274830e9b370f240f1944c997715cc24f4b6b8d022daa650c23b0abd325e11a826c8d9f1b3436785f499070f04a384b1787ba5312587c03d27c517e631485f88683115c1a04a2d876e48e24d7c59929cd2476020938a91d30f84a7748d38552373a043c0871e2d22de06980fe84bb16c412e48b5879252a2459c041270921f602e939a8d1716d4345462d87ba18b2433c0412779212603293fa8ebf0efca42406380c622ca224c75f0ea61d6c3ac9146886f18642244301860210da15ec61b057920c61e38b168fb70134851474f921e126c135468b87c61e6233fc3cb02661cb4189466784064d5a316c5ad285517562cb85c08ba3081c367925c864f47a43cb8327063d173e1cc838d04d9173615592ec8aef1e84941455f87d2501227bc4790b12157a274c39f071e13560f1826c895f0a6c14f808b290d12b61da9444894f1aa420244998a1e212a249c1e3044d1126022826903e50cc624984990af90cbe1988385065d10de08593de8593015c8a442bd80964c5a15cc53f0a7a14c46cd4083833e068404141db80ce058a0a9c06701bd04860d78d6c8007000c6e940e786f6087201dc60b00750146305804100a1038e998891c814f02c435540879df61144770407b80ca15da01dc0410075014695e82ed272500c6020860b25c5004635180b480073c6c1d2819f0736068400180111d5a00c4226807b00a2074c31e80a71e3e0484207849b005e370c034829f01f6021c1408e1e814f113405340519e36000c018844d1cd600c403d84e91d223ab478f827d1e3600c403d8f1f074a0e6c14d844d0006048424d80c70012370c028808701f6019c7a08815069e038c01980351bc1038e5168e5a810f036c56c8e1f095e3bea03dc031089a000c029c63b26d900c603d8efb010e00440018f1b082217542e8815300a649a407080e31dc210442ea81a1033e00bc0e88031007201f43e68863135e17349748485017609042348004806300c474640e380ae3a42029c41100221754071805700a63842071c39b082200442ea83a505323ab40a9931b010e000c78d85d10c764ecc07340318342399c071803108d1054e04380031e36174420880110baa3ab41d2839b00a201ac14c80e70c764d7a073c4a71dc23d0401c867e81c7399c7468037086e4ef2043c07b1d5a00440048dc300a2008c77d85d501c501ee0088003033e01ec0198035010e37bc43e8de1018e086c6fc8deb02a604f418680e682a7000c043807b006600d46f08def018e37e443e821b1bd613dc073c7631c05021e03d8037000a3c6c008807b0072068413480e680f7021c03d80591d5a0044001815303b6129c03e87cb25ce387c7398f1e83b7085c0e98097033e06840349337005e0384207805900fa1f2c97387cd10c63c7c77080050c5a4ef43059313088211e425693c282a701641d2839b0536054c06d80e10579054e70f84491d21021e001863709a901ee78d80031cf601646e1807d0f964b9c36b8ead0006021c03d81530b9a18b46ff93f9042e)) (q (ReplayFast.packedGroup 6 0x15cc2b284f898fb31f45e052f1a5e2108aad0c00523860ba48a0559f816209ba939d273084550b621e942cab3b0f1c3c6559b8f461e3a93cc5930b7649e47c0559985824fc2a47c2cb06da523a735d2eb1cd5565e1e29370ab2b0ac41fa5593878e1e84202559186c254c233bc6950ced1ca635287290f25563e2dc934b8f5e129a4b9c22b269623a2391d47d0e4625caac6c3e30351562e39e851e9dcf16bc773558986e63892a99c3db2a654eb61b993aca8af169ca2b4e5986f23962723c3e11c8d561e1d280030cf20e4c1385407806e0012851c5b5280d12be85184aea9f316b4a7c546d87ba51b25acc3dd16b1144e1f185129b2701bc6c94cb387ae32caac2c42b257e00ba668c3dd19a1517e0cf945eab0706c40de892aab0306f459f557f8622483418755798b7255e21a5c38d069555f63168c22aa97070caa541ef83de013aabdc01d002602eaabcce0d038625aa763c6111d8d407e7e580e9203d55de00e801301653f3e32485f49f6f011c21a4deb893a37aa7d5d15b1f563edc7e75553aaa61402abac3cb0f2555ce1cb838d062155c60868136aadb0744ab6556f84221d1a95fc4c7257d463622f9164a2e71a8492b421384fa084a763c047271938be1e481ef1c5e3b1c187515ba2b645cc229918caadb07541364fb788a23eda8adc45908be456aab5d3c9094555a633c8002aacf186c9bb5565849a092c7fb506f921e10c4837861b02c1558e32b9296842718bc10955618c224e32aafd3db062155760d885b90b9606f4545555b8a5a14cc6344ec787923b1aaacc3cb1b2e1e4aaabc59f093d55561bc8133294955260e89548aaa7243c0b05551a62e02eaaa7c0af005d4afe16692beaa9b0db490555358bc217bc35944ed8362070ca9a44e789da139aaa5c1b112cd55260e9821caa8f45fc8ce84591f814a3e0e1928ea89b0f24a2655458362070c0de8b40aa87185c2184deb8c2e37aa027c12f009d0c0e29e8302aa832c1438d8b0c860714b42998bcc85ef0c0c17b553f89d20de445a553d8e362ecaa9dc06700d23a626aec1c103863572708d2371c220eaaa9cc5e50bb21cba748c1d103ae3a4273bc1e31ced3a462f985e11d2154de1e8832aaa6b14b461e48278d120efc4134ed987721fb441b87b3034a3b6417755338b5e052c0d4553187ae4814a59481ba95e206c47451fba3f6499a7a5cf4b11f554be5f981ab16c554b62ce92cd0f1d54ae474924316d54c7638e931caa53490c3bf4e19858252e253ece1914f9549e3069264a92318743984d279a4e52446994d278e3a349aa92c36f06ea0b5aa8fc06702b5477630c81f283b71f6c0f98619093d035606a81da9c33477470c52dfa5be3d4c0798f92847f005411f5519802a004c06b40d5804a007c06a4de9a44637a42be550f86f207a410e42e38b620314171550b8b3a49faa0ec3b90b1a5072a81d1e91145530e3a5912aa963530ca5854f7a9ee54029d6c155275954060df81ad187d53fe902862ca8c716c435d9462a9ef100c1bd85caa9eb50ec3b654efa6ce095aa73c1ad181153861b88402a1df052c09147c786ea1f1a3ecd0ef0fb20692693c71b1a4d52a634194a8a9ab0ebc179485d82822172191cd1f06aa353a0fec1cb064607f2a69cccd06aa3352a67c437044d53361da877ea98b182497154c3877650a297dc64525f54ff62ec93fca97b0dec62454b984560edc3d954ab8b1e499aa54c71d0ef539e616083571cf10b8e365948c800f17940034255a4f61ecc17182549c27499433693429b4f369c6d48cc90d0a37026d3cda70d02384a6d3cda7198d129e1e684a6a94b15140ce54a3879a0eaaa4dc1e704dd3a3e32d8e8ea93309ac33686190d555056a0a8f8ca92f0d5c19644958b3615f424a8500a9231c846dc54878e161cc2a42c5b118c54ecea4293b31a1952161b083591a7951e61698348a8ef0b041785475840651c61f4925c9e6b0f7479a8745028e4d22a35d021222603ac7e6545f8ee60b541d5545d804a005c05a54578b5a16c46d654518f4e527aa1cc3e52a013cd62d68f34a857353ca14c2c1050950461dd8b6aa80b0794113540383a2074c10f53fd8bb61b6a98fc125263d39f673e8cfd27f71aec67a4e7d8d7a39f29f8c14702454f8e168834aa7c30f1420042858e7e0a129efc69f0f154f5e32f8700a78f23dc34547198e321c7c2eb53c3824a1c8417953bd8c7617d29dbc65f084a151423a53858e2a4e129dac4bf09bd4ece1ad8d028fb30b9c16e87d904a543be1db90ee84471c1c6b287488417082c11142e185c2094a9d6c2d10ccd131626384c505ad02461488090a7370dbc20150ef8fd61fc418f881d0711236e8778dc921d51eee475836311b50e261c482db04a5048e1ee8745269218b208dc11b02461eea6e4c6151b914e661078298867f0cfc14c4e2b9c5623b29c7c2d107554e2e0aa94baa7132394915538583b20bc29bcd22b26bf490ca594f1f9e3e48aa9aec2c111ee23e441b88430f820bcc196816d0ed54cf62c99339a8aa5362998c60f0e614c7e93682f2a63b164ca50531b804e006405a5317808a010c1874ead8e7e3ab298ac3e70aed4c4e1eb9250a5af0ec412a52c58cbe089a95ec3dd07dd4a2e00e8013016d4a0e3a59156a4d300a400d80b29c9307a4724525787961cb42ce8792a4731134433521d8786) (q (ReplayFast.packedGroup 6 0x227e2d88a5c90e3104420789be90df16fc2de922290db1044207845722b121ae26d84228a2b446428a9078902b316c0d78d6e901719b4338829e8fcf17642f186ae8ca74ebc47045ff8bfe194a3eec72d291d1f56297853518d11ede30292e28ecb49f42dd47598b2a170a3a8c40307f60f1c3d347179c1a4d3a36ac66d26861aaa335c0410841191e2cc959a8c8702c407e461f9e0a3d1c2848f2e8bf73aac75e85091d6117e602b8dca8ba71dd499645038eea0e9c1ce86d101ba190c14c44ab8a123a7a1fec4ab109d0ea63b9864707f90c8636586bd1b2107a66ea84531dc500d67218e931e423abc01a817b01ea110a0c0cdd508ae3c52078c5cb2aba3d3c550407f9baa116477e4063ab863c62019c0631dfa0744019807f0c3a085410b8f191d8a3b2203fc7750ee610447e740639baa00cc10b8f190066018cadc864700fe1d843b2875b1e66174c7a6407f8066018cadc8647042a1d6476b406388b2189c02c8033042a17e40318ea51d823b4c03f81e903c603c4190914281e300e445d88bd10c60d3c36a807d090a038407880eb1bda442470b40638bf200cc03181810eb617ec7a6418180b200cc3b987710c3a01fc186818127aa1f34431872f099a0ea20c0c18102ea38c495d875b1c9501fe3b987712921018e2fc8ef100c605940c5818102ea3b9471e8e5709ea202a031c5f91de23a9c22c862700b2018c438886f0faa22f403f93ed0a0600d46f88ee91c7a0c3421b4063806611640318e572b6e1dcc32383450ea1018e3b980630f6e3bd22fcc033042a17e43b08ec08bf300cc10a845900b200e42fc88bd069e01f43b080f51d4917ee3b987b68bf3189c8a1876106431b74745407b8ee601ea019c0331d2509de21b8100806700cc6ea407b8c8a1d1a019c07b1b9a277413b86d711720c8422c85fb1d5e17e440a834f00ae00cc31487750ee256cc32986dd0c3e1d4c702866b1e7d187e4ee82770dae22e419084590c52194c36e805700f617ec757886b0bf220541a780330c3e1c5c3a5863f06d656d421b8e008e2f1dd43b891b71c1219ae1348f3a8c3f1dd436895bf1e8d17ee75789dd04ee20541a786d711720c8422c8057006617e42fd89dd00f60dac768874b261117ee78e84371bed0ea62fe845f27a50c864ee807b03a23734190840f0c3e0ea223dc753236d0ea63ba8579075215bc2b38efd1e4a4bec984432180f6373413b86d711722774ad9832108be3b8a190c6290ca61b7402b8eaf1dfa21ac2fc8f210fba3c7213bc05713ba09dc22684591d5e1f9c4068f211dfa4fac710427780f61dcc3b88a0300f627742fd8ea304ee22f41a7832100ae01ec4ee85fb1d4622f41a78033117220343f3862904020c6c16482751dda386c6f8808b08f64dfc72b80670cd63b7c43680e127a201f401a8e3c8cd71dd4765447b9dda1dd4add8ef484ef56cc02b880d0c52080418d82c904ea17e432986dd0cd61d4c38b8039080e0b24156827700ae20343148201039656bc3e6834f10c61b5423d93d28e2f1dcc77a924f1dd919ae06e8f4288f71c5c44f847b0cd60f62751c62900ae080418d8dcd1d721d4c3a58ebc9b9b1dcc3b88a028bf73abc02b880d1e422774adc82c904ea18a402b820100f61dcc3b8863f1b9a17ec0198f291d4617e43a98ed11e1210dca488e049e131dcc3b894911e7d3b4630f87750ee20c240f18f3f1c0a12743594ea393ba01ec3148057040256e431f8dcd1e5222e497395c08bf718a43b987710f960d3c97388bd2652037436e86530e8217ec5018f4c9b9b56e431f86410ee61dc478687531e12280e18494908bf31b942fc432180720c824eec07b04363c62190c0f52b5d01ee112807b0cae0c8246ac73d1ea10c86ae68f2c80f707443098ecd1baa37343ba87732b7217d403d8efc83ef16d40fb407b873a0e8c771803908a656fc1a4807b07460e741a4832111aa197c39f8a0291ab5734751432186421cf4768407b874e0e7475e8e9f0c6a235432f8ebf05363d1c13e807b0d76277246ac66114060d7446a8f5104fa1bcc7a34ed18f124ca2766c7750ee610449de4ec58ec23c922e9c61f0ee61dc4ae7404d809a174a3acc7710ea61d6476984f12a7137366e68ec12b72574476686571d17573476d4dcd844a3734ae98ec508a63a2c1d3839d03a2184c75295d50cae196431b829b1da209f403d8ced8d7633b2aeacea51d161dd41d38773073a17d4aea829b1da209f403d89cf0d76197c4ee55d59d7e1bcc76d55d38eea1dcc0e884112ba23b3430993bcaba3192c11255cf89e21cba9eac45f27a9377e77c84531bbd283639e8a0cab9b0e541ce87712b970fec3d455c98a86571e6ae9501157606bc58448e1aa8a2384ae2c1ab037630faae1cefd08a23b8aae0c74526511de638a86790ef13b2e32086da8eb31d6c3ac8ecaab7f1dcc3a355bd8bb21d1aaddc63f0db556e63ba877303a2103c30f85f483fb09f433281fcab6f1d6c77a55b59e7a1f7c774407b84fa01eaad9c5fd0bf63bc2acdc3c72b354b8e12692e2963f56cc59b8689163d56ce3428683164156c631b864304410cfe1cf833ea5e31a8c37e51a78c164bc20f0c03d0c1207823e9cfcd234e115c8c5403380661f4aad7c05700f94ca631a9328ab5b010493955ab887a35eaad4c8f723da3caaad3d24312d9569635d8bcaab47) (ReplayFast.packedGroup 6 0x2c473189d1237d252623685e70bbe151c3308948986b179c2f887470bda177c3568da1136246dca708a0c94a311b4016801b0806064c3268134933728344a9c0230bce4a5c01480df122210448ec919b213a409491790e6928b490ca39491194a2227c2368ebf1222368437886ef128a151c4a4ce9d03d5251649b89451d7e2444528889f1b421bbc2368547146207aa4a2ca51113e244475f89491b421bc42f385ed0db650c41e1802d003604d420a846d10e2153220ac5df0be21cc420a4925823e246e4a2895328b624aa488cea31d7e294444f899b0f4a11b429185ed0bce006c01486db2862527c20183c301760d4c08080230052035c7f1891b124a30d44884ea39d7e294444f899b0f4a17b42f383c71d45266e528889f08da24dc2a38ea703d526061d981af130251144cd4ec5804600249118395074e00cc1354ec1a2823af61f9911294a32944ac185e70bda3afc36d80ff052a55e4a0d837b0de6089275ac01b005202ea758c1b112f53aae1cb91e29d4f3afc208840f14621bcc752d1712316114c7e64499893212c2726c3c31c993a8ea1886da8bfb17f4020926a932b54a48fb494f932a06ac4a74a35946a06bc4ca49ff92d627fa544c5ed0bbe1ab42cb91b9136326c454489c50d0a2952732c2b30dd5398e48189090bce00b401185f10e8e246c0ad873d028a398c84e8e6510de1e9a506c73f14193a7e019826c9d3b10442078e09a2e2462c22891b09bdb00cc1d3839504d92a0e8d2917f21a6211c8454a798bda177c209840f24d21284251859f0d5929460d88a50943f28ac6f68a1e94a307044844a318822103c5188d5b08a2291e22c8fa89463104420791591ade4602509c43d096127de2dd9453115127b62c2858314a91056207841513b3166c28049c186d20ffa44fc717113e28c24dec73f236d1c5e1f68716931f1634390921e8f1b0f34350878c9293167c4e0489f913e0dec08c491f8b3a22e63d086a11955227e45c8a83189217c42ef85e70bda29e44de88b915060f1c52389d913da27dc44f802d00361b4c35e8e9d055a247c7048a510b22263c4a4813506c6412a4c7ca4713b20f844f689f7113e4dc44c78a1323ee0b041ac8ed911ed3a7635e89f7113e00b400d903f21da04d41ac9597142526f645c8a830ee2291c4ec89ed13ee0ee444f85ed0bce177c016801b082617c420a89bd03e63a7453c82a70da60f8435e903f21da3ad4852813d05b616744b985a10af93a7645c8c4915053a2e92191f6917327b44fb8593148e276493388e523d222e2523ca4713da27dc44f85df005a006c2f88e8b15061cc438e906d283604d2745ca4728d129be3508c96948f27b474589ed13ee284c16083e70bce17c43a483590e7e291c1bd894927e229ba523c3fb078e291a745c3e70bbe006c1b7820307f640cc1c881f30536087c379875093db0f0c1ba91cd13da3a1e01180291caf037c07f4c8384560a9c6414e4f8f42229244fc89f023139361b4936a913f227c38b4e4ba87a25b244fc89f022e2a0c016802306f606540b193d913ee29bc4c78a658e7a4904345489fa97a227a523ca830bbe17c44fb87310e3a0d648aa49ed923e06b44c7489f8be2177c2f385ed14f227b42918117148e299409289f706ee2ed44ec889f14de065447484bf0e7a0504a3d4a478be2177c2f385ed14f227b42a28a470cc229bc3a386510e7a46ba704c413081e1aa405892709bbf0ed491349ed90da390c52344e989d222d24b5c71b13d9235646a896b0b2a04624b5cddf11a924de49b896b037624aa6efcddf005a006c09b90629bbf377c08f81190b321c6c4a94ddf927e06ac4c04ddd947602944d648d588da23542e3811891ab103c46a92231dee104478783930736377c70481931bba0ffc22987170a8e07aa704c40f1dee0e4c1d0841506263934280837709b628940d789809bbf235491183930f1e103c77b84151bbe393428084db14d627b638e89ec9bbf103c77b84111e1e00b400d813d1bba15144f8c45303d523561d18395006611b446a831713e200cc743840f1df2105472785011c1127c60198e8703263b6c17489f0862f0c5c0c9831094ef1cf453b48d591aa1334016801b081e3be426d81371c9d23560198395074600b400d88d51c9627b409b831691ab103c77c80331d0e010430384150a02395c16c88d5089a4e4c33548d58bce17c46ef874711aa29126efc4111e22103c6ef4e57805a006c09a49f18bce17c43a388d513e1392e0198e87005a006c16c82ed0276393a6cfd1e9247d294e96085ba89ef1fd427b49c18826103c6cf4937835e06ac49b446d94a6270432f846c93a31aec4bd86bd036e2744a4f8a229c871044207846e94a71044207846f14ba11b24e0c86d03d526c64d88a530d1227024d8c6810d0626c2236c86d0822103c23681ea9c7b0b0487745158a2a43fa718c3e7260d388612680308233560c08c4e1ba2b6115c230845d22b9385e22784551f5937b621e8a2290db21b46f64e0d8082469a4ffca6b0e4227fa704c4db05da27b26f8c45b1f7137b67e08411081e45946e6c45322fd36862cb8da09b2316f42df857c94bb179c2ef866090db21b4208840f14b935be22f8e9c94bb3ea4501c44f1f6921b622e886c93bb0b2c1e494f2839b07340e787b2937f47a472348bd8d7646ca45cce4714b9)))) (q (q (ReplayFast.packedGroup 6 0x9346e540359e5a060400d8efd00661dd41d38773072a0e7419086f30dea195c32d829b04da17d46ea8035147a26a44e686cb12563ada01ac1e9018e00d2190cefd0ba60c840f480c7006a3752190c3a7073a0a6c1908f2083033cb43ba891b1e5a244477e87710ace15bc1d389210c3e0e7414d835303021ea419085fb06de0dd41bd84aa8c3f00cc1d3839504da3adc6ec8f2f0c3e24ac22b8cac8bf717ec36586bb19f517ee67986bd1b5d12ae2fd843d126e09f42558e94926f2dbc669959919950c861908ced19cd060600d87750ee6195c32d81810bea290451e89cd0d96187a495c0331cfe093479e49218dea4f3248dc6f3265924463b986390e8d235600d827104da022c94f47c9846a157c1f483ab0cce000c0338679010609b20d0c01b07d208d416588b10f920684ac39317005e54ec9cc489f873e0e441874411882237f4437c1af17e51c5e00d80ab2a9d17c68138f5d02ce3dca2f3c01b0c32119a041c01b010600222efc01726e511b63839478866b067419a819682434a3c0908c58882306c40e18be6881f06c40de8b3887fb10f48c440878e7a32ca00dc71708da23542a1891b0bce17c42ef866107fa006c0f58a3526f61aec98988f723da26043b8846d1222104420791bf010e21ba38bc71707f917c61fe85f1035e261a2f8c921113e179c2f8874707fa0f5c39e94b311ee47b423688d50a860ff48e2879f130124860e183fc92370ff448d871687fb2484721801b11aa24845158a231236227c291854507fa289248dc91b11a9248600d85e7082217c451587470e7a287c8c4491b8a8e11b21fec73d0b5a12fc2c085bb114e47a4447879507fa145a48bc71b0b1653e2489c8a522e61eba486ca5311d124262b3856f0b8d235600d893690e30f040d2486d855a0f84a4145ed87ca17b206cc5a711d100b68eb90e304fa449a014d0c7050e448a011c3c51a85006e06c801b078a350c016889f003603641e2937110da008c01480df1d62179c2f887491222256c0d889650d961cfc811486d8046179c94b85f10e9224444ad81b112ca25ec39f86cb224609ec87046f794a62a5a334c6bb114517b61b493b888270f844b94317a4ce14b4a4040b78e3a49e200dc0b710e2006a08cc3c31d560c5a00dc0d9005a506c3d380d9003603fc0118029078e350c06f401b803629e443880b681b300b408c40b7816e036452489110bce17c451f86bb0e8e29141cdc73d2379036605b8a5d146102de0f5886d005a006c209840f016e3bac2a440b7816e07aa06bc0d71fc502de208840f14621bd4752401b881e03642f69169016e0014020860b0822460c00d80291f8a442c229805927f202ec7fb40b7922203642f691b30822460c2079169073602dc2ef801b03e6086c10b910b0786435c7e2827d08a647344e745ed8bda177c35986af189200b42f685df0d5e0e6c37a80b70cd221b41bd854e8cd3006c01480bb1bba3ffa1cdc5ed0bbe19a41cd86ae8cd3036405b89110822103c8c191b322d246a4228839b1d42442a06cc0d9016e244433c88d50dee28c433446f78f421bda46ac0d9073626c206cc679016e00b444f891111aa1bf43d089ed01b221b42918909138a169c2dd88a7115247a48f6942524ce269c9d789a2921300b444f88d50cf2244437e87a1016e0364436852313da242452a85a70b76229c45491e923da50949338a05275e279a484c5df016e235433c89110dfa1a243d0802d113e0364436852313da169c2dd88a723d22a5c50d801b00524ebc0f980bb000a02941268fea91ab02dc52e4669935a28ec3428a4884a30944125910a816f19a446a801b005202dc2f685df0d5e244496f8917121a24840528ff891ab197c1cd46699d6a04021cdc9110bda177c37f86fb0f421aca06cca3b135a1a245264063806600141268eae805b17b42ef846d005a1e943d185bf0b7a018c3568da113623c6c78e922280c703641e2846d005a16f42df87a30f4a0e6c33c80032446018c23685470a82242448d40638bce177c208840f0cc2018c0f5439b9d8a36849728415244503661e2846d005a16f42df87a30f4a17b42ef8ec501621aac20a886f073603641fd4415874e3a7a06cc02d07ee1e943d185ed0bbe11b42df85bd1d8a02c435589110822103c7438ded24ba21bc10c80870cd100b6011802901b200b4a4f8e56805b00b42cc85df1222165c2f686b30dfa2a2206cc02d0b2e00a400d80b50b3216542ef85f10e5e24442b085ed01b21acc20a86fd186903662f380230be200a41e2949f080203641f28fe30e92244c39f91c4882b24442f685df0d661bf44d888d523a900b64958a0d005a105401181630bce17c43a3946912a524ae20a83c72a1924961f28c88882b25242f385f1082a1d1c4818a0d2389240e1b890b4882b240c488894908da148c2f685e70bbe00b4011801b082617c4207802901be527ca1886fd08061acc1d683c30cf20d4c2508135082a1cc43a38097124a24ac2c681a50fea23c449f89ff20d524fe7958a76924b0f0c2368523124a24ae5358a6312d6309248dc91b127d240e07f8909125606b44814909835606e44844949929229442f685df005a008c00d802902b6253c355899b017626c480181a320d1266e2f385f10e8e0f14a4f840107ca266a4a7c94f122211b42f685df0826103c6d084a10d5a) (q (ReplayFast.packedGroup 6 0x28644ef85b5076e0b04209490587ca0f9c1ca8579120a06c44f6492d8e3a2782482c5ef0bd21e9436d86fc8bfb139422345798e3a25722bac3b701ad159e8db871d0e7e27821cac9fd132e28644ef824b876e05662da80d784562d62031c0d702b2018c8f280d70ee217f44fe85e10be61cc40ac8395080224143d386dd04961e0401a83fb06a615e42b385752a6a4b3c24e850109f2064c1b7895114e6566450c45fd81ae47942f085f30ee21cc40ac8395080224143d386dd04961c741fd892d0b0a0efc2d385fd0e3a0efc3b88781006a15e42b389410d12379c4f249418e3a1dfc47291e9284a0dbc4f045fd83a6075433c86f10efe0a6c47289c723d23a0c4f7424b806a11343b885ef03a607447408e9b1d72092c1268e051e7e54d41648485093a3ce477886290bf924b62f085f30ee21cc42f489ed06de1d24507873f1e99241606b8395080205642f080d70ee217bc3d286ad00c505668f285e10be6035c3b8873113623c9206bc0d7078e05641ba83fa8af70dd4aa4415981ae0064013802103aa075c1e383ab001202ecac98569000619e43c9857b0bd217842f9873502b24824212955682b3074c0e8822081af035c0ac892d08060f0c4824931a252093486049058bc2006401585f303a2039c9978731120a26c44d68931206e09348214931926209340bd8f84926305ec7ce490583a244a4860890520d924b60ac8400920b0934496415983aa075c48283ab120a0fec00c802100564794073836f265e05646e38951126624c499e89268f0326a438e89a281af000c91b80d70f0224161fc95488f03039c1e1802b003204d420183ad03a60744110836f141a24144a889ad1266164c3c088e5107e25044a98926920b17bc2f081d303aa008401381ab14361ab4377829b01be03fc4824a1b823a17842f9873120ce06ac38e8996941b24c40d5895c81cf074c0e880e681af006401380e101660384010802701ad28160ea81d7078a55b4ab483aa93ff27e438e8a8493db27cc38e8a7e93cf1aa41e6956c83db552c0f649d1824a24c20bfc9d102fe061c0c48f5c93a327447d0817d1ec527460c2817b208d273e4e789d102de05ec81549d1939e3d8c0b38f78939f05fc0c381731eb100461e2801903aa074401380112ad92736010802b02b5272e07089bf037e259a4e2c5971a25266e3a2899a93873d848298453209d17562cc85d50d3e53924dfc1af035a24524d8c99f0e3a270a4d6c9310e3a2542496c99f023a24b24d4c9fd0e4229a24d3c38d068d268e38d89ea93370b04a4b498783ca08724c0c63b0fc525ee8b28a831b9a3f024b9c203256d25ae39f8afa92cb2c7c5658ad10d022b4a257ce171f4d105601983a7082a09ac37884ae92b7007400980b492a7052c1ac874107b648424a7c2cb06da0c4a4a4c43d232524fe2d5843d097119de11e867689c714d420c858909c524de1d7959092570a8c97649218e4253e248dc60f1079179e11a928d053248d42f3826a840300dc02b9311040109861308267075518fe0458043003504fe31f927f0cda04fa488c06b088922ee3368641064122ae25187db0009219e2cb85c68fbf05540ab87168ea7011c6f584390c361e4a39dc66f011e120a00dc01b23e11c8e00d95848dab006caac46cf803638e235cc01b1c211ace00d952c8d27006c6ff44af803612ba233c01b08cd1a4600d86928cd7006c367462780364a42312c01b1b2d188e00d944a8c3f006c99a45f580364b3209fc01b027d0c8600d85f4805f006c017407f8bc6120a01ac3210c9600d403f45ff897e174e2c58722895726fc47243a9875212ac6458681192112ae34486831a350ea668e8c930d0a34d2190c3211e310e7600d95491d1d0c863b88f2d006a0e541ce83210cb6572a190c01b00661dd43b995490bea18f410e42c98c1a1bd4356407f8066089a03dc40f2a5d00d6757807b006a3cb401983a909560b240028f1900fe0c8445d92ab115600dc6ea43219e3a3bf437286270bfd0b2625582c90eea1dc430b849b0d5a1acc3788f1900360c8436e80330ee601fc4d48ca90d22088431082070bfe320445d86cb25564f7470044ab8066018c24d8005049637da1d4c0350751018e0318f1c87534e0c25542c980660e9c1ca826b0936105203dc03500f63c620f4c6f11c2501ee03d8f2d00661dd43b880051dc6010430582c91e42188c37183a903d21f7c2fe88bb090a218c95586b30cd6077c30a84cd15923c920f4c1e91dc50ea601980051dc6010412088ab255622ec0f487de85933b8c01980050eea1dc43788dd508be174c12086b11c26451c24282751e4a219c42f86d705920ea22e9c45f0de200cc00280410eea1dc401d88ab090a200436a86ab0dae09d430a82c91e4a0ea63a983a8895700cc110407b9dc63c74255807b0c4a18a41d4cf2907523a4a255c0351e3101ee03d81e988be375203dc033000a1b943018041049a4e9201ac2191e5a1dd41d3839d006a01ec31d93eb0de64b6a03dc07b00660e9c1ca856f073a159c3b88921053609b47578f21006600147498f1d049a09f43708c87133a07a203dc3a7073a01ec14d8eaf07460e7413c835106423a4c2e984ab1e51174e13c8e5c89570724790863300c20ca4100881704fa272c4e48ecd0e7617dc32d85d70d72335a190c033000907a632d8ecc8303) (ReplayFast.packedGroup 6 0x88200cc5b528fd00460eb801100320fdc014857b122a55241b98a0106f2278c160835301fe02fc51387f912cd00661fb80290af100462f0801903aa00ac2f981d10042038c01489d3078a0044120826d2636121424e954906f60dd403181350e62113401684ff0a8203c2016c5e10be61cc400c802b026a07440168781206a00ec82840278a861d62010c1d703a6074401089670af21d2410e837914020d4c4f180ff058202fc3fc8a26804300a41e280a701ce09d401080271cad075e1f685e903ae07b24aac0bf0ff117a61f685e90e93074c0e889d68bd306bc1fb83b307da17a40e985f303a225540f689610af20d6c10e837912ba1d244c1873f0b5a54c45ac82b1048626443cf90c293af49142bc49d383aa07449cb802893a31a0c2c291ee939b032c4e5c22b1ddd272625689c791ca47a4a8a49bfa87e36524dec3611bbd26ee0f38c96936f167c3c9466d8dfe19b438049b58e7a52cc29894f4936701bc22542fb85f6521a0eec7b7049a07724d8c105024d26b62c2871d25d6499a3c5c59d0c1e18343c549a986e21d2a4d2c4f31bd50cce19c83330229268e05486230c4e4e2a4cfc19f0c46561a4cec1170349179e1f482350532083c3b883cd0bce188c0cf938e8bcf0f343b883e9046a561c95c85e684a309447f5498f8b5a562a130c03304c117563cf85d490d704944c7403f807e21aa4cbc4571c2d262e22e8a02867f0e5c19f497d86ae56624bbc6ef2a4d1f761e587dc8e53167c39441e185da07824b9c5b52b190e9e1cc83a68e77125c39d47d9877a1f624abc35926b91f9614387e492a316b4a36494b825e38ba1c4c3b729510e061c0838885ef00cc17b493b83825402498c3db1cf11a4e1bc8e48874f0e9c349492f87ca15da20ac2d102aa4d5a1fbc93b07ed039e00c802b01ce50c41f384151261039e073892f0356255a49dc3cd127524d60588e5e81c7038c4df81d712cd12ae255922a8bdf1dc4a5140a78bde17840ea81d104d6029cab643f7926a0fdcaa4894b14020d4c2bc896706f2278c16090ef144d252e1b98578926b0fdcaa4857906e606bc2f785e90da217cc3a4899112c225dc39f86bb237915e62bc89349083151c2e443f790820fdc3b88a05005121061e3840128d20f942f785e90da6252c1e785f328361934201874906a621040de81ab1316255c4b0895d0c8e480c39f83b90e2a4d72420c92f10821af48ec494b9322506c0d5894a92830d6ca98493d86aa0b04a6a493b8d4255b2499c3cd14dd24c61f38a04925b0c2c1be492787d20d42490c58d120b0494490457b939615ec0ea81d1078e09ac014457b81c2006401380b313ce02d22bcc1bb035e249a2bac36b12e5075e48285f30bd21d1c0e981d70af20d4c1b0834d069227341c68575035e25722bac1d703a215d22bcc579035e265a2bcc579035e260a2bcc3d703761cf4a59857b11ee47b47c081af124e1c540e8897d0af204cc1b68160920b0f5c48294b31416509c52b4905835e06ec010802b11ee47b4493899702c63e04a21857912fa04cc2a1819690831cfc499457b8b161c6c2948e6a8aeb0c3c0998e908acf1d642ca9420872b47b458842558b4e1e6a06bc22b0d7a0c9a031c5e90bc2074c0e88661044100b601689d1127900b608f811d13d500a62bd806307ca0f9c01689c9134a095406b8777005217842f98731072a0fde1fb9548872b0efc0e981d122524394498827d1d161dea016c0d70eee00a403183e707ca17a42f085f30e921cc401689c706b21cfc8aa83f723b500b62f085f301ae1ddc1ca87310052018c2f983e50bd21d240e9873f23b600b41fb86f328050e5606b87770052018c1f383e50bde17a42f085f30da61d2439885ef0bc21ddc3568395133a276c34189bc872b074c39f802c84ab035c014806307ce0f941e7895512ba25844ab82c104560efc073892706ae0c7c1df825481af00a403183e707ca0f3c06b895512ba25844ab822b05820edc073892705170d5c18f8255906a095206bc02900c60f9c06b899d01ce0f941f389c9138e0b041e7892f02860d5c145884124950a2e1f283e713920d5c16083b7106e095608e82f281af035c03183e707ca0f3c12a85f30bd21d242f78021004e1b6c06f828b140e282c36580cb0e7a408a145c2c1297226cc12589b684ab27844f489ef04971b2c0658b4281af16d403183e5079e23dc06b89e10e7e1e7436589e881af018c1f283cf01ae092c12a81ab1265095642088f70b6a1cfc3ce8e790d9624ea125c06307ca092c47b85b500c60f3ca11424b8bc217cc50c86470f46488439a40d78b6a06c44dd8575141d00a638a8063071a074c0e883950052267c39089b50b3a1e3c1fb821c80531c541ca864700c60f9c1f2838d00521e4c2ce80d7049500a61ca85f300c60f942f487490cf21c5432383e707ca0e3412580290f1e167406bc5a701ae06c44ae40d7876e1c844e980d7141100a61f283e70e2a191c12583cf0bde17a43d083f72682169c0148a1513c2272415388e9076e08ac12a88f68053169c0e8873f152e23ec412856703a6271c4fc822b054e00a414545678e7e0edc1ac8b5921e2090c855424b9316283c4eb824b13e50e5603183e707ca26c41ca85670cf20f942bc892d0b6a56a4a1245678be60f942f4874907ce24144ff89410d06159a4a0c9fd132e))) (q (ReplayFast.packedGroup 6 0xdec54f47819662164c1e087810ff22bac1e193af23c60ddc57c83971572536447b91ed28861df4a4e8b248ff32ae4206922b11ca47a43fb933d23ee2be435b83e526e20dc41c78391216a428c59780bf23d60a7c56d4781953e06ac55c453987ee1fe2290c6cb28c910362068b2c884f51149218a96881b06c455c440b802e132a204c4271ac1101e20381bd038606c42c3840d081625a449485a724c6213447b88ef152e258c2048999078248ac7c0944512be1c544bf83c3291d102620381b1037a24a40e18969081a102c93188f7152e258c1b883e5078e0ffc8e687a112b203644c94407880e102451781af13191026441840714da10244a387810a42148c0a0819b06e214e2441c407110629b2204c407081229b23ebc369243910262038409149e164429887808813101c52d840914da22ec540959314f61cf4298923f0f02505c3eb48bb8b2622ec4728407120e48ac4fa4907880e4ebc29c48838b262a042c88a4f2b2629ec39e8a5b1322220c91f45398a72284245dc407117629b244bc42508e9224621295a30941211611580288fd31f0c47d8e468fbf24c442187e88a4f192c3b645198e7a225a203c51903d61f7c203858d0a4e1e023efc907108a101c204840b0b1a22443ef888114b212cc25880bf0d6e1b2c4ea83e7253a50c2483c845080e14643d18907080e16344914907920e290a491c5290f01241e4e98a74908b241c42289689177103420585ad109d225e1b1876a908b241c51485ad081a102428c8a1d0a5e22ea3f4c8f90d15101e48387e9080e27944b48409120e146450e852f12b9101e3f48407081224e42978781108a25744ba48458a321fa444b8845124524e628c87e9112e101c51c88451495225e2d6840d0816164c4b848458fd21cf42d68519081a10243d186472b2626ac38a893915ea07ac2978517112e223c42288d71286299c4c98a17114a254c4fd49438ca21d9a49cc9430a5e14c449c49438e7a16b420684090a2e49d447c8943247e25744bc4943932606ac4a649238fd214642048a4b133214bc4ae87808fd329844c289071452250c52c892313be29c2203c59113ca101c3f489ab0b221034204840b130a16d44258a59110212cc25880bf01961adc9a289d4935714644f149718f02212c29788f71b2a25c23f4c51913721fa44d549e5920e146450e8a290fd314bc3c04521881a102c2d687e90a41101e05285910a32101c4f1c781122b14bc0f544078b22101c206840b130a16d448a49438a8606ac4a14781881a102420585ad0f0127863d184a6924716d4204840b1245277e3d285c893a714d44e9490793be0f5c48381af1309277e28c81ea93b71cb447349b1808e481a4cfd36d088a17640098434920f14bc48348918b62296229cc40d081616b4a1a862c8a3314e4448899f0a32102420583d7130a16b4a5988fb0f8625e435d94950975267e28c8979136214644cc85b10a720f5c28c840d0816164c42588f7133d26c628c89930a720f5c28c94b5130a148c483c40d0812241a4c1c73d1e2e52ca483c73d296616b478b4891912206fc29c475590961d52448c519120d14e628c89b10a32260c203840d081216643d186470b8e172438a89850b421cf429185410a8e145c4bf8929112221a429c49d78e2a1dfc33c8e0e9363260c4d8899893a7164c203840d28861c6c98249b18b261464206840b136225fca2188e5109e16c44bc49b18a32103420585410e6617242d089850f4a25e4426873d132623f491f49a38f4a4f824cfd4b3130926462d8840908161aec25849838a3225a24b0d1df03a9146628c8409081616d44b087a30f3e06bc5198a2114521aec26788f911f649d43e1852112cf069c25d4521881a102439e85209247133c35d9466922b4efc246475591ee52ca28cc9150a3216d4206840b0b26213c42588e511ee3e043aa868a8a33297c53a85191b2a23ec3e18983124652542e48d9511f61f0c2d98409081612ec35d8a870f4a259a4c1c5b30812102c06184b292cf06bc51b4915922a29d448a81af0a3216d4206840b145229642c9884d11fa172426787a514e1258628c85c892bb23543eb478190961e0228cc5230a8e14644a189158b5e103420488bb8e7a226e46a85168a33150444d88691176148c2d7851911ab49d447c8d94917729842c688ba9137150429188911136154c28c858d14c1226e2a0889b0b6616bc52c489b9122148c206840b0a32298444d88bb8a46101c206811f09bd14662068409028a14623c0c8910f01080619482009053097c17b47f9846a0e3c168826d246a011401747df8816103442547d78aaa154c3c0c73d0a2d1d261ad835d06b22dea391c5990f250946ab282508e2f0ec4aca46d58b0a515454b427387d20dbc13946b384560a944144691816238da2f3c27b00ba07ea008c0110bcd19ae00889a28c7f00444cf4627802218fa312c0110fbd188e00888ba827f004409f41a1802206822fac01111a917ce00887168037004400d45e980221c8a2f0c0110da915ee0088de88af3004435943f780221a421b3c0110cd50c86008862683db004431241d78022188a0eac0110be9074e0088320805f004401741d180c21f5a073c3670f1d038e58080a7835e2aca031c59f27bd00ee0d38b4c805b00f44d8402b8b0a14ec2d289f680530f848fe40218cbe) (q (ReplayFast.packedGroup 6 0x133c9219492995b56945ef4ca98e8226b264ec73d153d30d631681471869324e66d8e471ad127061e189c095ab051c0a28c22855f0abc56a4c8b86d63a62643cc0b05622f82640c26d270a1e4a046c08d163d31fe0a381451559311e0f18e8c986b1d14a3d449988f21aec24c923e977718b45dd4bff8dfe1bec35087aa97773a0c5fd4a118b4a28425bcc41708dd2bae3398aeb09052d0e0eb89fa966337845a34b2f8dca46da541cb3928e623b443c8689150602946cc4b2d8c2e186cace4b2597ea1a2463d49398d7624e258fc3e9264d2c1e37b8c3295f310743578aeb847a0a6a56dc0d101a600ba177c2bf05dd28ee0198a3a95b3086437f4939817e2902429c6bf054e24e240fc3bd014a1a1440f4827814a11e438e8826903f214c40f94ae95a306f40d88b3a95970a9c11583df08f21afc62348538b0621ec4298bfe94d32f245e583c12a551be673981a88c3b06c459e43098f420f1c3c686a1123e09b430e830914d21be2564cb51167a2ec45a44ab98a7616ea54fc5a714a61e52544c1c1157d2a1e1f08e18950b0e642bb4a83837a2d1a540c6f717f529fe340868516cd29ee340868517ed187e3408685193907c60eb89a904e209bc11c861f03e2074a53cd355250929de1f08b3a949f1aec6014a278096289a290c3e10a4127ae1ee89ea813f0acc04f48918b3622424e6c2a713990abe52780e1055d29d61e494fa93970a9c4e5499b87ba266a4fdc3cd13f5181e11a855e8aeb0fa42ba403f8c0e00fa539c3750d6928ce819823507ce561c1e28a3283fb18bc0fe4a719bda378a4cdc1471335049e01e812683430f240d04a6f879a1a843c94a6d815a0402535c6791c3d29a6003873483db0f2c0f6878e94cf1a04a664a63a3da524a530c5830b022eea52fc2a316c929765bb949316e9296e08f8d0892570ec44954a5983ae489252bc3e10d96294c3cd4a558e7e2e32528cb230d7a2b62527ca4f19c60acc63f4a4f855a0a9465348d38d7a35e2157c2b511a60abc6434a3b846a28ea526c65f1479292e37a8226949311248e34a4780aa05a45874a45878a50e23a7c90f0e9e09b2521c59b085a13ea37cc3c50d421be410d826c94831694a464a3f8c3e09aa36cc6d90f6d28f61bd82249477083c29c8083075528e663386d518511e163c28697282528de03392948a730b4c1088538946b1c846374a3385ee09aa518c6bb16dd05d60ba908a945f15849d14a2b81d64072514c13909dd289e85d920d0f25289637091a09447089410e8613250928869338c6e943f117445946e38bb24c3236fc6df143e46a437191b2943f1b8437291aa943b067c952466da81e09ba2c2c5850b062f0a062c6ff0cda1b6a060c0c1018a2d1a50dc46108b63ea250cc5631975285e1e48dc28bc3167c2f04a158b4a11e4259427f84fe2a7408e8ae8941f0de47164a0d88e611bc3088438840318cc305820085530aa415a8b748ce719cc049c09309051d2650787491419283e3a48a0e942316a46294a0f86ca0d845bc4a0d971a0d8c6804a0ba6ca344438d8d0894132adc55784ad157d281e2998ab689c31c6c2704a059ab635bc523915894070f5c1f08cd0940344c47d28453226d27fe54b8d388aff0de40f1857e93fb1a9c39a49fb8d4248d24fcc2d10bdd27de2998c3a93eb4e7c87649f3a3c61c546a449ef952e1cfc1ac943c93db1ef42eb49eb8e7e4d2454b49e9878e4dc24c2c7e913321e8c4c2489f913e529c0b049e783c6489413787831c29279639d857c840f081c11049e397ae1aec5e249df90aa275e8f488c4924f0844493476f884a150423742e18a6a1c843b74259a4f60ebc1e9822b05c252e204fc09f0d0a09624d4c6a70d2e074a4a6c6bf29191fa64b4840d130a26a4a84840d0fd225340d68c7305662fc24eac73f1a7527461f49522929b25a44cc83c51a8626143f4896913321034a8481ad129926e639f8d54935306b40df8c3c8def169c37b494d980e0ab463947e9881a1fa40d68c748fd325a4206898513321fa41f389b90f4a42d48f18371135248844a649b9881a27444dc81ad17e2492463049d38bba42ba4a6c6b5129927464cc87e9004625a24c6c95b266d25364c689d1224d1fa64c28969133210344ea87a501b61fa44e981ad1299274e1e28f7513a5275620680db01ba1fa42fd900c93a71d2c80889d1835a22ea4dec54723e926e60d68c72933310340df899893570d6c9029426933310340d68c3c93270f042c986811c562daa4c8c35b0b99263638e871b1a49253e1e4894e8817102c4804985881a248c0d68c709183485c9b388c08fd31fa460380c518c125fe3408683196d25e63b992b8918b4c4c630489d83c64782205c8c51139101e205938c83fb101c0fe4719880e1c6208dc40702352276203889c92eb101c97745d7880e175a3dac4070f691ee620387b892e31cfc6a6496992b2258e20681ad1695232e465815a92bf19443b643838d7a1a0415692c70dd60e0c1bf91f292bb11dc2524959837210324a6cc0718c209745f847e98182030c67944dd882e13722abc6bf018a155a318c6c70f2a18c425842e38fd20b8a4a3c5a5178924e61df89d092530dd4249492383821032483c9d70ef922ee39f8c2c91071c744de47f9a4be1a2a3c0c58f1cd510362068b07035e2ae2206c40d0f021e8c2018ab90356) (ReplayFast.packedGroup 6 0x25163a58a3123b21be639e8d6e87df0ad401d83ef17822d6c5a28bb9099e23dc47d91ed104a27345b68cfb242e2f0a1f7c61507de2f5c5a786f917bd0fbe53f894516722d445a380a507dd251653f894516c22f644f183bf0b1e26524a2ca7f1b2a1be447b8bcb16ce21dc2c88aa08c2b33ec41886470f461f9c30a86af0bd61d1c06e894517ae2d3c63e8bc916ea1cf436580cb200a408c509d57b0116037a4a2ca3123b21cf46a48d3b16962b2c5e247f7968e36545e2477f97962f645a88bd308f216c41f18bbe8df30f8c6ca84b311ee298c5b244e195920f8c2708513a6be1be2270cb61179a2ec45c243efa8e6163ca0a42ef897e138215ad2dd07de00ec17782b489672514a5942ef974a2e7c1778b410b5e2eac1e08b9f0b22516c1f189bf29662e8c38a871d11ee16545bd87ed23da51cc7958b570cf253045d08479109612f4247c48f0a8213f2247c501121e5132177d369296a4b242d08ba515fe2d5c052847916820f8c3cf85990b221cf41778ba30a822e7421e851316d2335c8c4874b091e1adca2087fe891f11e437e8679091e21d494084b285df029423c8591196e0bbc43a8b7b0796518493f43ef87de4b7237cc58f28e6499c5aa43ef87de00ec15a86f907ae2bfc52f858f076a356ca5988f70fda47b43bf877d24ce19e438a8a1314a91be615a86f90075121e344848728e51be639c8a6b14be51cc47291e90fee351437c4a6ba56211e43cf9369296a16845358d111a8e15040f58cd7231610f46adc1af1695351e1eb81af16962efc5a44a6b84560a8c6ad86cb11ee23ec014927b0f86032c5a587ff03d64f5c53581008e7306bc59c46f987ae52cc5a58b710b6a1a2c8fb94d90e721adc5ca83e90406351c14d80bf073e1be26b7c73f172912ce23c843d0ffe12cc35b8e689ab7391c990896c9aab3a5ca394ac995922ce26a2c1af16721a24a3980a5090f373c47642b58076121c15a4cb78b563512479d4b311e63402243d2dd0ef2121c6aa8b9f196e2d026aac48707de0ed45b588e523d24c4c9644ce98a461db252ac1af1679121e6748b9f17562e845a083e30d7611e476e80bf01962da400885b524a223ec3e184b111f21f042c888f7109621a443b81a7079a29546ad8679246a1c8c04b8715091a355424381ea9aab113c4a1448794aa2d042da83e3090e2e940ae874b0a0a4262243c5230a822e8c5d284bf090e2efa674ca5f07de355468883cd0b220ecc9648479262616c435d83d71dba23fc05f885b002233a41ad83f51ade19e437287230e2a2c5a6b7d31311ee21dc6adc4791a6e123a6aac2750556037435e910c86230dac1884d11835e2cea674c1af167d2a860528f8c8f9f1af44ca42b5856a2e7c1f7c1af16890ad655082b525c22a8a15ac2b516ae2d0454a82b30d0a0f8c1f78ba0856b0ad43e782b5036e2a34342848b15352a8655087798ef22d3a5dfc5890ea92a865508ba108f21aec5a083e3292a3b72550c1af16720ac43e74a5f835e2d42478c8f114be2ea2478c2ab054e2d5a428c6bd0fe711e435f47cf969e2d0459c8ce9168d1de60d78ba88ebf47941cc889c864b0c944b9403b969a238401d875f177e163c3e78b9729b223dc8f69267170e173e0f1837523ca173c3bc95728f9f2d349d78b8707761c744df8bd48ebf2efc4708b63077e1a242c78d11170e1c743e7875f11ca23ac47887f723d220e43f98b9707b60d641608a2d10a11fce1df83e528720dbc1c783912146265405f82810d6e0a7c5b947cf8e3a1d7c47291e90f9e1c743af88e523d20efc344858f0fe608ac5b989950d161adc39c82728fe71a242c780a51e1500ee470803b17ba4c543d0857708060e641848bdd11c200ec5b187a108061fcc1ba8b868fe7238401d857707ca2e5c39f931516e62d342da83cf150e23dc3f9879c9427366c73388cf822e511a3ffc5ab08f2284a3f9c6cb178d1f3ea6c8b9689ef16c47238383a68e35a2177d41f097e13da130cb5905821fca0e3ced5034900ee5df803b178e11e45508bdb0d76071c5cb83dd1dba03b40748f92838f23845228d5a81cb163c340838301ca233a01dc8e11ab60f145ed8bbf038e0f9c11a903306a616445e3847900762f7434083c12926000c47588ed107221e47c68097034649bc519826b170e07641778260807740cc1a98bdb0b621aec6aa88f911f6210c3e184b7017e38c400881f5172e1cfc01d832e838f23846ad8bbf178e11e40e346bf81963b720e3cbdb16e62f1c1e280dd0b620f8435f80e107da1e6c76e88fb01961f0c0e384b10ffe2f543e7873d087a0004a1c874b1fbd35a639f83591a120b04a454d5b97b62efc5b186850b2202945e38f8d10ea47a46aac6bb11462f52565c5b3159535361b790b49a931cf45b04d3b8e7a2dc2062c54d1aca031269cc73d17b1031632f80c49a4b165427e4b1f84522c7a66bccd726d9344eaa18fe90e011d5625f87549a234ebc5cb894529b134261dc8b589a0314a49da4cfb8f4651a2436c86d0aa6233a15ac2b1056a2a32679c3cd0d4e183c3c94ceda2ce467422e8fc299cf0c5407f4cd79222335a4fcc23507d227e2257cfab1c3612ba66dcba3024a2dea66bc64127060a72669c4750c7611ba668ccd116d20aa45474cd185560ab454a4ccb813a02945464a318d7a28c265dcb3f024a4ebc59e4cb79742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e2163c1af183a1f74635836d2b1207ac83785350832152489742c585b20a161b982032526087432d93e903e5071e0e381cf835e30220e3c03b011a0b1424581c7191e326c2c883d306b60de465e84790b621b2c64d873f19821d2c3aa915722a232fc3789256838f0b1424581c706b60a8c052822b07661644495885510ae0a1419387ed24f6073c16386c90d86069464f82530d0e00f43da880103bd071e68183cb014a08ac15183b30b220f4c27b83531a9e391c47b87ed24f6071c3d944f7925621548f48e471a9d071e15f81c689170b142458c9b06aa0b041d783d3050a215497684f71979122e162848a8a270c840cb448b875e0d84495885523d2391ca1542c580760b140d783d3183a1f746358c6308f216c45df8c70858b21bc2c883d3054608ac05287d904b2215c495425985460ecc3f682590349023604681208237046c2eb8719058a0bc2046c48b187e02342458d8d1b160f04340858f1d662652245c08d035e31dc63c858f14ce2974472409f86f215fc0948a74811b122c01d808d013e30fc49e8d3d0f5e1cfc34588f9108649d42898d84813f122c61f848b1b1633841f088511aed023661f8a6b19c2164404f8d8b194a1a143d7808d1a7a1cfc34588f710ee25ba046c0030ee20fa41b98203275a4a4c10e861315f2400cabd8045005e07cc804808c94d730fc6528d8b0d0a16d404f83bd103513461eb94fe8917122c4b483cd07ae1ebc0d785910766318c23c93130b621aeca3288f7017e1fb443b884b01ee025c24681a51f1a134433c950b18d5122e4b481af17e60ac4342848b18c529a635e85b514c752540144a5da3d24c4c63142838e7e342416082830655296635e82ab224925564aa80fe94ab0ee49e14a1387725074390931e93c709c407b839f046e264e9438346930f5074a5b886a92df3e346bb451392a63b9c289493d84064eb43038373127925a60d78c76929b447c1f9914e928b0d6c66a493d81a603444c3802e8fef1fdc936941c924b0f34640490b911e544a2bfc2350afd1fde09287f691bf16cc065894c91330d8438b45cd86c21732440c7b9121520a646f8827825204bc01747f78e4224f22bfc57f14b11a3e1cc839706f2396a289cd7f114a343215ac129005d027e0528ca4807700ec15a80c5013d0fbe1dd899481b70d64a58409f8d1e027c4b487a510520fbc4d1949f07ca036c41343ef9052027c1f789690f4a1fdca1883c30a260f8c5988b389053027c4b487a515162a6c41489a3293e0f94547824b152520a654583e307de25a42598a8c87df027c3d283ef0b2a1a6498a83c715fe036c05c8ccb0fee103454d9401151e1cf43658fe7027e3f92413c0c10e961cf481240c181822dbc0618b3a87df0fbc34746158b5a1cf44b7927728890fbe04f83ef12d242d41a986150a52185439e953c8fff0f8c53b43ef813e1a6498a8aff0fae18543fb83ef08191fde0d68b3b168e1acc59c43ef95162a6c54783e301cb11e436587f6813f1a3c0ea83ef0d321fa43ff80e5104e0f044c9949311ca23b48f4881d0c5a2e4c2d6873d0f321e541c386b7013e51d45ae482793262dba3ffc73d292623946cf8a9a8fe71c741dd89be8eff16b439e8caf12dd1afe2d588988d332a940d68b5087df0fbc347ca99035a2d1230acb49035a2a721f7c1d50f461854a4f80dd124a25120ead34d1545031615a83ef00761e9420183530b92148c06281d5177a2d145e1873d0a23365447b88f923da1f043b6864b15c61c020eac03b056a0fbc3d281d51346527c1e783e50e961a3c2888b4a8d1f1d2c2888b71178a11e436586be8a231cf48e241d580760ad41f780c50f4a17240ea854103d614445a38b4b087a1cf48e287fd2315144601d83ef056a1e9406281d50b9215040f583e309c250c466b83c30a2235343a583fd0a262f2a288cb6117b22f144138b8489c3138407f41d58f4a19340ea44e1942604020eac4e117162f645b387f317a5031698a8c8907ca03145de877f1689031664483e5079e1f5c57f9315018a2d1c5a58b3b16722cfc2c883bd08f21b2c115851112a22d247278b3c818b32241f2874b0fae20c434c868f0c8e2bfc98a87a50b92031472781d50a821c940f586570dfe1adc31187ff08f20ff45b88b61170a2e540658a87110212da1fec73d07f91ffe5e28b5d16de2e045c983bd04562542062d3150c9a03123fbc5890a231cf4a1b44bb8a2212ea3f9c86b296e507a247c5990f46171a1f7c2b50076123c1f747d78b5a16c45e2477f97722db41258b90891f278c3bf8bc117ae2d3c5ef8bc90b5a0f8c2c784790782516ca5989bf17a223dc38a871d0b2a1fb48f6884b17123cac25e86792982123a3bfc9e3078a1fcc1f39033046a1dfc5de8b4517722f0c35d83c10b2626544df86790e3a49bc1368b7f10521f5c0ae874b1dfe2e423bfc77f16a22d1c5a594930e7a367c472477f8efe1fdc5ec477f8efe1fde1e086810b1e2dac4ca88e50d7647a43fb477f87c616d46568d3917961dfc8fb946508f2164447b88fb017e212c3e193450ffe12c485b8bb70a0a15048d247f38fe62ef45a28bb916da2f0c12583c10b262e444df93af0e3a2dfa3f9c7f316a22d1c59d83c10b6254aa3f9ca310b6a0f8c8fb88f723da29743f98a6893c733ec3d18c8901ba0f944a28bd7169e2f245ba824b1731) (ReplayFast.packedGroup 6 0x35fc61f85b50466361212cc1af050a30220acc1650052056408d8d7f1ada1c84a0f81250fde222c27195891ac508ce2c6898710d612fc04b888712ba213a105c2331afe040404b820b283908ce0d78c6b0b1a0d84495885725f20962105c7eb23d2391c6bb411b823604820acc1cf19c1050e03d814300522384ac983c70f4205642ce878f0e2a129401d83b705820f74a18854904560a2a0acd593078e1e8425283dd00760edc1ab82c128621cfc2a4822b063e08cc41a8a5518d5050e01488e12b2600ec27b8029125e2382050c5f305e900a6014820b1aae05640a180a11b160ddc8f2839718ee1cfc33f868b1b6e23e493a8ee71b79050e0148bdb02b200a40508d8b06ea082c6ab93a719fa0d7439f8c770d16050c47c88fd10861fec1978973050e09ec2ba4159814200a46c58323198e34c41db83c71a8650e467e8d5702b231da191c0291a622f6c0508d8b078e50e46ab826192fa36f2119c2c1046624c2105c0a100520b0c6c5402986460f1c0148d4300520c8c1e3837b28720fec1cb820b0cfe09846428bf3193632fc8f588f924ea3b9c6604261878e0dec1fd83970cfe50e41308c0919aa33dc39f868b11f249d47738cf884c350e4153822b14d230bc76188fb104a52544e5420b86460f1c014837b07f60f3ca1c80dd01ae082c13082a7199a302466a82df058243bc67c420ba1da0b7c1058c8f06b2326a16fcccd06b23352130cc8f190a2fcc64d85b5070647aa105c22b14d2082c60e402984c20c8c9d3807b064609848f283cf06ea0b7c2bf8b4d16e62e5c2da91eb054e08ac35e83bd0e7e00a447d88250b670a243f285748aff13dc1ae873f0a920a9c35e857593ea43c227bc1ab185d0b7e19193af04c301ec19182df078e47341a983e70ee212941db943909ee06ac6318c2f0aea04742d888af0e7e49545ac88f7249e08a441b82611d764fdc820457598c630bc2d888af05820f7439f8b5911f208a44218e0a89ef2d345cb82c121de2f5216fc32305be2d8c64780d70586326c16083571e6a330216fc4f701ba035c16f8ccd1a060a9c39f874b22450b7e16f80d70e963ab4a2b91230f2a0a9c47c8cf919aa210c4cd42df96e62e5c16f8bc683db0d5c0f642df84560b7a252c4a5170d15260d58c088a4f16d45ac44f785860c8a252c1ab1839119e0d58c5886ab255c3cc432386aa119c19180a11d6630fc8fb88fd0ff60de407f80bf01a2034c4148972891708ac1538029017e34dc40d4467814230fc6868eb308ce34f49d982c121de3612233c0a11b0a028461f91f711fa1fec47b88690f5e16d41f183551a1a0c8c4358d7f04060dcc949821d0f1607cc022813101ee345c0ca43d98a5e50ba1c0c373033613d40ca4355814235dc06e8ce1194a0a9c35d87af22490c8e05095c5174d0b7e2d88d0885b714c40e342c78a8a383a161c3c72871082e6178a8707b107b61b18d0281af1af49fd40c9a8de23ea050c96901420fb420840a1837606bc15883b307ae0284631925111fe216c70e83f4814306bc1eb80a107da02342cf82b107660fa4631925111fe216c1fa835311323074064925524a61ebc1e5813f24fe119c95b40c9835e02845a683d707da023463186bb24a223ec46888ff10b6226460e88f724f60f2c1f687710f5e07b47a48b1e8143082c1d980dd058e02844a283cb0d7a035c46683ed011a167c15887af24fe19e437540a187ae0ecc07094d301ae206405085b10645028635e822b05620ecc474802911f6209414481cb00ba02843f28d0281430ac411586bd00520ecc1aa8d4f0192104c16182db05be0e0416e80a11102122a163c2b12a3a21548f482c701af47a415880d72626353a246c0d710aa2642105c3d3035e0fb40468c090d7a08ac2468c1d14ba206446681ed86da0f2c2cf82b107da1ebc93f86790d2a1ba496b81ed0c960764105448d98120ecc52e88550b99122e7ee8f83100a3d9a1e9c3ed11c10f462a284251ac10e76435888d14a90c9e297895e85eb128c252842f090200ba178c5af0b6636b2163d31319e90b163508c1d06da22740f18a17057f0a8411b88268473124c11c8727073908be77387912a6505360a6811b011a1a840d782bf045d090e41b82430f650afe2ce8a6f0e2a133416c93b30d4216441d78241185e3024160873f285220d443a88d705e25354492876b0ed2068c114891d16b2156c246422f85b24ecc6f983af1d5a515c4b688f711f223fc3f688371086216c11783f51aa235a467b4243845224920a6c08d023606bc0a6422f824a1c84a0e944905e9071e39e943d1d05053601d837318120d842c8803b07ae31c40e3873d1d06167447c8a6f0f821c543b585230a5e066c0ce8c4d02ae05320e3cc71120a31aa0a6c2bd1ac1046e437803b038e0b1408d81af183a387401d80a5076230bc2c8814c845b52144b6414d879622dc75683790e963fbc638862d11ee23e43f688430f8206940a68117057e06549009550829b0f441969537028207d40cd82250a46149a08dc86f05b24ecc0d780a50b2230bc4c48c710e7e0b041d785ad126e18b40918d0911ee23e40a0814d045a08bc12187ed106e210c3e09477034a54dc38f81170236065c3148ce8858b00ec04681c7058a0b1c1a983e9035e30741e582cb04064eb42ba92930cce1a4c10e865702ae00bc3a380830476)) (q (ReplayFast.packedGroup 6 0x2fea38fc5870ded1c660d881c317f91bc62968c068dd30ac45a946c987961012363d48129251b0e6488d1b28e634d2360c5a30b0e14b45298e8285af1c4416b45d7902e175a027c161009e13c4ab346a18d96234a34ac73d13a91a3e2f981008b9b0a9c2e646878b4e16ea33bc47924c61414258466b8b36389c2128e230ae6233c28046298b4a2ae22f0c52d193917362d386bd0d0a39822bfc0b10d4655ac49a454983c624d227bc73d137113a62d1894689c747b4483440b8cca102a12dc1a505ce096a26ec2032836350c1c8837b07ce2934511829a87eb164c1db80a507ea51cc47288ef063e1f14a8844a58e3a1dac46b88d9111e47b48fd447f87be52b2233c625064617ca1fac689014a3d04a3943838d821b1c4ba438182aa4f8a142c425259e11fc251914711210a0e1068fc084f70e3c9594261802e004c0b142239f4605ec824420d943633b20f6c067256a054a09bcfc32a8e11547da411b809610d2062c06f02b5023600a9298805300a4a44811b018a1934062811b005202340b283cd03c60dd44f3889f015a07b4166813683db0dd472d839923c904de09b92570e5a279c45a81d7059e26a410694e882871dc400888b101a618fa08dc08d02ca129408d80c5028600a498a808d03da13dc23382c107ba1cfc13087df18c64944a3188f9017e210ca648e308287031404681650236050c25287a100521e3448f808d02ca088c09c81ed011a00a408e84f70e7e0a148264143823602340a18d19199a340c69883e10e7e1af4761835d11f2210c06e8d1f28c61d2c696912304f639c20a1c11b011a07b4046811b1d5a050c66a897d19f1050ea2b83e10f3223dc47c88fb0fda210c3e181431aa636946d685fb050652320a1c11d077225f46a58d4f1aae1644a3181a5017e34da08dc029018a0f34a1c40c59ca202360149489011a0314a5e8029011a03140a1811a85bf53f40d2423983360c2c0cb41438d4222741bc823909d1046e014808d0d42046c49981d9046e4ecc0a1859d0702343469e8c3f0e7e0ee41ee82c105be1a2a1c0c08d005229bc38a81af185e318c60e85b1075e1cfca3b925f12d9050e014811b011a08dc4fd8097028606bc60e8c2f0fee31aa11bc01101a62d0c31f89f8829b19ac080411b829a08dc04b811b2766280c014808d0d4216d40d78d7719c2343469e81430d960b041dc873f0b3a1e7416fc24311ed08de0a68029011a1a841e682710452046c50185b5035e35dc6708d0d1a7a1cfc36583b92865053661f814d18b1046e062802906e6046c2da8237012e055c0908195035e045c6bb8ce11a1a11e406586cb077216440d294c70fd5055e0ab82de846f03141b98029011a1a841e68271073208dc07b815313c50d5e0aa920e85bf05540eb414d829a3072162c59d0e4a29ba08dc11b187d023604694890051023604680c5283600a404680c5058a1a3c8f142c580520f3404680c50202350c1c0809700520f349b8837b24760f3c06e82c518ee36c467e8d571a6216d43658e4706b223e487688431ad10b1606b82c50e7e1e5c47c88fb10861f0c16f8c5918c6307460485b1291a0d6414142df81ae1cfc3cb88fb0f8623e442185b506ae33c46668cf505be0b04a4681a706590d5e2da80d70e7e1e5c47c884306ae34644288d1e858b30bc16291f6870300a41e682691a8602a41bd821d250e03fa1abc73f06130d646b48574858b23e43e088f70fda340c6a583b9283a16446a881a50b3a045c3c9819d0e2a148c2a28ead128607aa046c02926960232143c7a108060a165428308828734f46bf93b3050e343208dc0c507da02340148c59029a0b12014c14300520f2c08d8f030e2a1a7c92b959306ae329465f83d70b1a0a14660435782860f2c08d80291e061c5434f92572b260d5c61f8d7f07c616341428d84864b0f8c11586cb01961ecc192828c86af00a408d814307963c0c393872b0d3e06bc631828b18120d9c33b86fb0cae1782145c5b104560a8c3658a62850b16b429484bf29661d5447b847710d21374aab41598f42484a08dc0290236050c3d0864c8237046c0ac8d3d187e1cfc1ed85b50f3223f43fd8d85292a54ca0acc11b187e571406281430fba35fc1f185b51b0a35b47038bbe8237046c4704143828600a4a5e8411028600a4a5e8159183a05640d78d0c82b3050c01494bd02b108b62788a2e82b305641168c3f276634f46c282c112a908b60a181590052046c9d9869f076e08b40d78c2f0e7e318c2d88b59048a1d2c8db422d9bf60fd442a91e9035e30bc39f822c82b305641458ce102860a1401442f5aaf602ec1908e44839f03446d14159851605641ab80290d3e16740a182f5039d0d5e0a1811b82ca046a17ac37304064eb4949821d0142196c00981f2851700a40ac83e104ea050c1458361187e0d5c1b082f48517050c014815907c209d41458c3f05ea0d5e34f859d06e603fc080808b0c4a0e043c99287065f0e3c4d3432385a204aca5d42f58b6a35b46bb86cb05ea1e7439e8d8485eb11e436580cb0b6a513a145c92b10aa47a472381af18c505660a18029297a0562143c2c11425056614383b702b24ecc1458d7f187e34f4390812505821cfc3fc82f2851705640d78c2f18d64be43fb415982b20a1e6868259835e3072105c3d7124105661058143005205642cf869f04b2) (q (ReplayFast.packedGroup 6 0x55ea3b2c233078e50e42c385808b9b04c440291dd0f2516062d3890d150114ce4a28232858f04a411981251162161c60f89450e56275415386bd07c223ec2e688d1182a0b1c291853b0dda07ac3258896858f275447e887b0ec90496163812503622fba092c1b1058e04a45f187210a6616041dc8125116a1f9444694cb11dd1f960948be304660f1c9b889ef17c90b1e16387e5036222423f2c7e5058e1fa409488e90a4a278a4fdc7ef149d1f960e081b104660f1c2c082c7140e350c3f28aa893eb564c3d08b2d0861278e0d88a88903706c440d48e9836223660e08aaa903f040440cc0ff0eff20640ce42c78362556c1634765934e305a26fc0ff0c4e0402163c4df058e04a43bf81b10eca168c6348bb118e91d962c184910eca31ba3bfc1b11836168c2488c2089bf08cca5e81b104660f1c163812909be1dfc639881f1a86301a3bfc2330efe31b440f8d4318091dfe2d185830ec9137e60f881f1a861caa16fc8e918b90b1e119812909be278c16382df0efe06c4634477f8b0e06c46378a211286239461591e91d06137460242df8362169c46c886b10d222a4a9042c78b0e0ef416f82c70362306216fc1b118350b1e0d88c21058e23ac477888b0f8a0bbc0d18427181e0dc416f81410efd278e26f88b10465236663a86f11621137e11994bd0362137a3b5c3591c79137e4f18233078e161c9b884df18da31a46158741128e317a26fc2330e42137c4f78c2c89bf1c841e3839d097e21ac61388690b3e1cf426f88d90ed62c645dd49e3825206c42c38c1f18361cf44a38c1689171af42454525824a14924cbcd951b1125860948be317ee00ac5f648e98daa309a3c5c545032d0b1ea228c20846735744b080bf0386161c0948991036208cc94785b90822029427782c70a422ff406880d30f1607ac2a281010176011c6b0478b8c52229c9408a15087a1f62163c9970fda22a44fb89a68467169c09481b109de08cc16389050f1606c40e18bfd025212ac4c8478b920a35744c8871906461b5448e42c784661e2c6ae81b10b0e070c16381eb0a761bdc52b8c2313c62ff2119cd5d036204a44c888e904662414a3e88ef0f8a2492119c78b025208ca492d2f9132d08ce0d888e91322167c34f82330fb11e2e0d884ef124216e4208858712c202fc35d878b251e02943428a4126a23e323c5cd5d12c206c40e180bf0b7210442d3892109de1aec3c58bfd01a6034409489910b0e249461189eba75a1c623c5c78b1089279e0cd81950a8a04f24f1c7190647055419149d5983e036439549c18a4213ba492c9690dee050429185131249258607f8d5c858f15142128cd30b361a7c4b082c6937314ec52b49a9988a284462e80b78a7602da4d3c5a50b75266e54b925f28ed265ea0e88e89323070c0d88c1090c304f40cf8860931306c460b497f8c8a1f8a4bad077220e142c87e496f84560fd24b4c359058227aa33bc5a30ced257e1ca8e8292bb161c3ef4395872a23da4abca510d961aec56f47658eca507a4a1c52d1285255675488e4928f1aec54f4945878e350a4a1c3591951137e09288f70fda21a4931941d09be11dc49ac09729c517fea8188e48a4b14942ff46f191de1f1497c941c873b0b041ac839c8253161c09488d32a8904a60d888d3025213b437887df09dd24c608b88f2882b168c5298414923b070c61148e9838630ea277c1c3187110560e1957c8253105448e88e90e3204a442c441586f223a448e809512620b2c1f48ecf104e1c641c08155082a13bcab749318362234c29181c3125d24761bc891c925f1bdc6114925838627da48ec8e9110e2472490c1c3188124764748261025e0404483c0bb01a203fa130c19502020984abd9201017524160e18c4291d33574469c2d9274e1b02467d243288522d60e08aa6916316e444fc7a7283522460e08ab6911f1c6c4df485387ce0da442989c0911b2fdca218bee910f0de41658203275a3b3ca87802f01a23282440cd890296350243bc67900060cc243accc312fe3312437d4431875215e272833090a748743d548358f424b4a3eec52d0fb912065a485251695025611d80d1090202ac04a471981fe040406985f28da3477c3684601a616547a0fec60103f908161f3875080e7081403944af9f5612bc70d89971be1152e95087e286071d2c39e85b90a960c0c8e746418cb219740e9429d8d8a0a7414c925524a619041d3424f846a0f2412746c182b21b04395453d96822d244e48b5081830304a0041598fb20f0c29e93af0cfe0ddc0ac91e3072e06c463a8c2d0782109c54b871918d119fe0d887dc8a7b1f6439581b118e614f462b85830fba0ddc8f183970b4e036447b88fd23da21eca4985bb18ea19fcaad453d98e6248c0de8b4b0a7a02c48f18399244914f65f888350b0e14f4428c5a7121920d663a885318c114f6aad853d0a761cb45a58e03189520a632f84729037070455e48198c4e066a40bc1bd16a11fe63ef8c648fef06f45a747ef8d961af463247e5956a1f7e2d38a56864b391c47b88fb11fa20943fd83248a6714cc5f747dd837a2d2a3e7c683077e1f3a3ecc1c3036230f23c8c1bd17491e3608b91488f171e2c15582a317e91e2e62082a717cd1cae37881b117f11c6647b813323da541418946f195a21bc438c472783621c7e0e08aa88de306c4378871f27b2) (ReplayFast.packedGroup 6 0x4c545a88b45150602ac0de931516a22d2c26e85b920660d4c3ee8c250e3a1bdc59e8853167d08de055954482b3056411b80ab037a08cc2c38b4516722cec3ff822b07ea2d442bb87dd07ca1bdcac0423782b2247c05581bd0466161c0de84e9046e0a1c5e284ab17b10a1e29683e1037a13a42dd88a723d2295c9908798846f06f45bb831716e105660558587037a070c5cf87910b4e2da45d086cb14ae0564723423384662cf2103d1ed0fda0f0479581a50cf2025c9c042058fde27ec60541e78b0e1b1a0acc8f711f61f0c33b40ab836202aa0a1c3e9046a0c8c0ac8204817b009438f40b7835e343a055c02b017a008c01580bd0156070c6088143188602dc49e8c230782109caaa8c3a828700ac05e80ab038630442c385b90286244c4fb892e8157070c0558c43245623bc3e28925038602ac62186d5184648ac477887b064602f438c8c37187213b42d240ab838600ac05e858703ce30ec4fb872113de247411b8c410d0e21fc05541e7805602f40e183cd077202dc2dc85450b3a079c3d7927f0f1e19e434b8715000615e42d3825518460d6458b899b0c9607641034255846a0fa400885ef01a2034c190833483cf24cc16281e70cbe0d9c5ff420581f60a6410781d682b3034c2a2832315b610ac6b040bd8362081405e872b07c2169c2c387ef04aa23f443d85bb0a5a056460d42058362169c20a802b050e565c05e858701ba08141f087ef04aa23e442183e10e9630b445d8d69224508165fd837b040910560158287082a0f3c91d441580560a1c1dc8587296623dc3f680ff0202025c0548415034913be0a08512882b045c0a9837b03290a1e0d887d9017a161c29681c318821cf44a384ee817b06c401580bd016e03fc08080a9250e293205ec2870b0e02f4395899102b214b474188f723da1e1418d8414817b00ac08080b1017a03fa143c02b050e03fca4480bf0a361cac4e0928e8a3700ac080948901fe0a1c05ec0bf005602a404b81c3016e14840a9851b0fd61fc43f691e9250221e44548c93017a27fa290c097038600ac0ab851b0fd61fc43f691e9250221e44548c930e5202f62d28a15017a148c21d8b788a370ee42c3941d034a148408b878a816f07ac28d80b7004600aa05bc5a70a3602dc2c3853b0d821bdc2dd88a923da1d943c2c02b038606c44828c23245621bc7c0899102661c544a747658b0e169c2dd88a725021bdc05b80ab8eee00ac0e181b10156308c008893918711b060d889208b03167427e8a2709f1146e28d80b70056565c0d8853b0b0e16043fc8c0a8a3702dc29d8587038606c4620885117f902de0f5802b006a161c0e181b10eca02dca44851b2b2e2ed460786c11829146e4c8853b034224ba05bc02b0f0a06c42c3851b0362070c62185a7016d1d9601587df291206c429d872b00561d94acb895d18a61b0461447df8f0a06c401585870eca146eacb851a8f0b00ac0d881c30b0e1e1498a82370a7624ba3c2c02b050e1d962d381b10386161c61c89b917f91ca666e8e831ae9148666f8d730a4235aa289c5450a251c7e1bc882714e91b062c186c083430db40d046c18a761bda102c969040a1bda334c6e1222518c61da94d6810f14a4043459b83621fda050c59b01410f662d583d885df162c17746298b5a30d22e6c6dd19a114e610785388b53206c97a45a58b06269a039c0d300e516162d68cb0841b148c106424f815a093a2aaca61007514ce1e3883485e316a417844e1833e27e226ec58500750b1e3958ccc84670b64360415985b205620a8c11305ad04963b88784820f16c431840e78ee6039a055c5b9024206c40e18c432b1e00ae055810704660494163802b03d602ac0d88960820f06c445a402b836208cc1e3802b015604a40b28be30b0e22d45f58bed08f21694299855509c22fd435d84dd11f223ec47e88430f8612c41618be505820d644b4873f07ba0cac31a8151020e213226ec8af1c8e13722aac0ab0466161c29d86f705862f92299c0ab17da08cc2c3852d134e229c8f4852d17da16942998a5717ea4c545f045338cd22fb226ecbe523f22f82015c0ab036204a41198125116a13745f48be30b0e2fb4015862917ee229c8f482c3152e2f92270d31509c1137607f82df8a8a1094144c46f130211d2142c545050a0dec40c425184a20012055c1b1015508160a08e32815704940558545040a08cc094837b0cbe089c3ed8474815702ac16f81290156236429d82890b0e2a2493388ef10f61a1a248c6b70722548a16fc1c1156102ae119812501560b1e2a280ff02020dec3bf40ab84660a242c38205025207ac29d80ab0b4e155416f84dd0a6626a42488c66815708cc1bd81250b0e04a407f810101560b1c28d83e526e21374312838f13250b7e2d3853b05be124458345558b4e30842488c148a6714ec01587df1819146e51c853b00562c1a163c9890a761f7c39586f70e320c8c6074289846652f4102c233024a14cc16385b90b4e0dec14482050e3d0a2640d822b01b21af41f088f911f649d441288d1054e0a2474481eb0a8a066c0a08969124614b439e898f0a36427c2aa87de8a6708cc45882c704660f1c29985cd1816169c1158d09287230c22e6c533024a167411983c702520deca1c87290eca148c2e6819c8e53089c10e863d252e007c009806d00d2279c07b86610e52)))) (q (q (ReplayFast.packedGroup 6 0x30545f183b38d22219a072c01101ca050c015832706af06bc638432780560f5c9bc81af18f1050e015825881cb00440728143046d073e2d6847f0d96032c25d41438aaa0ecc1eb94b311ee47b43f694890286150c2ca80270ad605342c9877d0e2a530427e414d835e30820a1c143139206bc60c414387ae16b420a40e5802203942cd83d726f206bc5fb40e581ca050c19385430eb216841eb81af18ea318491588e523d2509c3cd8e47185a1adc603823507d24a3414d81cf01a614e40a64327835e31d463486f12455050e12a8543064e522412a83d7296623dc2d69379035e319c62e84790b22212c1ab814303d6335c297843d22fd0d5e1eb94b311f2210c39e874b1866536c28391a4864f0f5ca5988f9108624dc2d69379035e30346b48357186509562d6808707ae4de40d78c6e81cb161c2d680872a36160a008c53b0a5a095411b802b064e00a4072854307ae1cf4a5988f711f61f0c25e801100561d2c2d68029135e06bc60b8c150d76164423c884b096214148d244bd81ba12f40d78c16897b12f435d82ab221903960728237835e306a072c0e5046e0f5c0d78c170b5a30645d78c1481cb039425ec1af17f103962d683d7035e305c60c80e529123052193c1af183d0a2629181c6802300ac01485430021095614482550b0e06bc01580290a8626bc2d2425580560d8401482890a8626bc1eb873d0b5a24dca5988f911f61f043e184bd05560c9c0f587330b9203fc080856b0ae202fc0568255035e160212ac02b0052150c2cc8adb04aa04ac3a584fd0e2a1e0c59787688b030814601948d180112f601580290a8626bc40a81af0979004600880d30c7e095225ec02b07ae52cc47c884311ee16b439e83610052150c4d783cd18ca164423c884b097a168c2c08c4f0e6603fc2b880d301a20954289885d186116062d6873d089a14bc2c0871516f9168e1eb94b311f2210c49b85ad181635a4618835786e60d5c8ff82e183ae0402144c02b00520a242c382e10b46151c4d781af0b4b0f5c6308c57292a518a170c28905c1168e0d78c4a85c3161c0d7865106c231a4462943b05c1167663488bb18c21f542d88cb28b0f06bc639428980560d841eb83cd0052166439e85ad2966021c47c87c10b060c9c0f58547135e03fc08087530511160e0d78c6c8a5b155429d85830a5a00ac01485990a861d642e4856b0ada16242c3859b835e2fc22c4c4251c4e1e0c27c458787ae52cc47c87c10e7a0d840d781eb064e2fd22c1c52d005600a42a185990b8615ac07f810101160bd2296c1af17e216b4296453b805600a457f9369296a16842a1853a8af31a7c0318a2f136238da29dc53b0aab06bc5f1453b835e14b65f8808717dd0a1e1438c42836f282c57881b70a4b149460c871b1841149638e8a348a433e64074900e88931484524844922961d748e945218e2a22b422491c90ec6453224cc685186d0a0e92888ff10b61c5a106c283041a4634676448181ea03b47ab442797c612cc60a44159a4634745d78d2a881f305460c8c1307ae10642c488f2872b4e740404287986e30e46f08be6846714a45be41e78e7a0f8c5be40d98f6203620e1c52926060bba0e0ce970ef906f61ac94288363163c3f9415980563ab2094c52905dd036601594f7161102ae6bb802b8056036405581e70cfd036601581b1037a056405581c102522cf41f380d90b721d4436a836f0a410706015954482b300ac0de823302b203641ca8b7082b300ac0de823301b206c44af8b3a81575574015c02b0a5a149401583c526e20704055840d01b20f040d88727155a2eec4af842711ee23a455b91ed06ee478c0998e351f010366143955d02b203640f381bd0386564c5ec41c3850e06f4aae80d903ce070a06cc28701b255742c385b911c210541f38129078e169c1fd849906a60ee4a1c848107ba0b0454b873f16b223e41148843065607d414d86b70bc219fa06cc287037a08ccaae81b10b72238420a8b3b0b360f1c06c88f70a76103c54394392b0114ee0de85b911c208cc1dc81590162239c35482c327021c54acf848106a607644cd428780560a1c296c0230a490a1e29280ab13c61c9ca5e81c10156206c35e82868a4b02ac6ae4287881a161c2f0412982b20a1c09444dd8d421372290c0ab167d146e058926e89db31b49898c5e89d348cc2114211846a0fa44bc8367046a0fa44bc925d042228ec1fb826c89bb338c35d8cdc872b0e547238bc4895723f4a59413b821a04ea24cc1bd0c39124631e834c890306c4ac044158362205a1a5c38f06950cd666d8317823a296a181c55d09610b1635493aa846f02c435483cd2469079e0de80ab03ce08dc469861c850f02c45194233836208ca0f3c0ab046e161c0f3828707ce168c2968b1112861fcc39e89ad11ca2cfc1a991e9239a12443ca428783ce2c4447291e91d062c4447587c111ca47a438e852d05b2168c0558d3b184a1e543b383530d6e192c37d94cf0201079e11b81592b2602ac0d88b5082b306c405581bd02b215545a28b4b0902168c0f38b4f0b76229c45491e9250212645a341e7815606f40ac8b4b046e0a1c5a482330a4a2d442bb87a107ca0c0a0acc0ab02b208dc0de8b4b0b462d3c5a282c516a21f740f342c5837a2d142c183c70fba1bdca1c8b3e8387070c5d2415982b208dc143c0ab037a) (q (ReplayFast.packedGroup 6 0x45c6828f2b034a092c33c8097246a333a0d8c1ad15dd039638a8d350e3634a4697873d01ca23948f4868b183d03960158d31192234d41df86c30b263cac33c80e5199e025460f81ab17121c6400f81b081cb00ac6988d2f0b2a3a0c47b87ed183e06ac5c4854301c906c62ca854306420e5205ad53924110146239827b08e100760289475003a0f4405a81cf04de086c1f48203071e53aa06ccaf101b102d60289475003a0f441e28235244a040494986b7016a1fa206cc27f20d9007610183e900a2561c11a947501b20d9c4bc801d04ce1bbc110401d87d20144ac3823528ea03641b38979078a1744912860704de06c400e802501a206cc13282d30fc611ca169c7e30e0211c43d5827b8a824f6a132c607036251d41f4805101b20d9c0689587046a25e41e2826506e64894012826f03ca04d400e81b304064fac48781eb095e571c13d87070e1a238c2a6427b82b609ea132c1b1004a007430383e928ea014406c8367040608d4912958712f20f1413780d1044a06ce169820307d2086c379865f08da4d5c9f5815b03661f4c0f541b38fd24b7c0f581b32b922bc20d9d13f15ce10f48c341b180a209bca3a80d906ce0b4c30382030362086c9ab8101245906c610182250056014413781e507d2561c11a947501b20d9c4bc83c50ba2074c36692250c0e19cc101837300761c043d58101245a4c2c13d8135139e16fc2de857a81b31a74a4d40b5805600ec05a80d915c206d455540d981b206d41af8ab3157e14c438e873d0f0103665578b0d03622c0205ac02b007607140d992e11886304461b85ff282101460159475040602d41e283c904ca088410e95b106e600ec1fa80d9015a42c422687a924aa4cc40288737216e09ea028c8e10b922284831817b1f663e140288fe081b300ac3039475016a0f141e482650406088410e95b107ea03641b983f681b3036499d8043008e0dcc92986610f52105419a8a0b0d6a41b220ac54109fe495439843f5816a099410182210cb6181c1fa898c881f00ac1fbc1bb00750fd6a3a80b504ca181c10180ad04421bcc32f93eb086a0f6675281ea842306ec0d440b58c0e022ca3a823507d20f64108826d137601141b380b528be2b6a108c6790d3a000c10843d9a8ea181c101823507d20f64069863f03ae0b441d59253117e37b21ecc95b28ba4cec2fa81e5117e183411043d1846a526491a43af9886093e0d481ad161906a60d48d8884670054009824f01bd06a662181a91ace56ac1d78523046649d447c899686070f8c35d873d0b561e7447c88fb24ea1f0c1818516875f36240d48d671af610f4297873d22fe1ff48d241a98352310a119c02b0e7a16bc6c6898f0a2e051425f8bab0a86360a0d4cd8907c606a425541cf8c1a22fa0d4c8950352360c0e78bab028a16120e7c02b0352360c6c688950a8e16146c183e30b5a0504440819b06da0d4c505873d046506a60158d8d0ff60f8c2d685410e6617242b68d7b075e4d8c39e81a919ca073c6b88e27084a1bd423a43af83562eaa0d4c0ff017e034c06884ef0351073e1f184790b5a1b2c3ce88f711f623f43e187fb039e164442541d38ee61dd40e942bf83c60f2491282bf26c10d5e1c68806855b0f241bc940512961a4c32b82cf07ed09561bd923b28360e5c1cc825503c6396c8f08a4b0f4d0956acb802304aa05643a580e10b5208dc156911084ab48ec1e7837b18920952193c4810a41095607087e9005606b460e937918f108de01594e6829b00ac6048c2f183a036c63c41438056004461f8ce107be36140148d0d010f00ac9bc8d8c802300ac0438357010e00441eb823706c2050c0d7814d04aa150c2a3832718e6277c44c432798960d849b4879f020215e42ce8cd708660dcc5004255a96a31841418c72829b0d84603892b10aa47a47238c6082870044043823707ae10541b083b10e3a164c915888311ca23ac47781af054620e43e28c07145a04041fa831f012e315c160941d0e3230b41918c68810f021c0158029064e050a043c011010e0ac449b808700220ac41d88241035e0f5c2d694b304aa54c447b88f918420d4c1ad87ed10d249d42cc8c0f029a30642c685850eaa050423b920f032a151c08b840f034a24d4680414d85620ec4a98835b181e0f5ca5988f924ea0d4c39e8543241e47fc60b814119d60f6460a83d11825021e008814d04820ebc21381af18f60f5c39e85ad126e52cc04385990b060a8c64388f924ea150c632802701fe22dc080856b01160c8417a82df032e313c0a083d8884f06bc1b0824107ae1cf42d689372966021c15188f90f82109c9b4879f296a2104291854303d61db460285790c96335c6898e08884f31bc60685430b2a009c07f8101116e15ac633808b05ea0b7c2338c5119ae1d2c4a443af8022053412cc9c72455053612c83d70e7a16b4a5988f924ea05340d78c1f0f3e52d44208c170a46150c609942d183109661d8824104ab164c3bb83d7296623dc3f691ed1f023cac0d787150a4a19e421385430b2a03964e28097133a0e52008c01101ca096412a83af082b06bc63a43af84aa48ac47281af13ad09560158361075e1b741eb873d126e52cc47b88f923da1f0420a81af18f2546c12a44158e3a1dec372876884b300ac12c801101ca08dc36e87a9029a0f5ca5988f723da524c79581af0cf2) (ReplayFast.packedGroup 6 0x252c3a588d90e260e142e485c709e6150466b899707fa0d9c32d87010d3600ec3a581eb133611421fec74b016e494c9328a2f00760ff44cdc1ab0e7e303a4cbc29b0432264650281ea91b30f9c3e3813909ea17221c2c3e70f8e04e42ca85c701fe0e142e443fda36e06ac429438587ce1f1c09c8401072215b41c7894b0e961c4c20184f30a8226441f387c7027210041c8854b1296045c2018353293e32240f58385035600ec77588d914090e163a5838512fa30a41fe8c2c92fb0b044be8996870b0e145a84997a63a31d24c9c1ab17324cf45ef49918a961d2c4c883670cb61c0434d803b03d611440d588bb0e820ff4614499195b20a6a4c7c95f131340c40b78f6892f305bc7b245c58272016c2e249698bba56f24a5c96912960f9c1b783fb216a25e24c1c71d0e4236ea4bcc391216e548a4b8c547103d25ae2dd94730b7125a69cd836f040600a41f383fb0722548c3c6c2250de61e9a297c1ab03610e1638e803b0b262d2c61293790a4614bc1c2856303d61e34a5049618b3200a24aac11f12a9257e0d5852492970dbc4a5495d906a03fa4aac1ab1831253e0d5853a83ef07dc267494b87d225268e6838f04060d224a3c1ab0ced0e2e31d838a8d1b18bc3464945823a02da228d189235e11448b74943a25a44cc2298f9e81cf1e3c93f80e713f9234e36e87ad0fd60374469448d8762123249ed0811f3e05dc89c4137826e551c2308457230124e60d581bb186d24de4998935840a06d426e4933926606240b89096926745140b9908292630af408592bf2abd24be27e92f70e45158e2b1939c8fa313cc3e8492b835630f40e38bfc924b06ec0d58c4084f709ec48749238376308a490c5d90895247e340941529250b4e1698db4923b1faca8b49138b2626522b2c565255124360088a0a920b159490c48e9835600ea471c1b900750b4e0d782d2912f225ca5947658a5212fc4c142d385a61d9463684bf0a5216341eb85ad0e7a52cc47c92750b0a145c0a0843b11c6313c21e8c6491c7151c2378197082e24c23b2c1bb169d0b4e01482d313921d92462c0290ec91dce3b98abc8fe714c461247738ee61fcc59b477391d2103497f83c70ee650c456f4773a5fe1dcc0d58aa315ea231457e47f38b2610343f988e291d3103497f88e30ee61e8c5328b36894b0d8c25248e3a5fa23a457e8b0b11c623e493a8773016e10347738b2903562a8c479c3772a0d23a605b93af1615238e05b94d9275e2bf2462c24b16451e2e4628dfd05561e2a46cc8552179234e89288c50f1629646fe48c5854e0ac41af48bf8052227a45ac74b0d2a46f2458c5c926b2170a457c955242d22b639e89709153011c08048a78e7a1614a0b923e8a4314840148538894b16b439e85310949225ea0b8584912b468485b91a4912306b433f488d835a1c5a440c1ad0ced21fe0d6850690f706b40e7486f9e96228a42ece270ada1cca28cc5310a3121562ec8f2282d7423489d816b20b11b4694d86d090a729ec5f5868318b921465928c5a8eab259441887550a721a143b948359032067c1c98adb01a60024a1c80430be63bec6e3803a90330dec40c481b8f4a50c20a4c00901060e941c980030cf209b40a4481987ce0e4c1fd41a7834e41f240bd03d02f63e5a40ac0ef1fed201e3c0826504ba1e6a402cfc702de424215acfdf030a4542111c223030a05f47b242ad857e078c15689dd01520a8415a47f980521ec23fbc6110c2e1c023f8c1b1035e17d20f7c0ad03dd1fbe30381af0ba11efe2c980da87ef0e5434083f687ab02c41ea84a28b0f00ac26bc3b50f7d0f569e4959e81cb135c09340b7983e161c0d681ab15de2e2405b85c901ca150c1ea8d3481cb34bc0d78d0f03562e242c38cfb15ea039469043d59a52516c697402b80560f523f5c02b1cf9035e01580d6805300ac014403b805600ea3f2c02b12d51f7e0158a7c8fbb00ac69347d98056369a3eac02b29a51f4e0158d528f4300ac5a6479b80562d8a3cac02b15f51e460158adc8f1700ac6424785805630223c0c02b16e51dee0158cfe8ee700ac5994765805637023acc02b1b511d560158b1c8e5700ac6814729805634f2393c02b1ab11c7e0158b268e2f00ac635470d80562f3a37bc02b1aa11bc60158d7e8ddf00ac67b46d5805636e2366c02b19811b1e0158dac8d8700ac63846c180563692350c02b1b091a760158dbc8d2300ac6df46878056316233fc02b185d19de0158c1c8c3b00ac61f4607805631da2ffc02b157517d60158d8c8bc300ac6b645d18056362a2ddc02b191d16e60158d188b4f00ac57645a580562e1a2d1c02b1a5916760158d0c8b0f00ac6984583805634ca2c0c02b17a915ee0158b968aab00ac5ed453b80562f7229cc02b159d14b60158c9a8a4300ac664450780562fca277c02b197912f60158cb8897700ac66344ab805632fa240c02b1b65119e0158db0884f00ac6d5441580562cd21fbc02b19e10fd60158cf8872b00ac67e435f80563382169c02b1b6d09fe0158d5684cb00ac5e341cf8056318a0d9c02b1a3d06c60158c7881cb333c1258d04816f02dc6948d2f01ca00ac69887a328b634d205bc0b70362307a05bc0b7183d03960088d0e816f00ac69885950a86348405b87a31a6a170c1e085931a5e15ac1f189bf29661c5407288f709fa0f14acb87ed23da))) (q (ReplayFast.packedGroup 6 0x391c3c2414d8052506c3d3814d12520534a0d86f50ebd0536acb802928360f141bd923d239a22fc36e827f0b26053418086f506ae03fc0548153032a056408b8207278d0c061e2837b239a28f417dc10101fe02a494342498152075c0878512837b1cfc1ee8359058247a441f81bd063e1e5c195878504522c52064d5c701e20c0420a83c70192350c3c840c98bfe571c180841501e20bec124941b0fca1a2c47c88430b6a1b741e3879507b609d435e837b07f60e5c1cc80c90a72396c18485a681931af413a86dd077a08ac153841301920c742ba43018782164c17d879501e2571c2ff933929b2169c47b83c306ee47b4a21877d13e61c7a17dc0f12b8e17fc1b883e5275e0fec2d383c7082a299420640c987c203243ce42eb8f4a210216bc983016d0b562c9891e853f06bc0e7429d82b2530a147c3b5077e37f213fc123043e092413f828f0076564c0df8674851f0924091827f297a24ea13fc1b1035a0926124827f0f56092413f821f0a760a3c2fa872706f20d6c348874125050a461bc8e77092601a4ab1428f849209fc2fa8415043e004429d427f84921c9c10f853b090209fc5da877b0362092c348427f8b060d640d88e3d0d21092610f8123049200a4a5e9332849300a46af421f835606c40d58029037217fa091c1230aaa06ac3034123843e09fc12480b70582048a124c379049109ae1f68010824709241a9821f04fe1a74091821f04fe052c30342498b521fbc462869d043e09fc1ee862d11ee1fb48f6826b072a2ed481980b7078212ec16085931e563e043d982490c0e06941758e3c84d71a7410f827f08ce092c303421f843e1fbc1f2875084770d8c05b421f843e0dcc2aa81bb0ba1087e1b8855506d202dc1a981b90ee6252c46283950e3a0b6c34e41db873e0a3a089c20306de0fa4201943907220f1c3c6829a81030ff43d283e719120f1411a9033010209ac10a948907a20a6a040c07320660dec9d38139046a0f141fe87a507ce32244a580b1010237ac0ed860d022600d4238854b01fd044e1f3894b19120ff43d283c5274e40cc1bd8073027202c404081db0bba19e4001803b046a0eac0a89525021e19e400183fd139e16f42df89e4810340cc1bd80b1007602b403993a7027208d41e283fd12960f9c1368ded042a0a6c14c8673106a034c56d83ab252a044c04041db807619e435580030eea202c3378f31146e0544040cd91139d01ce03983fd0b7a087c2268035010240cc11a83c50b2a252c1f393a7116e03fc31f80d10a960eaca4484c50e9e15f4502821915d501ce2ca83fd043e113401a8081046a0f143d283e71912252c0ed823b02ba4e9c039863f07561314a4482910e9e496427c4291889a52243a784ae84770f9c91d8080843f02041f3923b010240cc11a83c507ce32244a581eb0b2a150439985630ade15c41d5821f09f60c042b3421f885210ac17c82fb09f9076e2a5829c810308ec2a081eb047615044a581db02ba0f9c040839107f608f41cf83fd01fe04041488cd7043e2814279804729762b6a10fc15d0f4a0f9c64482c9274e086c4aa8451043d08ee0ed83e7010208ec11e83fd0f4a32244a580ff0202034c14882d503d64e9c14f42d59ac210ac21280ba853f158c2ca844d19ae04dc164925909fa045c10fc9550e960c8446c84a083b702041c88d42812b0dec0ce4081812a16541fe83e7191225740408bb50a86009c2b184fd09f615bc30d948707560fe40ce40818102076c0128017017604020edc94b02ba020401d809512ba0f9c64483fd0f4a16549d381db07f203fc2a58adb0202273c0238541006a264492c83ab05ae14020edc15d00761ac411185f106c60ea2040d3a7010202542ca83fd0f4a0f9c64485430e320a142b184fd033e00d40ed8a430e622714a2f925507f21dfc14f40818e32252c0ae83fd0e96025426687a507ce32240cf81032976131c1d182d501fe152c0ed885d010216f410f8495064242544558401120f059c8304401a0c2049c8e04321931e241a10fc4f124b22642040c08114861cc20edcdc9010227642de8330812b100408083fd03b616f407f88350a8200d402d849701a617cc1f38a1d07f204b404a83210086252c3a581170f4a322410f8955094223644c7c1ab12fb1cf445d44a1816e06ac25049558e96241c46c80b713262d3a483c73d172a2d2c5c2933d17b123668db842da37a1b8488841db880203fc06981010be60434096804307ce16541fe87a5191247d4482856f03b628741fc842d26a6372427c442d945e217421687c7844e53c410e440188020402250cc3106b225f210fd3f524a64a140f9821e8803010c48343fd88060dec1b3c3e708020e3c4a5836715ae0ff43e3859710ce15942b5815d094204542f947c787fa252c1f3836708020e443e3949f191200ec46c85c901fe04040ae854101a2152c35a80bb08e2011432f86b108a2263a46cc03b07fa0f9c200894b15ae0d9c1c887c70806527c07f80d1020202ec9ba804511b20864953829b083a07ac4e1845182ce05ec2288f7b1ee209347b648d9820203fc06880bb008a0884389d38313211a6e08e895488a304740d58be287fb0f9c200894b15ae0d9c1c7949f01fe04040ae80d1008e00bc05d81150ad6219a1c2c145028e30a21b3c3e70f8e04e42ca840107220e3c201949f1912) (q (ReplayFast.packedGroup 6 0x5e40c5817481a302a4056807f00e2006c1068029079a04cc0cd85c90ace03fc10d82190f461e0c995898104da0044068839f07320d4434a40ad803602b40c6881e815b01fc1e685df02ba1cdc39682cb03c60c42054c07f12c201c400d93a1005101fe038801b041a01fc4c080fe80ff2584038801b041a33cc01482c515fe11bc92d866100fe02a432380ad007639dc07f801102560dcc34a80d188de07ac8d2898b22dd02b60548071003611bc0f580290c8e05940568139024a270a056c96100e2006c2378029041a33cc57f866100fe496ca74836b02ca11bc0f5815d0a7e25ea054c071003608344b08cf300522bfc237866100fe0b146b28e7729d20c2c1b5803b02ba273a00dc01b01fd01fe324863d0855006e03882c500522bfc4b080e1079a09043b880a904ea020406880d30c7e055c073801b14da00bc03f84e10a8e04043a581eb12220f6c2158cf30cc218842f285e30c7a02f439a848300221e4c239857d0d2a09a408891111ede0adc416882b25561b5c0f081ff214101fe00d80a901a60344014808100e20b1401784e100fe0df40ae810a8107250c0f5407f8152034c068802f01ce055c31f83cd046a01c416289610ee21ae4149807f090615342be84c90c8237d203fc0a9046a0f3434b84d48037039c0ab80a901a618fc068823500e20b140148961079a1dc403f813904661b3c017801b2ae215f4241866f0e46020c136407f81ce055c05480d301a201c4162802915fe25843b88547104e040448880ad08562184679807f0cc1039e0ab80a901a618fc01483cd01a2020411a807115fe25842b585bd24fe1e3c08086a703ae09a427080e70bde0a4c0f881150492151c10a891113210926496821c842b151c4138d650cc107c60ae81910439039e1e68397059a039a0abc0a901a60344014808100e20b1457f8961079a150c2a08cd7085633cc33085e30c6e120ca3a815d02ae16f43c788a509ea09220abc63f00e225843b884e700b6131417040a9805202a42a18541122207b401480a90a8207ac03882c50a8600ec0ab864709ea270c0b3817b1eed055e038802901522bfc162854302ad02a603882c5005225841e68771004a07c405482150f261e3c33c86970b7a000c24181010afa098c2f78711099508564b0807103e202a406f806b085633cc943815300522bfc012808d058a322410a813d0e6a3594383870b0cc20d442a3824986fa042a10ace7702ad07c60f880a9815204020f8c071058a00a457f815301be4a1c03581f1042a1e8c09a83e52152506c01d854d089a0dd43a580dd04921a6c0d58205205d09260b78167075108561f581f1042a39dc0148aff00e20b140ab421580521c544b08071085633cc29182c515fe1cd46b287070cc20d342a3835309f200ea0abc03b01ba055a0f8c96100e210ac162802915fe0f343238793118e0404134821d07d60dcc01d8157926a2012092c1bb062d0096012801f01bd042e0ca803b0e9217c2041c5730906045418693ce80e301c404184f1024901c60388135021603fa09ac0290f46100a085c10b024b04044b083cd01621d4a085c10b0466042c01480710256276c57f83cd020200ec1ab862712622b6c06e8936821701c409583cd021602b4092412b8efe0402085c02912c201c41e68101015202c401d85c302fe15c415e81350f26007c085826904c6037c2f78293043901c60388100824b0794714808c80e3258403888e7079a1d4c05680830052191c07f8563125e049456d84e1025604b41be412581fe01c41e6808311ce02b44b080290ac624bc313879304c61d4c05486790006191c57f80dd01be007c09281330022137490788b4824b0be409a85ef06d60faa041c961079a1e4c33c80030f1e239c01485bd020202a43a984e5024901c64b083cd00e213c4a448753020101c630d835300522bfc4b083cd020202a405880ad0ea60af421a84eb0e5a1c9428e80710022065c2e480ff02ae0da40a98783017e39043a58695049246dc0418297085a02dc6c38c41175a34fa038c51d06fa11d409b8071042a07c40eb806f07a107c691482d1066e020a038c3cd04424854038833303e11476014825f8f461722041c475026e0884037825f010617ba23ac3cd0436190434b8e6c87a302c41e8420d841a11d40f542d385a63602289cfc702f64172280cf9309f705ec81d44f9837624aa262c4c70a010f6e0f583db254e270a0bccfc102f23dda20ac029082912ee4b0859908290a6636287e3053110f621e81ea86430c843bd44af823a047c64643678f4a0d9a250c6f325a204da24ac73d0819120622584450902195424e847489271d2c8e24481a5a23b842254473a30e45b42298fc888e306fc34a44678eee09fa202c3cb0f3e101209bc473026e07aa228c7f7271910ae2388990882b03c406495c704aa0ddc20a825d10f5106620c81ea8853147c2ac851c83cf16bc0f34415a43a08da209c4bf0d7d10062728a1886ab154c1ee835483831c6c0e0438987121c743dd43f58d0a39921edcf61209e117c82c43d1939e00ea1d4cf5f1eb23d6c4238f6a874706ac61e4395a79255fa1b4c6c506d2086423981ea86d3086409b435782fe482c01d43218f0a29941fa431f84821a0c15988da84ab038443f80f1029b053412a80c8863b3f2c07a9110861306f49c44301839e) (ReplayFast.packedGroup 6 0x7e38b8c19003e1e943cf8c3b18de0f5c9bc8c68803f0d4c00f8c3b04a60f5c62f85b10a4a1c5c2e48523171e31a200fc3530e2e0ff4602822b0b92148c60c83b7003e31bc2bb8c5f07ca31a436589511855007e38e81c718d1004638b95091876004460281ef17de094c151801e80230fb462f88b703de2fbc19b8c5513d60e54615874b088a31a4008873f06b610f41bc9134872b1c5c32f81bb1692151c1ca813689030dac7124395820222dc240433784a631bc2c7947318be23b423c887920e1094e38b879f07da06ec5a4801106f23b020f7c3ed0376098c5a481ef013e0bec73b401f87da098c6378593076a0f5c1f6801f17de0cdc62a81bb169231a400894b32a6223dc47f835b23da30ac7c089eb02021c54602809704a5007e1ca82a118de164c1eb81bb169203fc4418c19003e0a421cad48918de0f5c62a81bf156e0cdc2c98071013e12d219bc1bf156e31bc2c983b517de51cc3448337014a06ec47784d7090e2d243e28c05034a0b9c1ad8c19110e30aa150cc6f18da0e545f782a1242d0e566368c6f0b260f5c1ca8c0505561234615801f096b220c60c448d98da0aac1ad8c6f076a1344634439587da098c0dd8b490597027c13542a191ca47a427641ef83762d241f6801104c5007e1f68263003e01c60dd8b48803f1c5c1e482cb06da25c41ca81ef003e078c150807084a708ac42d87f510424bb40d2825306a638ea0e1c1c32889120ea5986a0866f51cc34480a529dd0c0e48a830286570cac0648aaf081a2c0c39e833709062c14246852928b612d41ab448381922abc20684bb06ae365447b91ed03562a542a1848289770324206856d06560cdc96789150e7a2c0c0688a950a8612d62ea87730d76225219bcaaf0976025c19b8b05019210345578543098a025c19b8b050192150ca5a84b4866f12d4195840d155e516c4c38357066e2b8225ac40d0e7a2c0c3b986bb096a2c1424684b98a52225225ac773019210345818aaf096a148c2a08303887a0c0a25acb030ee61aec206873d112a032455783e3081a52cc47b91ed065615b42b0856b122a14c454a848306ae16242e4432b81922abc1f1840d160616845808479097212d43b986bb0e7a52cc195945911fa2c1421e8541112a14142c8884c897303245818b0108f22abc1f1840d0b421cf42c884b90ee61aeca59832b11ee23ec582884b0f8612c4282843d0a82225225ccb01081a2c0c23c8aaf07c612e41958b04897303242068aaf01a22a542a184b9098b0d5c6ca9243090512e606480d1152a150c206873d16062bfc3cf8ac7014a210448a843d1fe61ff480044b581922abc25c8b05096a150c25dc1ab152912e65818b0108f22abc1f1832b081912d604b8b0101921034557856b0172164457f83571b2a0f0447b89bf0fda1c540d281171a49123658280c90a46103425f8aaf1606168439e848d152a151c21e889a891b103439e8aaf0b42051446a852a890703242b58f8124561c5457081331a4911d629281ad15e1118604e8c36849f16d41f181af19b2093a131c21504c62ada10ac1ad08c1038e07181bf042911ce0d681af2a8111a66c380b7188238f469f4467922a115c6344463837e30e2230c1bf187511360a6922b0b7501f6226807c88431134210445f889a4ba2220c44d088100062268000887f113421f41eb88c607aa22ec45d03d5116e22f81ea88b3116c0f5441b883607aa22bc53503d501d603a81ea88ab11640f5445388ae07aa227c45503d510b622781ea881311840f544058c9e07aa0bfc52902fd0a6695082988383162c0e043f5854e12321f5c10912610f6e33c875487a30f5c3b242ad86e60ab21e6c6f314f10afe1bc82be85070f5c14141d788d6075a12ac25512750eae1eb8896831f0594085405d80ba1a3205ec18f0fa1007e00f80bc87534da40144399a96a00a21abc1a916190cde2028414866733ec014412f897655d2027c12f009d0cae2d68bbe862f004c204431180a60832185c5410ac6452208dc61102350be625c855b096907e60fc847e85df4f2421540e781ce24f2170c53703d50b1680c80e91f850a4e4c2899919561fa2131c1af160909260d78b02846706b46204215835a30da0fac0c923c6172a0a8c6770cfe07d40a68507076e06f40a841f58f5e1eac36e846682a305442d881ce82a3239433f867706b20b041ee873f16b21e6447c8843065607d410a87a1245608a446b88cd0cfe19dc1ac873f04fe06c436e877100521ebc06483c7029a141c159822b0f0a0f9c14d88190d6e0eac1fa8e8902a21a1c0f582330ed2192c51e42338e2a1c8438b85451e4d085633f873f07ba0d64160879911f2210c19681650fbd07c61e08593035619fc33b9267037a23920f0c5150a16142483f41d78076150c7f441c5a0ea14542869102831b08d41e283e70755062e26e81c512ad01de03b81ea82ff245c177871b0b160dfc4458d1482f324fc0f5417790a621420bac8f10dd1055e13486ae824b189c0bf411588564fac37f410ba67e06ec068c1ab155d02b60d78d7c815306740bf803a80ff19440f5407183ae28fa00dc0a9015a01fc26680710036083416280e10482034401d80e7127a086c002810b02223ea408a844d00a6262a08ac8b3000904460bb8a1f2109042e1068fc122ca422c02a8469089a114c029917e81cf))))) (q (q (q (ReplayFast.packedGroup 6 0xefc2c0826503821c34061878104961e82061c57b0b0218b447e87fb11f2210c01d87a102ba254ca9985a501864afc38c80c882274ebc2d281ed0a7609949208e4702261e020f6c0f10f3609942c0803b082a167c0149593078e169406481d50566201c39e86bb247e493447b88fb0c96234437586790f261c540f6836f21d107b641b83b70af60f74160824729d903c61328581007603c429d84150b3e22e435485a503aa1aec45188f7077207b42bd83dd05820d6412141ed858614ea078c2650b0203c40f6857b12961e041f093af26f216920f6c03b078202c41e2862d11ee47b479586790a3609c43c082290d96254473385a483872d9c1038b5e81fb0f040e08cbb0385025604a81f904c902560ea803b012a07b44f087e9010203f20f6c96302ba0f944a58c8916c22f645b885930f9e2d2a04ac09503da083e54d81ad168d07b604a815d07ca252c9d78c890ffe2f2c9bc8b80831b07b407f40fd816207b407e4095812a07540f680dd01fe1aec060901a812b063425a81f9091a05040ae894b0c0202544a5803b0f46075410784a3084a3f8c253420f93a6215494d874704e506360fc808102ba180419f93451c62140c1078149031907e60ea81f903aa03240a087a1018607da0fcc141007605743d0894b03da1e040fc86430f3512d69cd815c894f229c54e448d887a3e1c0ae848d1296075406e8a31230912367c381d50c0210f480a8fb501d20c0c54541d583aa048c3bc8bc917ae2d3c1f184a71732092c5ba807306662f442468bde894f048c1f293af191202dc9bc8bde891b516c5a7417591e205d45b442a98b9a1dcc1548ba8891708ac15388c0890f3e544f890f888c7114c2168f8e889306e406442a58fee3eda102c49d0dea083207ac0f506f600643bf92de81eb03d40768f5483eb06b410241199bde1122079d2532719006600c854701c2571c00c8547029a03cc43f82a5046d03ce00c85470a8a03841f381f5023203cc44689871101046600c854701c202d43f4837b0a6502d609182b304a900662918463016a04640a6887f11220acc152827f046e4e9c1bd888108061c741ac801902a1046623180b5029a0dc49b8840310fe0e4415282370406288c4e840b581da03d423180b50f4a038496f8f55255e022ca4f93ca816b03b407a84630a8603841bd84030f464b7c7aa848b1f8a121c17780b51f920b5c08c953f1bf10bbe1bd82ef1479122e1bd849b09161c4c51e448b8c1a19843e3826910a9121e37086e51f8e3f0c51183cd04064fd2119c1bf0465118e07680f51eaa03844cc8395122210f47da43f5a2de46244f88fca87970894177c22727060bba1d8d0ad08550e560d6846286431c3c3a342c786420b1a1adc7450e510d561f98694865b3e4c22990fc863f3e4c22e90f685e71e24220424984922ad2173c43d03650a86009938c84af00a43d890a684a7244407f41f983f22732103c8cf296507a608f81c282db56a46ca41298376329a06dc0db213205bc7ea40db830e05cc7bf409d8b16223a04ac5df2aee232a038c11f0251007e00f8bef01f230ec38b807118de2bfc04a8c6c80e303e461d801f17de1c5c1e2943918561cfc3bb8071103642d4a848c0506ea2d2460c852507760d5406d407181f230ec00f8bef078a50e46158c6d013a2d241bd8d43247630141cb85931d86036c47b8c19188e081a00fc011156e05b400f8c6f00e231b42ab8c5e80e3007c0088ab702da0a9407c8c3b0e2e1e9485a837514e61494894401f81f230ec38b88310cf21e8c1e38011156e05b415280712a1a31b400f8c2a82db03e461d8717180a0f9c0b68c8918dd05b607c8c3b00222adc38b816d18da06e4a848b4882db1a0c0088ab705661b741df877701f230ec60283e70b26485c04d81b911da23bc5a4881d0f8a478c1bd8257034a306429282e7063d03e600881bf156d027600881b9156d02560088ab70e2e20c43d184a70cf2527c62a8c05013a21b2038c011156e564c98a8c55180a1acc62f401fa57a317a008c071183207a461582c107ba0044636825318de03e45f78683003e30ec1db852521660d6439f883910861f0419682f3107605b408b8523012a2d220f4c01118da094c63780f917de1a0c00f8c3b00e2252c60286bd054e0dbc29286b52242100c0f4911c84a7004463680f917de007c61d8333180a0a9c06e82050e2e1e8c892401f80e230641b080f917de004400f8c6c81f31c5c00d8011054230ec0408c05078a31bc2c98071183250e406d8c2a80e30044636807118de03e461d83c323ca0dd4a1c93a7079e30ac602873f1d8623dc47d91ed104a094c5f783378b26173a129c6bd077e08ac15385b3139503e60388011054101c638b80f900e230ea07cc7a30c9901c60388c0500362fbc0088c6d05620ec40dd8b49110e31a44a08c2a80e3006c5f7801118da0ac41d883cb0e2e166411583f50d7a30ac0388c5503762d246348e7b0b5a23e477987c1017e094c24580f90cf2189493f85bd241d094e39e91f50a4626f403f886f0cf204bc0f7c7150ecd01c600d8bef002231b46758c5e803f0a0c62f40118e2e00445f781ef18761e94326801117de1c5c0f78c3b13460f946158081180a2bfc637859301b63062008c717002242d40384011803e094c008864d1875094e38b87a500e330ec008c01100e1) (ReplayFast.packedGroup 6 0x80430981ed000a074410c865b0bee02cc07083d502720b641ba81df11e2200440486d7069e01e47da88491f1102ce02181d10c1a196c059813906ea0c144dd82a88403197402941d18432184c308860d0c1e196c32e85f7000a43dc887831f220e43147c9836704f241dc016903b032605bc13c9077221643dc0e481d50ffa444438286330402074433e85d6805b136c0b4802c87471fac8924387890e43fa160cfc908ba468a125c2430432184c32d865d000a092c120803110021b5c160805321720aba160cf9313e2014c87e42af855e3ed47c493911f8d0abe4f8830313424332125c4850c1a183c2ec824b09120b04418872301720e341c892531fd60a6c15742c1891212144b282c101720e8a1b3cf9313e243f2160c31525464a2c7f1424b80a60eda121c65d0c22183430785d9070e090c097836b06ce0ecc12582c08767183432d865d0bb20f244dd9355237e19a4160436784860dd4307860d025e196c3d4424b890a17642ee861f04961d349b6874107e90ae628986e10a01090e1c382190c1a196c32e85d904860ae4160cce7076d0ae62ec85dd0e8e006c242861109121a1433d82b907ea3ff4abd92a68573183c309861105721b8416080050c6617642fb81c90062200436b81d10f6a1c14849800f05110b062ec936d24a60eca15cc005039200c440090c50bee18cc3da8705221d090e1c382190c261844306860f0cb619742ec85dd0bee0ae43d4874704861a1433d82c1000a44a489590c9039200c4382863313d90b06070868106ae196c3d4865d0dc20b0439e8c75036a0d9a160c64b21720b02121c05304850ede8c189f11f890e8e7a989f11fe10ae6242865d06f60dbc01d815d0746153c15c87df21150e8e1bd838706de0574242803b0cba086430986110c1a183c32d8053074601cc2a68139139d0e8e2ee85d90e9a176c2fb86d307460a221d9cf8b13e2433a1d1c00511b2072438283a30d0a19ec01888010f6a18cc31590d88747423c0b78fc4870f184432d865d07460edc1d9865b06e607541a9864b0376361c1c38c40878f0de413543b38746196c32e86111bde0eca1dbc36f0e960ece27b83f4874719742ec8ce6870f0f8c4da436781c20d5c1358bd884971b7412543598dfe4fbc215433f8a8e2604237433383760e8a11ac1bb035608d2181c9f123090b6e96186c506910b0e4f89086858347448ec82b392d2496a146c85906f253444134289a30e3f244f8916c84e3116c7e2425ba2ee45842298fb0849f342c3908d7c84971a1443a42478f065032121cfdb232e27c48be423597ce1264620422984523eec7e8842d1f5d08a6114917508a6457a114c45d13e2463a0fcc6050c1645a20f6c005280e01047d441c3838605ec0b38f7a838725e481641c1a306003c84741a78c76339a0bcc433020104fe0d58010826b093c13140a182461f64358878b223d00a601485f51e56510ca3986790de2178419180a0822700a42fa949311ca4a0446f80aa81fb01fc48a876c81e300a406440ed8e3a0b6a065c3df01961b2c72388fb11fa20943fd828d1e2611fa060c1ab04c9026e21e9180812b00ec04a959301821a6401d80952b2603043f4873d01861e94078803b012a564c06087e9013629940d68a908183026c076803b012a564c0618367018203f45ec8b7116c20f041928d4d172903f601d83672b2603f45bb824b1a9a2e6a07ec73d0f4a172429190b506a6144204dc0ed00760254ac980c30f4a2d2c5a8873d01362a2c1b385c901fa1ffc00f93790a822cf421e82531c9a1d2c8cd409b80760254ac980c316a22d2c39e87a501362cf4078ce4d0925026e2c983c10e7a00ec38e937924560e1c47288eb11da23bc8f487c1103a1f1445186b70dfa1bfc97886790c962ce43b4809b04b503b601d80952b26030c3d28bc5168e2f2c532864d1701030635187a50765025601d80c1168e02545ae81ad29122a6a04ac09501822f140768b4703aa03c45e5921711ca47a431681ad1726252c54d40f1812a03045e280ed168e0ccc0d68a9a81db2d1c2d781d516de0a9c51880dd034e2112060c1d5018203b4078868307821aec9238913151503c60ea80c3018203b44b1809500761aec39e88a311f6234434c86470f4620c435286791cca2a2c18180f1022617b48ec929b24aa188c3b78d6482270f1c06187a30076165c09f91be81e31d2c96c909c81db030406181d50d7603b48fb88f711f223ec8f69275104a27340788113129601cc90b8bd917363b9c5e94113a42e2dda078c0c30c8e1e8c19981350e2a17245b883530a46079a076c0c3018207545a580ed16a2191c3d18333026a1c542e480f1167503b64579217167e23944a591e91c8e2cea060c03b018203b4a448b3881db00ec06080ed29122d82076c0c30076030407686470f46278419981350e2a17245a980f186a60a22076c03b01820f8c0769489038503b6061803b0182075435d91f711ee47b4a448b671e5619e442e83028183030c0ea803b0d7603c44f087e901822a2c55291f728b60c0c2c983c111ee2a742a084e28183030c01d89e10fd2075435d87d7035a2d4439e88a311ee23ec8f687c32456510c7958b3d003e19e408980bf01824d141f3921d046a42dc53880ed1d75044e25b817908ee389a078ca8d035a2ce2061c1130af603c43cd81ed0a76)) (q (ReplayFast.packedGroup 6 0x54217fc27f0f7e19fa137c377243a1e1212fc1711f3d08ce0a38145186605fc6154049843a08940248cee824f0f8c2d7879d11f223ec93a87c30a2e10a42ae8966822b03741d1410784661dca066c373005a033206dc3d909520452066c2b30922198204cc0a700be0f045b588e523d22ad46ca840c80bf0f045b588ed11a221e4472928123d21a042c88479099e1aec2d882d5247e041c723948d297e213c37384b101320034287805f019a1f8422040a7956616d412f8b2104de2bdca1288f723da3e04a2187151636049c57280a716022acc06481ab00760ddc099854301b613fa137c12715ca029c9d78b0084bf049c57280a7160203243d1825f1c9a2bda12fc12715ca029c58080c90f46229458d8ab30e7e1a2c47c92751dce1032093cab3024e06bc5804127824e00ec0d58ab2824f2acc06481271636150c2068a6504be2c82093c0c9024e2bdc57a8b2107765114475888b10d61032093c39d0819002e587800b024d081e13781e7881a032472a8ac703ce2b0c17f8acd097e14a41038e4d061e2b141f38ac1154e3b9c93a837511f242d47618772840f03243d18ad3040e0f8c553430f83ce2b0c7268c95158a18a454642ff9caa2b1c0f38ac3154e3a1447980c883cf079c5698a65154d079e0f38a8d01922bd4562876b154d079e1b1853105fe079c553430386c61fca17fc0c90e2a1c743238ad285fb141c052868685c30b841af42ed83561e12174c3e307ae1872170c1af0f090b3e1f9913685830f84a2b8e470f321cf4363420b8f3e082c1cc40b38a8e150404a80b304b20b045d181af003d0b0629e81af28b62eaa12cc09504b102ce2a38095016609666ad8ba48167151c01d879f0d92151c01d85410a4602cc3cf820b8d3e1594965846b0e0102ce04a80b317462f4c12c8b828167025425f80b316f62eac19a85d2816727241058b8a80f302cc8bd80791fad0af69f7838b0fc50aa60808deb0419092e38d801e83c306bc33f4161805a4a1208cc3db0d6246da06dc3c30192078406d816102320b341f5830e82c316542a084f309ca13c4aa9411982320f0c992830f02c20e5c167861b07fe1e8c39741198a8e150c83740db81b602a415e804b087218449d7811881b74ebc0548133007605743a5849501b5078606493db04f6078417e82ff0ac634920f0c3c303c2032413d93db275e4e9c85a955501ba255c01d815d12650786487957e838b07840e242438856269409b41578c32055a100c02d0cc107fe02b93e51341074601b807c82ef1b840884169835a05da02eca25220d00b601686130c221834307865b0cba001402e81692706044414481fb01060ba485c81c10dc202dc097957323ca1ea20e0c3031f8d060e1d98f8882d3184c016821c80bb184432e805d27060f62088c36721ed0176016865b0cba184c00286110c1e17dc8b890dd2b4201040ef88010dae183c8e1860d2372184c00281c90bb217dc85c91bf0c5e199402e87b520421c1418a91c52316060c6f741058356141a075d5ad1c41028e01b80a3277502d60208422816702cc229845d22c502ce7df842d1f6501e64f8919480ef06b45fe407587ce0fec85c923080ab09342fc403f806e028c3db402d83a2086430986110c1a196c32e800503da00b40fd87b710021b5c154865d0cb6184410c81d10c2600140888075005a183c14481ed0c1a07ec3db88010dae0154404886513e2414c26d803f03fe02d407540559f52432c8ac89a1109202cc8b5402d822201d4309800503a21844307865d04f200b47d4916d209e42140828a4702d2049c00c9394805b044413c843b00ea184c002860d0c1e19742ec820100aa46d40e0802d20b5015610c811104f2080402a80750c2618440f6800503a2183c32e85f70f6e20241a7886500ee01e40b280eb272a108a075c2430496032202ac05700aa41ca03bc5d90bee006403b80eb007612142118315200e136c5154201822201d4309800503a218343078fc51f923d847bb824d05da136c0828e0d024e090c12584488223184c30881ed000a074410c860d0c1e196c32e85dd0bee044416082011f8a3f043db84d3101221942118243049602d406442018222023c22e90d3233e1edc40086d7134246849f590170bce21f418d8633249e4692088c08f22ca45a47d490cb0f6e093440088090dae0d3c4d0916b27d6404c43e93ff0c660b848b789190221023e04791651f52114c8ac408f811e11744f8917e811f3ed42168fc080eb064c100808f00e907fe309800503a218440f6865d0c1a07ec3db880910ca17dc125842280eb184c00281d10c2207b432e860d03f61edc40086d700ea00ea0fdc3b722d101d60e882190c22196c32e82a90cba196c30881d1043201d41d989a106064d5413a81ff03f618cc18d831f07e9023e10081930c2618440f6800503a20864306865b0cba128c1e493b1011d0f2624285f7099a0f241d983d5101e2684181935504ea21248c1915924e61eda1eac8632556108c3db9168879317dc7d484e90551023e10c82011ede1834308861303da00140e8865b0cba023c1e48fc50db20aa21e4cf6f00ee0ecc1e483b713e209346e590b923090f260b790848767432c4f890cc863f17744d0924f06070c0c8b542a99f523ed47c482af109202ce13a9354811f184430684a3032619742a892cb011e) (q (ReplayFast.packedGroup 6 0x5440788345123606649ad40a180520544078860b08be00c42428241014102761c380c308c643d203dc0f72836035a019c2d50bc100ae1f291e726e100760158033003a01ec1b7837502960d4c04e814d02a20324a44803a80f7044c03d815902970544078814b03610566014812302a203240a1d2f9091501ee1bd807a822705440788375058d027e014812302a203c429082a70ef500ae00e803306a600a4091802b0f16095447084110b260b841b983790d06161c115872925e61672015c15101e21fc4019801d06a600a4091802b0cf23cac47291e9013e0d7c8f5861c813f164c01481230b0e0aac170402b86a60544064802b0436567a015c0290246027c015812105c20aac137409f8052048c0a880c906be187408985e0803b00cc0a880c901e2027c10d81432b3e325c00e83c501ad050e0a880f102861fc40a880f1028606c4019814b86f6253a0a1c033028603dc082879b28360dcc06b4143813e00a40918683237203de014815101e21e9a04fc60d00520544078809f12ee1ab43388b1302b1027e014815101e203dca28809e81ef00a447a9474806705440648143043a00cc08a814b036609a413381e501ee035c56d82d10f9106ce014815101e2208c79d867102b3274406b414b82860544064821d029609a4080414b822a00a4091815101e208740ec87f10822320c170414382a203240a1948902a20324014812301e204543fc87f108221a0c8dc4143805205440788d8f0286192c014815101e21f6406487f921be447c7ed894d1ca20d5c2f08dfd0b1e51cc476887911a202ac014812302a252fc01c84430dcd050e08a94e9024200a40a880c90ff2048c07880d704aa00742c78681058e437c88f82ab04fa18741f7859c822b00a40a880f11b1d030e1c3846308ba3e42060c277044102762c981ab128e498433f4029805202741f181ab01ae052c36e827f07820544064815905e2030c0a68bb501823c04472944309561bbc37b8325084d03068f1839706ee0f0c0998313032a1c540a08f8101fe239405f94de813b00a406b814b0786027436e827f0b260f0433f86870e7e04547c08f2b0e2a092c33c80c111ee1fb4335874b0d8624540a187df02ba153c84c4115805219fc08a88e482971b74014827f0782035c0a5867f061219da0a5c6dd005209fc0d98117029648ac47291e929b229943e9414b8dba00a413f80d703e202740a880f10b721694395873f29b223dc47c91ed24ea3e0438a87dd1bca06f42d1814b05ce10a20dec9150b4506ce36e827f0b26054406481b30e56536447b87ed014906ce2c98151019248ac47787c5014b4be4438409d890a00a406b809d11ca47a4052814d007606ac060867e814b027447787c511ca47a436e802904fe164c1e080d7014a21c408b81b3038e19fc0de8676838f00a404e88e523d2056434540a5890a0bf405294d90a5906ce01484850dba09fc06b81b3007601ec0d5867f1aaa1b0a0d9c15101920ddc130409d890a00a406b86dd04fe48ac7c0944328e61c5404e807b12d612ac1e1814386ee367208ad1e90183509c0e7409d8dba00a413f922b01ae053401d8337128d00a601493af02a203c401480c912960b1c1f08291013a030408a81b10a421d64052859111d2054407881b107720f841b886911b2a261c47b86d50fda52e40d2811705ca0b74a528915038d045608a93790d85045608a896f14ca1b0208aca650d99030604e815101e200a4064894b018206c4065c1e32455030604e815101e200a4064894b058e0f9416080c111fa0dc43fd83fb01fe054406480bf004a25cc0a0832f00d21a3a060c15101e2030472388f7035647b4915853a813b054407880290192252c16382910b7608ac33b83e506de50e41c780cb036500a64708291022a37f404e81510c3a0f8c06480ff01a600a49218482813b0a4408a8dfd0c3a0f8c0a880f106ae0a3c06485930d42050c24189bf013a0db447b87150de247b4a478029071a54ec07f4291853a0a44329429d85220544064829d2912252c15182ad0d0e19dc0f194aa855b0544064948911d10a8e0a880c9291200ec078852e853b0a4408a8675022a06ac30e4291822a054407895970c3a0f8c148859d010e1a82148c151055a032208ac11507a5078e9218300822b0fb40a880f10f56032408a81e18e021bfc07f810127de0d6409b8deb0a8a126a08ac1af07a6192c1f6815101e21eac06b825501921b0c4e495150e7a03e447c87c11d7a1db4291954d04d5035e18f831502a203c433f81cf01ae032404f825511c21eaca1388f701fe04048f684ad003e0b2c28394730d0e1c649db819f098e00d406d85b7088d035e18a831f0f0a0544064809f0dba238406b82a30a0e03fc14882ff0ced035e0a880f10f560a7204fc255062a0ed40a880c901e2048c3d6809f11a6037408a80d705561e142c989950cf21b941fb959f123a078c10d87d522a5027e12a8315076a0ba40f0809f035e26ac0e7409f862a048c15881e102a2238412a80c9063e073c283809f1e3e19da18fc1af062907860f083158d420d6c0a880f10f56124a187d3f301fd09be2c78631024509560a880f1036203240d781a8846f22a4ab0415190f624ec96f80e10b960534abb9337046e09540d6825d02a251aa11bc2551276172c9b883910abe097411b415184de) (ReplayFast.packedGroup 6 0x30420dbcf87002b005400682dd00760bb409d823f02321bd408a842b05ee06540db83430d6a01ec1b682ac85ef4e0c0c9822485e3256c22241b78dea261409d8119022a148c0ca82f1036e0db43a582ad00f506de1a98985023204540db873d0b5a392a178c19502760bdc1b68a0b05e10bde3a5824685e310ac488832706ae2b845328aae85bb0b74176c23f002a1bd4129842a85bb005408a818e851f05ec0b38f7c847f00540c5c115001a550c16a813b02150056147800d0286035c01a82dd03160054306925b02c232d4100863d04821b8c7b787830f0e08fc1fa81c103060a243ab80830436044446182eb83da5314002423f84c242ec24d8e29047d005600a842b007604ecaa1418b801a0b74147818b007604ec4c2954305cf10ac306925b053b1cf41fa409b84920b9404d418b85ba0a740b082011e6e1b8c089818b10090a760068143051e035c01a801588564f14aa190bb1b8e139400a829c85bb0b3414782d508550a3e14787fd130a267c02982478e7a01ea056c2d7128a417a006c247001a045408986e304020832006c24705ce0b74006860d24b60804371822b01861e0ca0680ad13090036123831100190b9e12382e70dea0ba6129800c85cf091c05182cd19ce0032123c90f0c2e126c17382dd048e044c1fc866d0d61091e16e954302460544115824685bb1bd416e42e7a81602a2056c73d01c602b4131841922f10b9603f810685c316b473d868b12da2ff216ec2c1026d0b5645490ba859b1bd40518200858f261421e891522fd0a7e08a925a801b0a7c00642c1933e0c42085c10b25b90afe4f88fd285570aac8c842ad88e21252155c25b08ba3ef2151c2490d76041a124c395049105a60b48964853f0a7c1519166854f2c0c1ab8af3115e2b1a151c42d23010a7e006844f08b2456214ecd070af90a5e0d78abe8523115c13140ad88ce245422b80ac851f028c673400da2ca45fc006919c8003240c0004285867e0002059c0b30001082e105800085075424000427f85d6000213dc30b0001075e0eb800084ef4b2c000426f9a4a0002040c081000109a62e2800080e701cc000426792e20002132c3fd0001098613d800084af21740004255a4360002125c565000108ae2b18000843f241400041f791620002013c027000107c6420800080a3014400041eb9a9a00020f2c48f0001078e4de800083b31c8c00041d5a3ea00020e7c9c50001071e4338000837b242400041b38c8e00020d8cc890001066696a800082eb20c4000415995fe00020a8d3630001053685a800082974da400041438b7a000209dc543000104c62a080008247165400041218a8e000208cc79f000104563d2800082271e8c000410f8b920002082c5c7000103de2e0800081af16fc00040c38b320002055c5970001021e04381d481471f9c00d86e2813f4fbc07f4091a4724c640e840878dba024406e80868123024406b803b0156007404a81010162025c07f80bf0dba1c649648259018603dc14a8297013e11ac4ba90b7014503de055803b01fe02fc08080970162035c00e8719012a4b2406186bb2219030e12c809501862d045d18987045e2dec5c682cd06d6199c0a081f6812302ac01d8101016203fc215849d0dbe024407b8719052a0a5c0cf8221044a0bdc3ed40f780760404055842b093a4f9c36f40ab81fe4fbc04a897f2592096435d839a810f025408080870155035e01d8101016203fc05f86dd012a094c05080d700fe096406580c323022d0401680f722fe496c8c4850d03ed03de8c0803b0dba148c07b809f0d76070207bc417093a07ac8c188730dc24a0417c40d784a6035a078c85729b9035e87e80cb812a0964064c43d2591030e1588738815728c488640a3812a05040ae810f03ee0d245a08b3906a60a0a050c0952591027e00085970c6e1b42043c6dd007602c40ba407ba2de3f2c22d91ae80bf11547e5405b915210aa019c495023100a62be805b027500960209386803b1dbc000c02502a20074000802901e2514200ec05f00f600740658676803b00740124001806605440648025129600040d585070052048c0a880f1036219fc45781ce806700cc1768000806700a4091803302a203240a1805e80f706ac000405f843e0002019c105000300a4091815101e2000429d87a1004a00742d2922b11ca47a42678264804b0004470401d86ea0452000c00102a200a4078889e8003035c000802502a2032412a80290246007414f805f024202c415f401d84aa02ac00e82be804b054407880c904d61874350859d07c6021a000c0010052048c0a880f12526234a00ec029024605440648097016200ca000c001003a086408a400191c2007431e802900f60804101807b0002007410b800502a203c401493d906e2082404f814d02ca1b1401287d90d6243ac7cb910100b2028c88e80a10d6900960a880c9020203fc01285f281430dc40a880c927b2053401480f1050a0c8ca5281310a8a1f6435889e7222a43ac331875d236d027e0a880f1058e03240a680290246027c15385070d9a16ec22688e511d64a04445886b09560a1425e88df09dd0006014801d024600043c5815105f60322000c01d043200a40a880c90ff2085c0b2863d04ae3e74879803700021f3443192ab277644a405090fb1142446c061875d2255030e016807b003a)))) (q (q (ReplayFast.packedGroup 6 0x9609881210272048409881a3010a014405b80ff017e021c0d28f93000a0ae47b080ad02521b84302803d049a4fbc23582190f6e3ed47d48f891002202431a802500ca4b9c43284d9087e110422f84790825069609081a5010d02de0438139016e3e4c09481a5928a3d82094c6e51f8502de10d80ad855a3e7a028c121010a021c09880b70272014410d81c280a3048409880b727d204e407f8085015a014421540ad8242021c098806b27de1b7c056801b124207ca05bc121010a021c05b82290a0102de0e882290202025c0908085010e068c098817b041202dc0fd817500360b4c11d858d077204a40d2824d281107ee0908087026202b635a80ac83a304840428087034604c409c81d102f6021c10482d702ea07ea104c0ff01c2001415c803727de016482941fb816e1c8416941d1824202142808086810b048408080ff011607ec232846b0e021bec08a8051258a00841be8209010900de01b87b7100607420fdc65f0df6027c21541c382f60614822405180a252243ed41a3845202cc08081c30426068c3d48fdb02f641a20e1c213024207ec0e182650319084e109812101fe088c0e1837d0672197c01086fb27de10ac02880b10fb5084e08a93d68347048405982290386177c07f80b3045205d409081310202068c045801b0176082c109905a84530484098813883473e5c0b78817034641ea059c1210165084e19a8945056212ba0fdc1310242021c09c822303860fe4a1c815c8347010c80540b38166021a025c229042607ec1309561008e012c7fb81a320b509867e28229042607ec78d826d08a63c748cf82612372050c123881484c309b409182611f8a114c8cf8293087a084c0fd8229018e416c09d817b153509b6109918284c308a402a821303f63c6c78e822d00c1096e0308236848f011c95695610802111a116c143046e040445484e5088e4ab2114c2131f8a46a422a91828237046c054421380a6084c13891a88427084c02991a884273f148b48409233e060427891b50ffa11ea0c0c44503024db20ccc13b033211140c0c5d9054104ae8d7805f80be4622093c14300c1049649280868193176410080c881cf11547b040c9a3163f3422a91b080bb0454087405580aa03fa02bc19f098e111a02ac10f0202094c09b80550dba1bcc02b8fc122fe049c24d808b01c20164883919f234201748698dc5042609341f98005043644e202ec0e1042e4a1c002940704ea077202bc10f00aa045408081271152094c09b92ad0162126c1968057000a0324229805d1f8903268c1805d849a017202bc253065a043c09b80550de6045436e80e1042e086c09580c908a64614866913300ae0fcc10940c99f6a0324065405d922a166c6514055824e04041298137093642e4100863d01ce086c02e8125065a001402a845300ca3e2202ec1270202094c09b82010c7a42e424d80e12342441c7e0919f21a6001402e824d1b890496070832d000a01542298fc71f1206047e2405581c2460c7da918500aa4332073c1010256021c09280e6824f0ba40d3808e80f3027403c800d04521b8409341cd84221c6c09f416d8c760802093c2ab04b610b415f411d92722494340821081db361c4c380b680c70e4c1d28e5304da55ea030c16d00c6043c09d806101da06c41f2874b012a0474093416d80c6043c09d806101da06c41f2874b036613d404a8907023b06ac45d4063821e04ec098806101da06c41f2874b036613d4452809504a605b421e8063028e051439e8c0f023a41520b6c06101da06c41f2810f027602541c2816c81db043c09d8061012a03b40d5826518ea318460385931c8e23dc8f692670c9a306a076c06108060d4c087813b012a099411681cd18ce300c076864d182d0736087813b00c206ac04a416d8e9622b4093c10f0276018425a909480c7043c09882530276018425a908880c3043c098806100c6049c61e81cd1871018e123810f0276048c082816d00c6021c09881cd04c1091e087813b024604140b680630666021a0b6c10f027600ec098825302d9049e08781310276094c093803b02db091c1304127824e0ccc1578127821e05b4279813100c204ec1298523010e2e945d0873d087a415c09381a30d6e3fd424d86fc82db092c087813100c206a409d82770cf20adc0b68ba4856f0ccc157c261045b043c09881cd887a094c8c5414f83563182064c0c9066501861f68123020a1684087813b04a6148c0dd83d701964b2412c9105059e1cf4a8a83f307e2466c47b88f90e960aec19d81cd24ea1f0418d908921a2145c3b6806126de130c2608405101e204c1c18319024e053a031c69f045a018a13cc7f7086909860b292c8848f462c21e833280b7040407f808b003602ecabd844500b505de0e0817703f5055e263854c802b48ec3d4400d802a3e1c006818b217610ac0b08cb5040218f40e082410bc61b8c0c187830512044413e818f101e2044955882f05d6055c10d92df01060fcc15b418f8306070415789a11f5100360c58015001a063c08986b10dc60f14100800f0856098430b849b0cd9063e0c58015001a063c09d9543059a2614173813b2a8609e448c8246859b062c1668014831f062c00a818f059b028c166800f00b5063e0c7803a855b05f47b041b7a0b205f489d418b836e1bd40c5842a847f08440dd81ab094a) (q (ReplayFast.packedGroup 6 0x36006802b024204ec000894b04ca2ed438c8081006a050c0cf801719ae008c02880f110aa080421540238d6a1d2c019400d8056048409d80010046252c1328bb5001a1ad43a58051006713dc16b91c08047008c000802b02421ac40b4804a805700ac51e802b0d8a04da015c00101c6012401983e506e227a41c0881f033a4dc49d7802b078a18f410b8201009a02e435892df04a2079a026c01d062e04f2019c0e30092043c1bd881f033a066c4c2807500f2027401980230099027607a873d1f3603bc0748fed2022010c99d4079903e000485c811b00f2036c04e407586f6207c024810f0002039c10090b90c7a01d406180d501ea12548cc8fdf08a6472a073c37b033a066c084801d062e01349d3813c80931d2c1b89371033a066c1e28345275e0122071c63b06f626cc0cd40db81ea1dca06ac74b222e43b43ae9122818707d44ab40bb8e7a17ea050c3790276482a036c00100da083c036806f83724c8a036c0db014201b4050811f00de02ec0bf814e817702840d58c6680df030c05d81050b420354291806f029a15dc0d98353079e0f9438a88ad16f9036e05d80608143000405040d58176043a064c71d060502ee08a806f80024b22036c1ab003d013613380d5009900ce0898115006501361338985024204540ce810902c601bc036846f043a013406e873d203e255c8e591510ec6475a049c54d00a9023e6f58131093501de05d957b2569014e2a6802502ba0dac11282030319009e085800180a6000413f808f01261cf403b8c37004e118461c80c918860a1c1718bfd01b637dc7fe874b12d20684608935b0e3a3fea06dc07700a6009c39e80e1131a407c03b800104fe014c013808f012630dc61c82e317fa56243a540c980a6009c070811902b202e47ff4077811e000413f8053004e04841ca810f0232024c62180c90cf21a8c7958be711ca09748f480772b1255f2064c5930242087c0558257093e085420b84bf28861c6c29493048127014c0d68026811f014c0df8026809f013c7fe4053800209fc0298998804f009c029c00102420c3c07f865f00a60a349f786fb0d8a0302013c02701920004047827f0b5a1cf404940c98192000432f8121041a09fc21280a7004e2abc1eb84b326f22a9c5078aaa804f000413f80c9035e009a064c001011e09fc14b8356804f0caca2d80271609023e000811903e1014e00081211051004e1bc87da80030004064810f0026023c09b86f5039e4b7c48780da8027014c9c180010192083416081cf088a3e1c30b86a30026065ca6e813303e6088206dc05504a2081a064c00101920a0c02a810f058e0922064c0c900aa55dc22240c9819242b4029937c819301541784093955e569c504405f8172010c18780ba809f03bc7e54001809e017c0e4800080bf013c090813b0126017c4cc80db019210aa06dc9990e7a01ea02fc0930242045402f83b10dfd024e141804f13320484029816503ae04ec12480e304c610f420c915880bf013c090813b13ea0004689404f824204ec049804f023215e41d4404f8242094c0808093015e048409d804f046e4e344b4805f0255013e02781210276024c2bf80ff0202022c14481110856017c1fa86390e961d1c18d89eb0bd61c0c36d928707b20b240e0818303fa012a027c04f0127048409d817901e6069c06d80930511036e06d8121027605e407981a707b2046408a890c81b7048409d817901e6069c1ec8715024204ec0bc80f301fe040404586f51cb254fc05d4093824204ec0bc80f301fe0404129809302320f62049c60f0116048409d86b50e5e4ddc1bc85eb07b2024c06b81430dea1c241c983a5113a554202fc12104a604ec027805f0512461c7e4823708aa46b202fc13b0242094c07f8101015e036c3ab890d01da4f2411b805f01cd03b61bc808281b703b406d40018fd21cf402787e9024204ec03d8135063a1d2c000824904c616b421e83d1230e11cc38d8c4280f704840cc807a826b1fa4090813b0506092413185ad087a0f4409a8aae809f04ec0e486b506f204ec0e49539278204849b686b5090a1b740a6804f020226c4088842b01060f641fa81610dea069418681950c4a0d52027c1210392053409d953927824db435a89990e7a0fd49e4920d1362481c0ca804f0d2605041d682632a3218541d5901f06ad0726090813b015604642bc8104808f011c0b381c883f306ec56a41c99eee072484341e1a10a0b0c7bb41d1a09e3d844f8905281cf3e7c89984552275011e0239058819310c44b4873d025502b60e180ac808f039c829400f808e4e342ee8b2b0866003c07f803500ce394c2238143008e1144064400f801e176409440c5818a05741688d9280f7014c3fe807a83931154846419383261cf45d241a5809610ac002811103da07040e481f9049a18ac20589010e061c1446482890f7a183c9878730834704c412941938e7a0cca0c0c33304b104a6454938c816f014405b40f381fe10ac0f093eb001a1bea076c11508a1036e08a80da816f09ac09d80ed05a5017e0908101015e04ec9c689b12ac2064c0c8836d1bde060402f8695035e25f202fc0e100be426c83291d31fb2291c85f408585a634fc6c3822f1881014601280510dbe03fc9f5842b004a014436f86dd115203ca028c0250dba42e4100863b046e05da01ec0370009) (ReplayFast.packedGroup 6 0xa2026c007022100fe003803f0221011e01c80130016021c003821b0083011c07f403f822e00e4009800b010e00fc10d80ac807f004c0058087000e00fc0bd8fa8807f001424280390016080431e90b9000e182c01f80b510be1b5c0c7403f80aa004c9ca4039800e10aa005c0070856004c04984cd007e002437a86f30dba001c070915921fa460c8c281010082001410d821701fe3ed404181830072002c2214041800e456430190fd0026038402080eb03ba1214140827d007640548668219008f020c005c17102fa078431381d080130f64003c009008e0154003800b115205e421a8969034604aa004c009000e002c45482d5086a494c36f4047800e243c0058227001205e402d80610f52003e1b784f68013001c487800b005e015400480d7031600d44548179020203fc37d843509ca19cc031857c8013001c487800b054a09e437f80fb04420a540464007805e071c454803504a6002c009810101fe02c424d800f010e045437d8047088e067c0048adb00d2001c11282210fb60dac02188890255011e00581010936004c00780870df603fc454805509ca055c0948adb27f9003e080802f006a094c00588a900aa004c02685fd088e003cab88046809b03fc00993a9009a0022017c0550026049c049400b834e004c027803b0c2200bc02a82370cae074c01f84e5024e031c0288101001638fc22340518c220142005c611005e015411b865703a613940938013009e00ec217803f09e2133406380e10202111c1d083931e0e37440058e6f04360c4c6774051820202c47db404f81fe096c02a88a9255a184401782370cae074c09380c7020208b402b85f3009b019c6e3402f846e01540098087018e049c272802f00e600d445492ad0202111c0c68dc6805f0154100812709ca00d402684f1005e07641c98247020100be3d4802e809b21dc051402f802600ba024c00d0129011602286bb00dd011635d820e803708d400d811c80871a540dd86f8807f00040498061022a01b421e818080670fb40088001030206ec05980932a2a049c47b83a923da2d449158b3d000200ec00880b30a922ce41f681812a2a23e493a873d0126148c03680cb0852050495f871905162cea017c061012500461cc801100ba30f402e8011035200cc61b858f00aa00bc1ee8c2307c22ff40008b41007e1204608403f8e3a499ca0c8518806701740088055005e0f845fe837f035200045a08c3d03d230ec064827b0e3204b4608402f80ba004461e805d002252cc47b91ed10d21fb40d48001168208ac2c980711f0230ec38a812309fa045c0524011800200445a8805d0421004602e8001005e00444e48180805f06ec02a80010076109412a810f040a095a015cfcb1f8214247da4009833e00242f9814880470af409b401992be0a3c4c44013802e00340008151002e006409b820d103e006c00986c50441006600b8055061e08ac07f8101001a000400c812305be054400d82f48033005c02a830f01fe207c080800d000200640cb8043004608e4413830500d611bc5068deb136e0542011c01700aa040407f8023002e00640cb810104d6207c10d800d01fe087c070800102ca00bc02f827713021844019874b0d2a086401591b71ede495439a91c1007e0714127403f800a00fc7e54033802e483a017c01700aa00640cb8101008603fc0588981141900ae07f80bf001a0004042869511b1008e6f582848033005c40f821b005a01541bc837301fe019c080862706a60034000874b050a058c1e38deb020611a434a88d924aa1cd400b8165000a41848d280e52381005e00680010276048400b81910032040407f800f0116019c1e582b3005a05b43e383f50222020c02283f3005e055434a4019801a2664000813b002e006439e81910282041c13183ab0b0a49d447c8d9505c243a4abe4019824200040168017032204ec00c93c90f8d0066000812102da0acc006829d1331005e0908001002e0acc85c800d0032266439e802305463d12011c00d0032266439e81210002005c10085e502da00b415990b9006a04ec0b283f503ae3b1c203804f0ee623648e281430661006600b81210002080431e816d005a0acc85c80cd02760034094811103c20fd40c181c109ee1a5419480bb05620b2c39e8c98802f048409d800d0002005c21580190202025c04783cb06f202da00bc12104a6005a00cc121002f003409d826313320004172809b270624440cc8f8700f642347e190d5058a459c20d88dc802b003448a8998801b005c00c8015001a00ac090813b0002008c10090b9275e54e423a80c32375008e019802306f60054006800101ba030c8d5875b227900ce00c837b002a003401581210276000441982b312d220f406191ab227a1d848dd4017802a005c3a58023802a003400080dd018646f200cc1132835005e24a81ad12f900561bd802b024200d4006813b0002100c6eb82ef01fe08b425482b3079a070405d83f4801b0f9c0d880152526003400ac3e7005604840008201217218f49188d42801b0004015813b274e008c00a800d002e443c8da86e523590056015813b274e1ad2006c02b027600345da86b4801b1d2c00687e9176a005439e91c0802b00ac0908001002a527c00c401587ce000400a802b0242000400cc8550402005e015813b001a2bc400c874b2601))) (q (ReplayFast.packedGroup 6 0x1241f2800d018a004421580bd036d0046001800106de0acc85c827312ae0ad2004c00100060044004800d15e62abc15191f711f21f040028001000602ac00b80f703c6003417287a90e7e239c38a80150ecd002600180088023000c00880098012042a008c00503c600040018773001a2c0c55784cf11f6234447c87c10d762b1c57982a7077a0b9439f86ed0dce19e4122852715c20284097829103dd002600184950011003e016829e8017005c4494001800a000c0078115029a002c082812314e600040de856906ea092c13480d9000a00040078115020a02ac471400f8006009a005c14b000b000c009800b0ee60044002800d008a46fc001800b00261dcc002800d008a012400785310022050c8d04013800a06e4024400b801e00140f5800a8023003c00280dd07ce42dc005836f1291003e001800512b20122005c00b000b000c00780010022005c4cc85a10ada15842b5824905461cf445188f711f623f48f687c30026225448a8529003e0284608922b075e001461b858903e100162c88479000a141442640138006003c000801113320a8c45188ff10b623ec3e188f90f8223f439e8249020e005c2d0856d037e0f5c00980f901422aac44c836126f22a9c07e8abf0036029c2c880050032225200dc6a91c4d0066001843b0a0a00744268479014d004e0018999001e1cf400082a3002e12e2008c1ad000606bc195400f8006042a005c73d001300240018049001606e463f400b80062562004c74b001a057484a40078c8a0c82002c4790961000e001809f0009000e07f81010116000c06f806b0009000e08080ff000e004c069800307d2002400786270bbe056c16882db001600b432c820328ea274410e8391074e33bc2368312801f002400180ff03b62742004c00301fe034c080800700220064101947513a208f400484370182008430686af093a3582004c0090006003c009820307d227441cf83510722004407f80d3000e374c04389cf1ac2107c0ec815080330dac00140118012000c07f80d3020200640058011000e197c10c802a8023000c003836b0049002e007800b002100661f4844b25120a641cf89268013004c08080030672003c003801901664b240c08131027e00a40a08009114e2492004c353000e082c00440198046003c00880ff13020012008c0130df61b7c092400380260044043800f0036248c0098011010e003c00180192592001c19985ab0a62057432581470e82422c098813f121614aa00dc0130356021a00cc36506ba06ac6114011807e000e00780ff01a60404003801300321bec37f8003007602cc10240038232001c07f81010116000c098820d0022008c19985e9028a08fa001c6790006002c080873b01fe004c15481cd0286035c0ae83330fc61794a9c8ddb051e15f411984cb021a40c200cc01302ba021c00783330e96010c0fc9094801f004c1328115010e01cc08993a702721ad4007801880130ccc00985310012073400d8193176500be1f2834b07f5002e080800b085500ae003813107d21834009947105360e7c11e83510d5e18e43a385f3191628a2014c01302ba0fa42ef925d00ed008e115810f01fe0404045815300ce189c00380131ac2057424e8deb12960fa4054826f06d21e0c3d484a124ba1bd4011401b836a00ca007c013031a252c0ae40058052003c01780050035003e017800500523f0400781731eed003e009815d001e00a400283691f12019431a800706360cf401582f280373f040c48f9e800b006c01480051eee00d40188f9f000e04c400981671ec20dac09c403586a6097c00d403180363e7c00381311eee004c0b38f610e963f2c09c837500850016002801b09be02b2002c029001e00c408080070cbe086c10c8f890026021c003846b03da00140328fa91f2603fc3138f61006a203c424880d04ea03747e340358c16218c95580cf084100c60038131002610ac01a81008053003c0038013007200bc0208131020200c4014842b006b023c02940298432086c08080ff0c4e00dc31a81cb00ce025c05f8059000e004c070940700fa00a43e687cb06361b5c973815f1092110421f81030b561ee423e82310112221425b81ff09f500c60208039006a003c02c8007007a11ac10d8005280e0864018403d806a00bc020817b205241dc0808039001e016400380e10486009484783070079010601780350082061c8454041807204dc007804100260572020c36906360cf4020821b280d0106070802921a60d0486d402980b2001c0708028806f05ec81c4031800e038403e87cd255641dc8429073006e024401881ff211e1214120841d212100e601c8041003604da020c0130072021c01fc65f000d00e60c28035210203fc0808627038500d60b7802f8036004c0438829000d00a69f28742803702cc003400f9f6a001c00980ff0202003c0598829010d003e0b7817b210e189c829400b811e04da004c0e106ae004c1088a5e800f094c01c800b000e080401480a302ea42e400980872592249400d88bc800f002c01c82010052028c85c8007005e05dc00487a90566003c1fa402f8026002c043800700820402014c10100aa002c01c90b9007e01340238035015e02ac100863d0bca00b4003802f002600143e381ed031e074473a880f05124aac30487b703be000c02582d9092e) (q (ReplayFast.packedGroup 3 0x1600380488007000c96e4001800200140fb40078372001400481e50002000c003877301320024003800d001e00ea004c003000e002400580d10075002e00080050015003e001800e80130024002800107da002e00b81f68013103c003c00503aa000c00b800707da042a003c0030012001c005801701a22a52005c00503a9001e00281d5000a000c00381e5026201242068a450006079c001800b001f06ac55f400b8002000c298873d0ee60efc1c481e9275e2ba2003c00300021dcc206873d06de01fc0088007005e00140008003015604143b9807f0092003c215800b02d5001e1f29383068e001c1a6401186de) (ReplayFast.packedGroup 0 0xe001400080170005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37667 : (runProg 6 (evenMask 217) (s37667,get4 s37667 0) p37667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7020,(R u1 Z3 1)⟩,⟨(R Z960 u20 20),Z4470,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5226 u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6088,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3682,(R (R Z7345 u40 40) u104 104),(R Z166 u20 20)⟩,⟨Z1158,Z4703,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5421,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6392,Z2748,Z2748⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z3946,(R Z7655 u88 88),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1343,Z4850,Z1343,Z1343⟩,⟨Z2187,Z5587,Z2187,Z2187⟩,⟨(R (R Z2892 u88 88) u104 104),Z6578,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z579,(R Z4228 u79 79),(R (R Z7770 u40 40) u104 104),Z579⟩,⟨(R u29 Z1469 29),(R Z4983 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z5734,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3183 u61 61),(R (R (R Z6798 u40 40) u68 68) u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R (R (R Z7151 u40 40) u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4523 u103 103),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1736,(R Z5245 u79 79),Z1736,Z1736⟩,⟨Z2575,(R (R Z6140 u40 40) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z264 14),Z3739,Z7499,(R u14 Z264 14)⟩,⟨(R Z1199 u88 88),Z4746,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1972 u104 104),Z5455,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2775,(R Z6446 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z475,Z4036,(R Z7682 u88 88),Z475⟩,⟨Z1369,Z4874,Z1369,Z1369⟩,⟨Z2215,(R Z5628 u103 103),Z2215,Z2215⟩,⟨(R u60 Z2962 60),(R (R Z6616 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4319,(R (R Z7799 u40 40) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5004 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z5781,Z2382,Z2382⟩,⟨Z3305,(R Z6832 u68 68),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R Z7236 u88 88),(R u1 Z45 1)⟩,⟨Z1095,(R Z4566 u107 107),Z1095,Z1095⟩,⟨Z1789,(R Z5264 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z6202 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z3803,(R Z7565 u64 64),Z308⟩,⟨(R u29 Z1255 29),Z4799,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),(R Z5494 u107 107),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 Z2801 63),Z6496,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z512,(R Z4098 u107 107),(R (R (R Z7711 u40 40) u64 64) u104 104),Z512⟩,⟨Z1401,(R Z4926 u79 79),Z1401,Z1401⟩,⟨Z2279,Z5661,Z2279,Z2279⟩,⟨(R u60 Z3009 60),Z6690,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4356,(R (R Z7815 u40 40) u104 104),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5025,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2482 u104 104),Z5864,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3333,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R (R Z7270 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1128,(R Z4651 u107 107),Z1128,Z1128⟩,⟨Z1838,(R (R (R Z5286 u79 79) u103 103) u107 107),Z1838,Z1838⟩,⟨(R Z2675 u124 124),Z6284,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z353,Z3866,Z7628,Z353⟩,⟨Z1315,Z4827,Z1315,Z1315⟩,⟨Z2159,Z5537,Z2159,Z2159⟩,⟨Z2844,(R (R Z6538 u40 40) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4206 u79 79),Z7737,(R (R Z563 u79 79) u107 107)⟩,⟨(R u60 Z1426 60),(R Z4960 u107 107),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z5711 u107 107),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3067 60),(R (R (R Z6756 u40 40) u68 68) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z908,Z4422,Z908,Z908⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5208 u79 79),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R (R Z6882 u64 64) u68 68),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R (R Z7087 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u84 Z970 84),Z4486,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5230 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6096,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3708,(R Z7369 u64 64),(R Z218 u13 13)⟩,⟨Z1170,Z4716,Z1170,Z1170⟩,⟨Z1943,Z5433,Z1943,Z1943⟩,⟨Z2754,(R Z6402 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z3984 u79 79),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1348,Z4854,Z1348,Z1348⟩,⟨Z2197,Z5601,Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z6592,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4233 u79 79),(R (R Z7774 u40 40) u104 104),(R u16 Z584 16)⟩,⟨(R u29 Z1477 29),Z4987,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z5741 u107 107),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3202,(R (R (R Z6810 u40 40) u68 68) u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,(R (R Z7180 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z1042,(R Z4531 u107 107),Z1042,Z1042⟩,⟨Z1752,(R (R Z5250 u79 79) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2579 49),Z6156,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3759,(R (R Z7514 u40 40) u104 104),Z276⟩,⟨Z1209,(R Z4770 u79 79),Z1209,Z1209⟩,⟨(R Z1976 u104 104),(R Z5465 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2780,(R Z6458 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z488,(R Z4055 u79 79),(R (R Z7686 u64 64) u88 88),Z488⟩,⟨Z1380,Z4885,Z1380,Z1380⟩,⟨(R u60 Z2245 60),Z5634,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2989,(R (R Z6624 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z750 u13 13),Z4330,(R (R Z7803 u40 40) u104 104),(R Z750 u13 13)⟩,⟨(R u93 Z1498 93),Z5008,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z5809,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R (R Z6840 u40 40) u68 68) u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z7243,(R u65 Z69 65)⟩,⟨Z1105,Z4576,Z1105,Z1105⟩,⟨(R Z1815 u107 107),(R Z5270 u79 79),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2617 113),Z6222,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z316,Z3817,(R (R Z7577 u64 64) u88 88),Z316⟩,⟨Z1278,Z4803,Z1278,Z1278⟩,⟨(R u109 Z2128 109),Z5501,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z2805 63),(R (R Z6504 u40 40) u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z524,Z4104,Z7716,Z524⟩,⟨Z1408,(R Z4930 u79 79),Z1408,Z1408⟩,⟨(R (R Z2289 u107 107) u124 124),Z5670,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6698 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4374,Z7821,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5032 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5974 u68 68),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3341,(R (R (R Z6860 u40 40) u68 68) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z7286 u64 64),(R u65 Z126 65)⟩,⟨Z1140,Z4666,Z1140,Z1140⟩,⟨Z1852,(R (R Z5292 u79 79) u107 107),Z1852,Z1852⟩,⟨(R u49 Z2688 49),(R Z6354 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3875,(R (R (R Z7635 u40 40) u88 88) u104 104),(R u16 Z358 16)⟩,⟨Z1322,Z4831,Z1322,Z1322⟩,⟨Z2166,(R Z5545 u107 107),Z2166,Z2166⟩,⟨(R Z2862 u64 64),Z6552,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z567,(R Z4211 u79 79),(R (R Z7743 u40 40) u104 104),Z567⟩,⟨Z1440,Z4968,Z1440,Z1440⟩,⟨(R u109 Z2317 109),(R Z5717 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6761 u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4438 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),(R Z5212 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6054 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R (R Z6951 u40 40) u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7116 u88 88),(R u1 Z18 1)⟩,⟨Z980,Z4495,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5236 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6118,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R (R Z7373 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1190,Z4738,Z1190,Z1190⟩,⟨Z1949,Z5439,Z1949,Z1949⟩,⟨Z2763,(R (R Z6418 u40 40) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z447 65),Z4000,(R (R (R Z7665 u40 40) u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1355,(R Z4860 u103 103),Z1355,Z1355⟩,⟨Z2204,Z5606,Z2204,Z2204⟩,⟨(R u113 Z2939 113),(R Z6600 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z601,(R Z4238 u79 79),Z7778,Z601⟩,⟨(R u93 Z1486 93),Z4993,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5764 u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3208,(R (R Z6820 u68 68) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z7185,Z35⟩,⟨(R u29 Z1056 29),Z4536,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1759,(R Z5254 u79 79),Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z6172,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z289,Z3767,(R (R Z7539 u40 40) u104 104),Z289⟩,⟨Z1216,(R Z4774 u79 79),Z1216,Z1216⟩,⟨(R Z1998 u40 40),Z5469,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2784,(R Z6468 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z500,Z4070,(R Z7696 u64 64),Z500⟩,⟨Z1385,(R Z4892 u107 107),Z1385,Z1385⟩,⟨(R u60 Z2252 60),Z5643,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z2994 u124 124),Z6646,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4336,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u29 Z1502 29),(R Z5015 u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5828 u103 103),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3316 u124 124),(R Z6844 u68 68),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z7254,Z88⟩,⟨Z1114,Z4604,Z1114,Z1114⟩,⟨Z1821,(R Z5275 u79 79),Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z6238,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z329,Z3829,(R Z7604 u64 64),Z329⟩,⟨(R u93 Z1292 93),Z4809,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z5521,Z2145,Z2145⟩,⟨(R (R Z2834 u103 103) u127 127),Z6520,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z534,Z4114,Z7728,Z534⟩,⟨Z1412,(R Z4935 u79 79),Z1412,Z1412⟩,⟨(R Z2294 u124 124),Z5688,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z6712 u64 64),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4392 u103 103),(R Z7839 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5038,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),(R Z5994 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3355,(R Z6864 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,Z7323,(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z4679 u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5298 u79 79) u107 107),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2714 113),Z6368,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z3879,(R Z7641 u88 88),Z365⟩,⟨Z1329,Z4836,Z1329,Z1329⟩,⟨Z2176,Z5554,Z2176,Z2176⟩,⟨Z2868,Z6560,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z571 16),(R Z4215 u79 79),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u16 Z571 16)⟩,⟨Z1445,(R Z4973 u107 107),Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z5723,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6767 u68 68) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z928,(R Z4448 u107 107),Z928,Z928⟩,⟨(R u16 Z1620 16),(R (R Z5216 u79 79) u107 107),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2518 113),Z6064,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,(R (R Z7001 u40 40) u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R Z7146 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z1024 84),Z4506,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1723,(R Z5240 u79 79),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6130,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3733,Z7381,(R u14 Z256 14)⟩,⟨(R Z1195 u88 88),Z4742,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,(R Z5448 u107 107),Z1967,Z1967⟩,⟨Z2771,Z6434,Z2771,Z2771⟩⟩,⟨⟨(R u14 Z460 14),Z4021,(R Z7671 u88 88),(R u14 Z460 14)⟩,⟨Z1359,Z4866,Z1359,Z1359⟩,⟨Z2211,Z5620,Z2211,Z2211⟩,⟨(R u60 Z2950 60),(R (R Z6608 u40 40) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4247 u79 79),Z7792,(R Z615 u68 68)⟩,⟨(R u93 Z1490 93),Z4998,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z5772,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6826 u68 68) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R (R Z7219 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4555,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,(R (R Z5260 u79 79) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6190,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3793,(R (R Z7543 u40 40) u104 104),(R Z297 u78 78)⟩,⟨(R Z1224 u20 20),(R (R Z4778 u79 79) u107 107),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2002 u40 40),Z5476,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2789 63),(R Z6484 u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z508 u78 78),Z4083,(R (R Z7705 u40 40) u104 104),(R Z508 u78 78)⟩,⟨Z1394,(R Z4922 u79 79),Z1394,Z1394⟩,⟨(R u60 Z2258 60),(R Z5655 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4347 u107 107),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5021 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2435,Z5845,Z2435,Z2435⟩,⟨Z3320,(R Z6850 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R Z7266 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1119,(R (R Z4627 u103 103) u107 107),Z1119,Z1119⟩,⟨Z1828,(R Z5280 u79 79),Z1828,Z1828⟩,⟨(R u84 Z2664 84),Z6258,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z349 u103 103),Z3859,(R (R Z7608 u40 40) u104 104),(R Z349 u103 103)⟩,⟨Z1307,(R Z4818 u103 103),Z1307,Z1307⟩,⟨Z2154,Z5532,Z2154,Z2154⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6530 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4199 u79 79),(R (R Z7733 u40 40) u104 104),(R Z559 u79 79)⟩,⟨(R u60 Z1417 60),Z4956,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2302 45),Z5700,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3060 60),(R Z6748 u68 68),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z883,Z4404,(R Z7851 u64 64),Z883⟩,⟨(R u29 Z1564 29),(R Z5045 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z6016 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3370,(R Z6872 u68 68),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3675,(R Z7336 u88 88),(R Z162 u20 20)⟩,⟨Z1152,Z4694,Z1152,Z1152⟩,⟨(R u45 Z1873 45),(R Z5305 u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z6378,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z3883,(R Z7645 u88 88),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1336,(R Z4843 u107 107),Z1336,Z1336⟩,⟨Z2183,(R Z5572 u107 107),Z2183,Z2183⟩,⟨(R Z2888 u88 88),(R Z6568 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z575,(R (R Z4223 u79 79) u103 103),Z7752,Z575⟩,⟨(R u84 Z1453 84),Z4979,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2325 109),(R Z5728 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6772 u68 68),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z954,Z4454,Z954,Z954⟩,⟨Z1645,(R Z5222 u79 79),Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z6074,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R (R Z7012 u40 40) u104 104),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7030 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z967 84),Z4476,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5227 u79 79) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6090,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3684,Z7349,(R Z167 u20 20)⟩,⟨Z1160,Z4704,Z1160,Z1160⟩,⟨(R Z1920 u103 103),Z5422,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6394,Z2749,Z2749⟩⟩,⟨⟨Z406,Z3976,(R Z7658 u88 88),Z406⟩,⟨Z1344,(R Z4851 u103 103),Z1344,Z1344⟩,⟨Z2188,Z5593,Z2188,Z2188⟩,⟨Z2893,Z6586,Z2893,Z2893⟩⟩,⟨⟨Z580,(R (R Z4230 u79 79) u107 107),(R (R Z7771 u40 40) u104 104),Z580⟩,⟨(R u29 Z1470 29),Z4984,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z5736,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,(R Z6802 u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,Z7168,(R u65 Z27 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z4524 u103 103),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1737,(R Z5247 u79 79),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6142,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3741,(R (R (R Z7504 u40 40) u88 88) u104 104),(R u14 Z265 14)⟩,⟨Z1203,Z4747,Z1203,Z1203⟩,⟨(R Z1973 u104 104),(R Z5458 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2776,(R Z6448 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z476 14),Z4043,(R Z7683 u88 88),(R u14 Z476 14)⟩,⟨Z1370,(R Z4879 u103 103),Z1370,Z1370⟩,⟨Z2242,(R Z5630 u103 103),Z2242,Z2242⟩,⟨Z2965,(R (R Z6618 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4320,(R (R Z7800 u40 40) u104 104),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1495 93),Z5005,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z5784,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3306,(R Z6834 u68 68),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R (R Z7237 u64 64) u88 88),(R u65 Z66 65)⟩,⟨Z1096,(R Z4567 u107 107),Z1096,Z1096⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5266 u79 79),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2614 113),(R (R Z6204 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,Z3811,(R Z7566 u64 64),Z309⟩,⟨(R u29 Z1260 29),Z4800,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2096 45),(R Z5495 u107 107),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u63 Z2802 63),Z6498,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z518,(R Z4099 u107 107),Z7712,Z518⟩,⟨Z1404,(R Z4927 u79 79),Z1404,Z1404⟩,⟨Z2281,(R Z5664 u103 103),Z2281,Z2281⟩,⟨Z3015,Z6692,Z3015,Z3015⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4362,(R (R (R Z7816 u40 40) u64 64) u104 104),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 Z1527 93),Z5027,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5954 u68 68),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3335,(R (R (R Z6857 u40 40) u68 68) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R (R (R Z7271 u40 40) u64 64) u104 104),(R u1 Z103 1)⟩,⟨Z1131,(R Z4652 u107 107),Z1131,Z1131⟩,⟨(R Z1839 u40 40),(R (R Z5287 u79 79) u103 103),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2681,Z6286,Z2681,Z2681⟩⟩,⟨⟨Z354,Z3868,Z7630,Z354⟩,⟨Z1316,Z4828,Z1316,Z1316⟩,⟨Z2162,Z5538,Z2162,Z2162⟩,⟨Z2847,(R (R Z6540 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4207 u79 79),(R Z7740 u64 64),(R (R Z564 u79 79) u107 107)⟩,⟨(R u60 Z1429 60),Z4961,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z5712,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3068 60),(R Z6757 u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4426,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5209 u79 79),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2511 113),Z6038,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,(R (R Z6893 u40 40) u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R (R (R Z7110 u40 40) u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u84 Z971 84),(R Z4490 u107 107),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5231 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6102,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R (R Z7370 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1172,(R Z4734 u79 79),Z1172,Z1172⟩,⟨(R Z1945 u40 40),Z5434,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2757,Z6408,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z3991,(R (R (R Z7662 u40 40) u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1349,Z4855,Z1349,Z1349⟩,⟨Z2198,(R Z5602 u107 107),Z2198,Z2198⟩,⟨(R u113 Z2928 113),Z6594,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z585,(R Z4234 u79 79),(R (R (R Z7775 u40 40) u64 64) u104 104),Z585⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4989,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2335 45),Z5743,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3205,(R Z6814 u68 68),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,Z7181,(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z4532 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,(R Z5251 u79 79),Z1753,Z1753⟩,⟨(R u49 Z2586 49),Z6162,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z277,Z3762,Z7520,Z277⟩,⟨Z1210,(R Z4771 u79 79),Z1210,Z1210⟩,⟨Z1989,Z5466,Z1989,Z1989⟩,⟨Z2781,(R Z6460 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z489,(R Z4056 u79 79),(R (R Z7687 u64 64) u88 88),Z489⟩,⟨Z1382,Z4887,Z1382,Z1382⟩,⟨Z2246,Z5636,Z2246,Z2246⟩,⟨Z2990,(R (R (R Z6626 u40 40) u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4331,(R (R Z7804 u40 40) u104 104),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1499 93),Z5010,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),(R Z5818 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6841 u68 68),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7244,(R u65 Z70 65)⟩,⟨Z1107,Z4583,Z1107,Z1107⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5271 u79 79) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2628,Z6228,Z2628,Z2628⟩⟩,⟨⟨Z320,Z3823,(R (R Z7589 u40 40) u104 104),Z320⟩,⟨(R u93 Z1281 93),Z4804,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u107 107),(R Z5513 u103 103),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u63 Z2807 63),Z6508,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z531,Z4106,Z7720,Z531⟩,⟨Z1409,(R (R Z4931 u79 79) u107 107),Z1409,Z1409⟩,⟨(R (R Z2291 u107 107) u124 124),Z5675,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z6702,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4375,Z7828,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R Z5034 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5982 u68 68) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3351,(R (R (R Z6861 u40 40) u68 68) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,Z7290,(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z4668,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,(R Z5293 u79 79),Z1858,Z1858⟩,⟨(R Z2705 u61 61),Z6358,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z359,Z3876,(R Z7638 u88 88),Z359⟩,⟨Z1323,(R Z4832 u107 107),Z1323,Z1323⟩,⟨Z2170,Z5546,Z2170,Z2170⟩,⟨(R (R Z2864 u40 40) u64 64),Z6554,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z568,(R Z4212 u79 79),(R (R Z7744 u40 40) u104 104),Z568⟩,⟨(R u84 Z1441 84),Z4969,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),Z5718,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6762 u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),Z4442,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5213 u79 79),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2515 113),Z6058,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R (R (R Z6974 u40 40) u88 88) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z7129 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z988,Z4496,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5237 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6122 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R (R Z7374 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1191,Z4739,Z1191,Z1191⟩,⟨Z1956,Z5441,Z1956,Z1956⟩,⟨Z2764,(R (R Z6420 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z452 65),Z4004,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1356,(R Z4862 u107 107),Z1356,Z1356⟩,⟨Z2205,Z5608,Z2205,Z2205⟩,⟨Z2942,(R (R Z6602 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z607,(R Z4239 u79 79),Z7780,Z607⟩,⟨(R u93 Z1487 93),(R Z4994 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5766 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3209,(R (R (R (R Z6821 u40 40) u68 68) u88 88) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R (R Z7207 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4539,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1760,(R Z5256 u79 79),Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z6178,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3769,(R (R Z7540 u40 40) u104 104),(R Z294 u78 78)⟩,⟨Z1217,(R Z4775 u79 79),Z1217,Z1217⟩,⟨(R Z1999 u40 40),Z5471,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2785,(R Z6470 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z501,Z4074,(R (R Z7697 u40 40) u104 104),Z501⟩,⟨Z1388,Z4894,Z1388,Z1388⟩,⟨(R u60 Z2254 60),Z5645,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2995 u124 124),Z6648,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4338 u103 103),(R (R Z7808 u40 40) u104 104),(R u16 Z782 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5016,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2397 45),(R Z5830 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3317,(R (R Z6847 u64 64) u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R (R Z7257 u40 40) u104 104),(R u1 Z89 1)⟩,⟨Z1116,Z4608,Z1116,Z1116⟩,⟨Z1822,(R (R Z5277 u79 79) u103 103),Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z6242,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z332,Z3830,(R (R Z7605 u40 40) u104 104),Z332⟩,⟨(R u93 Z1293 93),Z4811,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R Z5524 u103 103),Z2150,Z2150⟩,⟨(R Z2835 u127 127),Z6524,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z536,Z4116,(R Z7729 u64 64),Z536⟩,⟨Z1413,Z4952,Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R Z5693 u107 107),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),(R (R (R Z6723 u40 40) u68 68) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4394,Z7840,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5040,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),(R (R (R Z5998 u40 40) u68 68) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3357,(R Z6865 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3652,(R (R Z7324 u40 40) u104 104),(R Z139 u68 68)⟩,⟨(R Z1147 u88 88),(R Z4686 u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5299 u79 79) u107 107),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6370 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3880,(R (R Z7642 u64 64) u88 88),(R u16 Z367 16)⟩,⟨Z1330,Z4838,Z1330,Z1330⟩,⟨Z2177,(R (R Z5560 u103 103) u107 107),Z2177,Z2177⟩,⟨Z2871,Z6562,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z572 16),(R Z4216 u79 79),Z7748,(R u16 Z572 16)⟩,⟨(R u84 Z1447 84),Z4974,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),(R Z5725 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6768 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z934,Z4450,Z934,Z934⟩,⟨(R u16 Z1623 16),(R Z5217 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2519 113),Z6066,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,Z7002,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R (R Z7148 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u84 Z1030 84),Z4508,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1727,(R (R Z5241 u79 79) u107 107),Z1727,Z1727⟩,⟨(R u113 Z2556 113),Z6132,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3735,Z7386,(R u14 Z261 14)⟩,⟨(R Z1196 u88 88),(R Z4743 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,Z5449,Z1968,Z1968⟩,⟨Z2772,Z6440,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z465 14),(R Z4028 u107 107),(R (R Z7672 u64 64) u88 88),(R u14 Z465 14)⟩,⟨Z1360,Z4869,Z1360,Z1360⟩,⟨Z2212,Z5621,Z2212,Z2212⟩,⟨(R u60 Z2958 60),(R (R Z6610 u40 40) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4248 u79 79),(R Z7796 u64 64),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1491 93),Z5000,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z5774 u107 107),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6827 u68 68) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R (R (R Z7230 u40 40) u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4556,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R Z5261 u79 79),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6194,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3794,(R (R Z7544 u40 40) u104 104),(R Z298 u78 78)⟩,⟨(R Z1226 u20 20),(R Z4779 u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2003,Z5479,Z2003,Z2003⟩,⟨(R u63 Z2795 63),(R Z6486 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z509,(R Z4090 u103 103),(R (R Z7706 u40 40) u104 104),Z509⟩,⟨Z1395,(R Z4923 u79 79),Z1395,Z1395⟩,⟨(R u60 Z2259 60),(R Z5657 u107 107),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6666,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4350,(R (R Z7812 u40 40) u104 104),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1507 29),Z5022,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5848,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3327,(R Z6851 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R (R Z7267 u40 40) u104 104),(R u1 Z99 1)⟩,⟨Z1120,(R Z4631 u103 103),Z1120,Z1120⟩,⟨Z1832,(R Z5281 u79 79),Z1832,Z1832⟩,⟨(R u84 Z2667 84),(R (R Z6262 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3860,(R (R Z7610 u40 40) u104 104),(R (R Z350 u79 79) u103 103)⟩,⟨Z1309,(R Z4820 u107 107),Z1309,Z1309⟩,⟨Z2156,Z5533,Z2156,Z2156⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6532 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4200 u79 79),Z7734,(R (R Z560 u79 79) u107 107)⟩,⟨(R u60 Z1420 60),Z4957,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2303 45),Z5708,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3061 60),(R Z6751 u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4406,(R Z7852 u64 64),(R Z904 u20 20)⟩,⟨(R u29 Z1565 29),Z5047,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z6020 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R (R Z6877 u64 64) u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z163,Z3677,(R Z7338 u88 88),Z163⟩,⟨Z1154,Z4695,Z1154,Z1154⟩,⟨(R u45 Z1879 45),(R Z5308 u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2737,Z6382,Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3884,(R (R Z7651 u64 64) u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1337,Z4844,Z1337,Z1337⟩,⟨Z2184,(R Z5573 u107 107),Z2184,Z2184⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6570 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4224 u79 79) u103 103),(R Z7753 u64 64),(R u16 Z576 16)⟩,⟨(R u84 Z1456 84),Z4980,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2326 109),(R Z5730 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6774 u68 68),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4455,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5223 u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6078,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z7013 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7032,(R u1 Z6 1)⟩,⟨(R u84 Z968 84),Z4480,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5228 u79 79),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6092,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3688,(R (R Z7354 u40 40) u104 104),Z194⟩,⟨Z1161,Z4714,Z1161,Z1161⟩,⟨Z1924,Z5426,Z1924,Z1924⟩,⟨Z2750,(R Z6398 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),(R Z3982 u79 79),(R (R Z7659 u64 64) u88 88),(R u1 Z408 1)⟩,⟨Z1345,Z4852,Z1345,Z1345⟩,⟨Z2191,Z5594,Z2191,Z2191⟩,⟨(R u49 Z2895 49),Z6588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4231 u79 79) u107 107),(R (R Z7772 u40 40) u104 104),(R u16 Z582 16)⟩,⟨(R u29 Z1473 29),(R Z4985 u107 107),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z5738 u107 107),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,(R (R Z6805 u64 64) u68 68),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7172 u64 64),(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4528,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1749,(R Z5248 u79 79),Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z6146,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3756,(R Z7508 u88 88),(R u14 Z267 14)⟩,⟨Z1204,Z4749,Z1204,Z1204⟩,⟨(R Z1974 u104 104),Z5459,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2777,(R Z6452 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z478 14),Z4044,(R (R Z7684 u64 64) u88 88),(R u14 Z478 14)⟩,⟨Z1374,(R Z4883 u107 107),Z1374,Z1374⟩,⟨Z2243,(R Z5632 u107 107),Z2243,Z2243⟩,⟨Z2978,(R (R Z6620 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4322,(R (R Z7801 u40 40) u104 104),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1496 93),(R Z5006 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R Z5802 u107 107),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3310,(R (R Z6838 u64 64) u68 68),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R (R Z7240 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1099,(R Z4568 u107 107),Z1099,Z1099⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5268 u79 79),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2615 113),Z6210,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z310,Z3813,(R (R (R Z7570 u40 40) u88 88) u104 104),Z310⟩,⟨(R u29 Z1261 29),Z4801,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2115 109),(R Z5497 u107 107),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2803,Z6500,Z2803,Z2803⟩⟩,⟨⟨Z519,(R Z4100 u107 107),Z7714,Z519⟩,⟨Z1406,(R Z4928 u79 79),Z1406,Z1406⟩,⟨Z2283,Z5667,Z2283,Z2283⟩,⟨(R u63 Z3018 63),Z6694,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 Z794 16),Z4364,(R (R (R Z7817 u40 40) u64 64) u104 104),(R u16 Z794 16)⟩,⟨(R u93 Z1528 93),(R (R Z5030 u103 103) u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),(R Z5962 u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3337,(R (R (R Z6858 u40 40) u68 68) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7281,(R u1 Z104 1)⟩,⟨Z1138,Z4656,Z1138,Z1138⟩,⟨Z1846,(R (R Z5288 u79 79) u103 103),Z1846,Z1846⟩,⟨(R u49 Z2682 49),Z6288,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3873,(R Z7631 u64 64),(R u16 Z355 16)⟩,⟨Z1317,Z4829,Z1317,Z1317⟩,⟨Z2164,Z5540,Z2164,Z2164⟩,⟨Z2853,Z6544,Z2853,Z2853⟩⟩,⟨⟨Z565,(R Z4208 u79 79),(R (R Z7741 u40 40) u104 104),Z565⟩,⟨(R u60 Z1432 60),Z4962,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),Z5713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3072 60),(R Z6759 u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u84 Z921 84),Z4434,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1580 93),(R Z5210 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,Z6897,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7114 u88 88),(R u1 Z11 1)⟩,⟨(R u84 Z972 84),(R Z4492 u107 107),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5233 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6106,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R (R Z7371 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1174,Z4736,Z1174,Z1174⟩,⟨(R Z1946 u40 40),Z5436,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2758,Z6410,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z441 65),Z3992,(R (R (R Z7663 u40 40) u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1353,Z4857,Z1353,Z1353⟩,⟨Z2199,Z5603,Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z6596,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,(R Z4235 u79 79),Z7776,Z594⟩,⟨(R u93 Z1484 93),Z4991,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5745,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3206,(R (R Z6818 u68 68) u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,Z7183,(R u65 Z32 65)⟩,⟨(R u29 Z1050 29),Z4534,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1755,(R (R Z5252 u79 79) u107 107),Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z6166 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3763,(R (R Z7523 u40 40) u104 104),Z285⟩,⟨Z1211,(R Z4772 u79 79),Z1211,Z1211⟩,⟨Z1994,(R Z5467 u107 107),Z1994,Z1994⟩,⟨Z2782,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z495,Z4062,(R (R Z7689 u40 40) u104 104),Z495⟩,⟨Z1383,(R Z4889 u107 107),Z1383,Z1383⟩,⟨(R u60 Z2248 60),(R Z5638 u107 107),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2991,(R (R (R Z6628 u40 40) u64 64) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4332,(R (R Z7805 u40 40) u104 104),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1500,Z5012,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5823 u103 103) u107 107),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3314 u127 127),(R Z6842 u68 68),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,Z7246,(R u65 Z71 65)⟩,⟨Z1108,Z4584,Z1108,Z1108⟩,⟨Z1818,(R Z5272 u79 79),Z1818,Z1818⟩,⟨(R u60 Z2639 60),(R Z6230 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z321,Z3826,(R (R Z7597 u40 40) u104 104),Z321⟩,⟨(R u93 Z1286 93),Z4806,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5516,Z2136,Z2136⟩,⟨Z2817,Z6512,Z2817,Z2817⟩⟩,⟨⟨Z532,Z4107,Z7721,Z532⟩,⟨Z1410,(R Z4932 u79 79),Z1410,Z1410⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z5681 u103 103) u107 107),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R (R Z3049 u107 107) u124 124),Z6704,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4382,Z7830,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5036 u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z5988 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R (R (R (R Z6862 u40 40) u64 64) u68 68) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R Z7291 u64 64),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R Z4675 u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1865 u104 104),(R Z5294 u79 79),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),Z6362,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3877,(R Z7639 u88 88),(R u16 Z361 16)⟩,⟨Z1327,Z4833,Z1327,Z1327⟩,⟨Z2174,Z5547,Z2174,Z2174⟩,⟨(R (R Z2865 u40 40) u64 64),Z6556,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z569,(R Z4213 u79 79),(R (R Z7745 u40 40) u104 104),Z569⟩,⟨Z1442,Z4970,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z5720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6765 u68 68),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),Z4444,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,(R (R Z5214 u79 79) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6060,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,(R Z6980 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7137 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z4498,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5238 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6126,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3722,(R (R Z7375 u40 40) u104 104),Z244⟩,⟨Z1193,Z4740,Z1193,Z1193⟩,⟨Z1957,Z5444,Z1957,Z1957⟩,⟨Z2768,Z6424,Z2768,Z2768⟩⟩,⟨⟨Z455,Z4006,(R Z7668 u88 88),Z455⟩,⟨Z1357,Z4863,Z1357,Z1357⟩,⟨Z2209,Z5612,Z2209,Z2209⟩,⟨Z2946,(R (R Z6604 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4240 u79 79),(R Z7781 u64 64),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1488 93),(R Z4996 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z5769,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6822 u68 68) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,Z7212,(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4540,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,(R Z5258 u79 79),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6182,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R (R Z7541 u40 40) u104 104),(R Z295 u78 78)⟩,⟨Z1221,(R (R Z4776 u79 79) u103 103),Z1221,Z1221⟩,⟨(R Z2000 u40 40),Z5474,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2786,(R Z6478 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z506 u78 78),Z4078,Z7703,(R Z506 u78 78)⟩,⟨Z1389,Z4896,Z1389,Z1389⟩,⟨(R u60 Z2256 60),Z5648,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2996 u124 124),Z6658,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4342,(R (R Z7809 u40 40) u104 104),(R u16 Z783 16)⟩,⟨(R u29 Z1504 29),Z5017,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5839 u107 107),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3318,(R (R (R Z6848 u40 40) u68 68) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,Z7263,(R u1 Z90 1)⟩,⟨Z1117,Z4616,Z1117,Z1117⟩,⟨Z1826,(R Z5278 u79 79),Z1826,Z1826⟩,⟨Z2660,Z6254,Z2660,Z2660⟩⟩,⟨⟨(R Z347 u79 79),Z3854,(R (R Z7606 u40 40) u104 104),(R Z347 u79 79)⟩,⟨(R u93 Z1299 93),Z4815,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z5527,Z2151,Z2151⟩,⟨(R Z2836 u103 103),Z6526,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z541,(R Z4194 u79 79),Z7730,Z541⟩,⟨Z1414,Z4953,Z1414,Z1414⟩,⟨(R u45 Z2298 45),(R Z5694 u107 107),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3055 60),(R (R (R Z6740 u40 40) u68 68) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4399 u107 107),(R Z7847 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5042 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z6000 u40 40) u68 68) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,(R Z6867 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z150,Z3671,(R Z7334 u88 88),Z150⟩,⟨Z1148,(R Z4687 u107 107),Z1148,Z1148⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5301 u79 79) u107 107),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z6372 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3881,(R Z7643 u88 88),(R u16 Z370 16)⟩,⟨Z1333,Z4839,Z1333,Z1333⟩,⟨Z2178,(R Z5561 u103 103),Z2178,Z2178⟩,⟨Z2877,Z6564,Z2877,Z2877⟩⟩,⟨⟨Z573,(R Z4219 u79 79),Z7749,Z573⟩,⟨(R u84 Z1450 84),Z4975,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),(R (R Z5726 u103 103) u107 107),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6770 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z936,Z4451,Z936,Z936⟩,⟨(R Z1628 u64 64),(R Z5218 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6070 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3458,(R Z7008 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R (R Z7149 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4515,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1734,(R Z5242 u79 79),Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6134,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3737,(R Z7397 u64 64),(R u14 Z262 14)⟩,⟨(R Z1197 u88 88),Z4744,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,Z5452,Z1969,Z1969⟩,⟨Z2773,Z6442,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z471 14),Z4030,(R Z7679 u88 88),(R u14 Z471 14)⟩,⟨Z1362,Z4871,Z1362,Z1362⟩,⟨Z2213,Z5623,Z2213,Z2213⟩,⟨(R u60 Z2959 60),(R (R Z6612 u40 40) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4314,(R (R Z7797 u40 40) u104 104),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1492 93),Z5002,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R Z5777 u107 107),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R Z7233 u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R Z4558 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1770,(R (R Z5262 u79 79) u107 107),Z1770,Z1770⟩,⟨(R u113 Z2605 113),Z6196,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3799,(R (R (R Z7545 u40 40) u64 64) u104 104),(R Z299 u78 78)⟩,⟨(R Z1227 u20 20),(R Z4780 u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2083,(R Z5483 u103 103),Z2083,Z2083⟩,⟨(R u63 Z2796 63),(R Z6488 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4094,(R (R Z7708 u40 40) u104 104),(R Z510 u78 78)⟩,⟨Z1396,(R Z4924 u79 79),Z1396,Z1396⟩,⟨(R u60 Z2261 60),Z5658,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6676,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4352,(R (R Z7813 u40 40) u104 104),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5023 u107 107),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2467,(R Z5853 u107 107),Z2467,Z2467⟩,⟨Z3328,(R Z6852 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R (R Z7268 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1121,(R Z4632 u103 103),Z1121,Z1121⟩,⟨Z1833,(R Z5283 u79 79),Z1833,Z1833⟩,⟨(R u84 Z2670 84),(R (R Z6264 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3861,(R (R (R Z7611 u40 40) u64 64) u104 104),(R (R Z351 u79 79) u103 103)⟩,⟨Z1310,Z4821,Z1310,Z1310⟩,⟨Z2157,(R Z5534 u103 103),Z2157,Z2157⟩,⟨Z2840,Z6534,Z2840,Z2840⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4202 u79 79),Z7735,(R (R Z561 u79 79) u107 107)⟩,⟨(R u60 Z1423 60),(R Z4958 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2306 45),(R Z5709 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3062 60),(R Z6753 u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4408,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5049,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z6878 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3679,(R Z7339 u88 88),(R Z164 u20 20)⟩,⟨Z1155,Z4696,Z1155,Z1155⟩,⟨(R u45 Z1886 45),Z5418,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2738,Z6386,Z2738,Z2738⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3885,(R (R (R Z7652 u40 40) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1341,Z4845,Z1341,Z1341⟩,⟨Z2185,Z5577,Z2185,Z2185⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6572 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4226 u79 79),(R Z7762 u64 64),(R u16 Z577 16)⟩,⟨(R Z1462 u124 124),Z4981,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2328 109),(R Z5732 u107 107),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6776 u68 68),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4462,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u88 88),(R Z5224 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z6082,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R (R Z7014 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,(R (R Z7045 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u84 Z969 84),(R Z4482 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5229 u79 79) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6094,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R (R Z7362 u40 40) u104 104),(R u1 Z195 1)⟩,⟨Z1167,Z4715,Z1167,Z1167⟩,⟨Z1930,Z5427,Z1930,Z1930⟩,⟨Z2753,(R Z6400 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z421 1),(R Z3983 u79 79),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u1 Z421 1)⟩,⟨Z1347,(R Z4853 u107 107),Z1347,Z1347⟩,⟨Z2193,Z5598,Z2193,Z2193⟩,⟨(R u113 Z2921 113),Z6590,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4232 u79 79) u107 107),(R (R Z7773 u40 40) u104 104),(R u16 Z583 16)⟩,⟨(R u29 Z1474 29),Z4986,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5739 u107 107),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3199,(R Z6809 u68 68),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,Z7177,(R u65 Z29 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4530 u107 107),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1751,(R Z5249 u79 79),Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6154,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3758,(R (R Z7511 u64 64) u88 88),Z270⟩,⟨Z1205,(R Z4769 u79 79),Z1205,Z1205⟩,⟨Z1975,Z5460,Z1975,Z1975⟩,⟨Z2778,(R Z6456 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z483,(R Z4054 u79 79),(R Z7685 u88 88),Z483⟩,⟨Z1375,Z4884,Z1375,Z1375⟩,⟨Z2244,Z5633,Z2244,Z2244⟩,⟨Z2979,(R (R Z6622 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z729 16),Z4324,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u16 Z729 16)⟩,⟨(R u93 Z1497 93),Z5007,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5807,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6839 u68 68),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3586,Z7241,(R u65 Z68 65)⟩,⟨Z1102,Z4572,Z1102,Z1102⟩,⟨(R Z1814 u103 103),(R (R Z5269 u79 79) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6218,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z315,Z3816,(R Z7576 u88 88),Z315⟩,⟨(R u29 Z1267 29),Z4802,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z5499,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z2804 63),(R (R Z6502 u40 40) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z522,Z4103,Z7715,Z522⟩,⟨Z1407,(R (R Z4929 u79 79) u103 103),Z1407,Z1407⟩,⟨Z2286,Z5668,Z2286,Z2286⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z6696,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z802 16),Z4370,Z7820,(R u16 Z802 16)⟩,⟨(R u93 Z1530 93),(R Z5031 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5966 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3339,(R (R (R Z6859 u40 40) u68 68) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,Z7284,(R u65 Z125 65)⟩,⟨Z1139,Z4659,Z1139,Z1139⟩,⟨Z1847,(R (R Z5290 u79 79) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2687 49),Z6350,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z356,Z3874,(R Z7632 u64 64),Z356⟩,⟨Z1321,(R Z4830 u103 103),Z1321,Z1321⟩,⟨Z2165,(R Z5543 u103 103),Z2165,Z2165⟩,⟨(R (R Z2861 u40 40) u64 64),Z6546,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4210 u79 79),(R (R Z7742 u40 40) u104 104),(R u16 Z566 16)⟩,⟨(R Z1434 u20 20),Z4964,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2316 109),Z5715,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6760 u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4436,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1581 93),(R Z5211 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6050,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z6899,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7115 u88 88),(R u1 Z12 1)⟩,⟨Z979,Z4494,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5235 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6114,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R (R Z7372 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1186,Z4737,Z1186,Z1186⟩,⟨(R Z1948 u40 40),Z5438,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2762,Z6414,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),Z3997,(R (R (R Z7664 u40 40) u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1354,Z4859,Z1354,Z1354⟩,⟨Z2203,Z5604,Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R Z6598 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z595,(R Z4236 u79 79),Z7777,Z595⟩,⟨(R u93 Z1485 93),Z4992,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z5763 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,(R (R Z6819 u68 68) u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7184,(R u65 Z34 65)⟩,⟨(R u29 Z1051 29),Z4535,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1756,(R Z5253 u79 79),Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6170,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z3765,(R (R Z7531 u40 40) u104 104),Z286⟩,⟨Z1215,(R Z4773 u79 79),Z1215,Z1215⟩,⟨Z1996,Z5468,Z1996,Z1996⟩,⟨Z2783,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z499,Z4066,Z7690,Z499⟩,⟨Z1384,(R Z4890 u107 107),Z1384,Z1384⟩,⟨(R u60 Z2250 60),(R Z5639 u107 107),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2993 u124 124),Z6640,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4334,(R (R Z7806 u40 40) u104 104),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1501 29),(R Z5013 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R Z5824 u103 103) u107 107),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6843 u68 68),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3594,(R (R Z7249 u40 40) u104 104),(R Z87 u68 68)⟩,⟨Z1111,Z4603,Z1111,Z1111⟩,⟨Z1820,(R Z5273 u79 79),Z1820,Z1820⟩,⟨(R u60 Z2642 60),(R Z6232 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z323,Z3827,Z7601,Z323⟩,⟨(R u93 Z1287 93),Z4808,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2144,Z5517,Z2144,Z2144⟩,⟨Z2820,Z6518,Z2820,Z2820⟩⟩,⟨⟨Z533,Z4108,(R Z7726 u64 64),Z533⟩,⟨Z1411,(R Z4933 u79 79),Z1411,Z1411⟩,⟨(R (R Z2293 u107 107) u124 124),(R Z5682 u103 103),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z6710 u64 64),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4384,(R Z7832 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5037,Z1553,Z1553⟩,⟨(R u49 Z2492 49),(R Z5990 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3353,(R Z6863 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R (R Z7312 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R Z4676 u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5296 u79 79),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2713 113),Z6366,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3878,(R Z7640 u88 88),(R u16 Z364 16)⟩,⟨Z1328,Z4834,Z1328,Z1328⟩,⟨Z2175,Z5549,Z2175,Z2175⟩,⟨Z2867,Z6558,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z570 16),(R Z4214 u79 79),(R (R Z7746 u40 40) u104 104),(R u16 Z570 16)⟩,⟨(R u84 Z1444 84),(R Z4971 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),Z5721,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6766 u68 68),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z926,(R Z4446 u107 107),Z926,Z926⟩,⟨(R u16 Z1614 16),(R Z5215 u79 79),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2517 113),Z6062,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,Z6990,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7145 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),Z4499,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1712,(R (R Z5239 u79 79) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6128,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3724,Z7379,Z247⟩,⟨Z1194,Z4741,Z1194,Z1194⟩,⟨Z1960,Z5445,Z1960,Z1960⟩,⟨Z2769,Z6426,Z2769,Z2769⟩⟩,⟨⟨Z459,Z4016,(R Z7669 u88 88),Z459⟩,⟨Z1358,Z4864,Z1358,Z1358⟩,⟨Z2210,Z5613,Z2210,Z2210⟩,⟨(R u60 Z2949 60),(R (R Z6606 u40 40) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4246 u79 79),(R Z7790 u64 64),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1489 93),Z4997,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z5770,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6824 u68 68) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z7214 u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4547,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R Z5259 u79 79),Z1762,Z1762⟩,⟨(R u113 Z2602 113),(R Z6186 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3774,(R (R Z7542 u40 40) u104 104),Z296⟩,⟨(R Z1222 u20 20),(R Z4777 u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2001 u40 40),(R Z5475 u107 107),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2787,(R Z6480 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u78 78),Z4080,(R Z7704 u64 64),(R Z507 u78 78)⟩,⟨Z1392,Z4899,Z1392,Z1392⟩,⟨Z2257,Z5653,Z2257,Z2257⟩,⟨(R Z2998 u124 124),Z6662,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4346 u107 107),(R (R Z7810 u40 40) u104 104),(R u16 Z785 16)⟩,⟨(R u29 Z1505 29),Z5019,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),Z5843,(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3319,(R Z6849 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R Z7264 u64 64),(R u1 Z91 1)⟩,⟨Z1118,(R (R Z4626 u103 103) u107 107),Z1118,Z1118⟩,⟨Z1827,(R (R Z5279 u79 79) u107 107),Z1827,Z1827⟩,⟨(R u84 Z2661 84),Z6256,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3858,(R (R Z7607 u40 40) u104 104),(R (R Z348 u79 79) u103 103)⟩,⟨Z1304,Z4816,Z1304,Z1304⟩,⟨Z2152,Z5528,Z2152,Z2152⟩,⟨(R (R Z2837 u103 103) u127 127),Z6528,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z546,(R Z4198 u79 79),(R Z7732 u64 64),Z546⟩,⟨Z1416,Z4955,Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z5698,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),(R Z6745 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4402,Z7849,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5043 u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2505 49),(R Z6014 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3363,(R (R Z6868 u64 64) u68 68),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R (R (R Z7335 u40 40) u88 88) u104 104),Z159⟩,⟨Z1149,(R Z4688 u107 107),Z1149,Z1149⟩,⟨Z1871,(R Z5303 u79 79),Z1871,Z1871⟩,⟨Z2731,Z6374,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z3882,(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1335,Z4840,Z1335,Z1335⟩,⟨Z2182,Z5567,Z2182,Z2182⟩,⟨(R Z2887 u104 104),(R Z6566 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z574,(R (R Z4222 u79 79) u103 103),Z7750,Z574⟩,⟨Z1451,Z4977,Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R Z5727 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R (R (R Z6771 u40 40) u68 68) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z953,Z4452,Z953,Z953⟩,⟨Z1639,(R Z5220 u79 79),Z1639,Z1639⟩,⟨Z2522,(R (R Z6072 u40 40) u104 104),Z2522,Z2522⟩,⟨Z3460,(R (R Z7011 u40 40) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R (R Z7150 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4516,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1735,(R Z5243 u79 79),Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R (R Z6138 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3738,(R (R Z7493 u40 40) u104 104),Z263⟩,⟨(R Z1198 u88 88),(R Z4745 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1971 u104 104),Z5454,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2774,Z6444,Z2774,Z2774⟩⟩,⟨⟨(R u14 Z472 14),Z4032,(R (R Z7681 u64 64) u88 88),(R u14 Z472 14)⟩,⟨Z1368,Z4872,Z1368,Z1368⟩,⟨Z2214,(R Z5627 u103 103),Z2214,Z2214⟩,⟨(R u60 Z2961 60),(R (R Z6614 u40 40) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,(R (R Z7798 u40 40) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5003,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z5779,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3304,(R (R (R Z6831 u40 40) u68 68) u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7234 u88 88),(R u1 Z44 1)⟩,⟨Z1091,(R Z4560 u103 103),Z1091,Z1091⟩,⟨Z1788,(R Z5263 u79 79),Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z6198,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3800,Z7555,Z300⟩,⟨Z1254,(R Z4782 u79 79),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z5489,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,Z6494,Z2797,Z2797⟩⟩,⟨⟨(R Z511 u78 78),Z4096,(R (R Z7709 u40 40) u104 104),(R Z511 u78 78)⟩,⟨Z1400,(R Z4925 u79 79),Z1400,Z1400⟩,⟨(R u60 Z2262 60),Z5659,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6680,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4354,(R (R (R Z7814 u40 40) u64 64) u104 104),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u29 Z1509 29),Z5024,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,(R Z5855 u107 107),Z2473,Z2473⟩,⟨Z3331,(R (R Z6855 u64 64) u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R (R Z7269 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1127,(R Z4643 u103 103),Z1127,Z1127⟩,⟨Z1834,(R (R Z5285 u79 79) u103 103),Z1834,Z1834⟩,⟨(R u84 Z2673 84),Z6270,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3864,(R Z7626 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1311,Z4822,Z1311,Z1311⟩,⟨Z2158,Z5535,Z2158,Z2158⟩,⟨Z2841,Z6536,Z2841,Z2841⟩⟩,⟨⟨(R Z562 u107 107),(R Z4203 u79 79),Z7736,(R Z562 u107 107)⟩,⟨Z1425,Z4959,Z1425,Z1425⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5710,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u60 Z3066 60),(R Z6755 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4414,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),Z5052,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R Z6879 u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3680,(R Z7341 u88 88),(R Z165 u20 20)⟩,⟨Z1157,Z4702,Z1157,Z1157⟩,⟨(R u109 Z1905 109),Z5420,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2746,Z6388,Z2746,Z2746⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z3886,(R Z7653 u88 88),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1342,Z4849,Z1342,Z1342⟩,⟨Z2186,Z5579,Z2186,Z2186⟩,⟨(R (R Z2891 u88 88) u104 104),Z6574,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4227 u79 79),(R (R Z7769 u40 40) u104 104),(R u16 Z578 16)⟩,⟨(R u29 Z1468 29),Z4982,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z5733,Z2329,Z2329⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6777 u68 68),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4464,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5225 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6086,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3471,(R (R (R Z7015 u40 40) u64 64) u104 104),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37667 ok37667)
