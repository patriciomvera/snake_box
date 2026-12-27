import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841536568459288) (lf 1153049061109858372) (lf 57349)) (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 1130511269750145062) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474212521) (lf 8781397859094644441110) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9740205152083657170948) (lf 900818886352986164) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384971431) (lf 900815588220796974) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 1130538761970434152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 2097184) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788350218387) (lf 15033172035) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802505322663) (lf 918839882737614912) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687688) (lf 882780299124572168) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375385) (lf 972886382169604132) (lf 3375385) (lf 3375385))) (node (node (lf 101715094462601) (lf 131951596797976) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 138003205914632) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 7305739393590442262542) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 16376332404) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 819744752982736926) (lf 127557845188688) (lf 1597587)) (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 16846323828) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 8781478923887937257494) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 82472499068936) (lf 53331750412361) (lf 53331750412361)) (node (lf 135805189939383) (lf 108857020432416) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650343447) (lf 7084306412609045069848) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772715033) (lf 131954281152576) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 1062924286098538504) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 135251071254566) (lf 3309863) (lf 3309863))) (node (node (lf 14765162636) (lf 95668115193886) (lf 14765162636) (lf 14765162636)) (node (lf 4228309023) (lf 140754333827084) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 7305586274501646270484) (lf 7852630117) (lf 7852630117)) (node (lf 3440987) (lf 7305793459875714990136) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 1108013066178445416) (lf 11074117765)) (node (lf 1044928033423917192) (lf 105564659515436) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 138003206406212) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584210991) (lf 1044953870872936470) (lf 7584210991) (lf 7584210991))) (node (node (lf 1417357) (lf 109962102161480) (lf 1417357) (lf 1417357)) (node (lf 134702591025331) (lf 12080283700) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089988771729391762) (lf 1044909887320227848) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056435) (lf 17181638688) (lf 2056435) (lf 2056435))) (node (node (lf 118209782161559) (lf 6715425574329711493144) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719529) (lf 963882476215320652) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 1153051256106614792) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 12348686392) (lf 3359035) (lf 3359035))) (node (node (lf 53328528793625) (lf 7896071241543333707806) (lf 53328528793625) (lf 53328528793625)) (node (lf 1441187619047669792) (lf 1130494776001740822) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1892455) (lf 108861583835156) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 1107986671322398776) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134560903) (lf 963877534184423468) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 7896017207143898185774) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 16846094416) (lf 59928820162629) (lf 59928820162629)) (node (lf 1657386792662171728) (lf 1044925280483049504) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 96217938911367) (lf 13086916686) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 918834385179476022) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 9127460872) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 11006509092) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 499739) (lf 15033172052) (lf 499739) (lf 499739)) (node (lf 12986944728738600452128) (lf 1153051256375050252) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260741) (lf 13288210502) (lf 3260741) (lf 3260741))) (node (node (lf 125906229469349) (lf 131951999451166) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 16844980256) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 9003074038853966594068) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 9076689904751377694788) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 963853888912908312) (lf 118760544010310) (lf 1138821)) (node (lf 6715398561535624495238) (lf 8855337967672552390696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 1130534359494672422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 10066984982) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268778629) (lf 98961684193332) (lf 10268778629) (lf 10268778629)) (node (lf 131403384938639) (lf 109962840309806) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 140754334679156) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443654372) (lf 118759604289568) (lf 16443654372) (lf 16443654372))) (node (node (lf 46732801122309) (lf 16107724912) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 112163071557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 9002893888271801679880) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3440927) (lf 1098997067341004836) (lf 3440927) (lf 3440927))) (node (node (lf 119307280490633) (lf 756691604051656734) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 1130537656016338952) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1153022669206519822) (lf 1892515) (lf 1892515)) (node (lf 3375445) (lf 130857453863016) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 900827138461597726) (lf 135254426697808) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 783720898799976492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874309) (lf 1130512370469748792) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 882787995705966614) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 918841539252813888) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7527091336166825705524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 675614716265152520) (lf 62127843418185) (lf 62127843418185)) (node (lf 1112522164304265398) (lf 1071965570347876384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 6715389545532692463640) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 8855355999663247949896) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 140746615816200) (lf 1728715) (lf 1728715)) (node (lf 3506477) (lf 8707745999584586399782) (lf 3506477) (lf 3506477))) (node (node (lf 1302559) (lf 810734799982854174) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 1130534357884059662) (lf 516127) (lf 516127)) (node (lf 7852564517) (lf 9932374036) (lf 7852564517) (lf 7852564517)) (node (lf 3375457) (lf 1153029269094957112) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 878307491728326696) (lf 1108019663248212084) (lf 13221798021)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258756) (lf 1130537660042870852) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131957436268774) (lf 1153049058022850582) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13758472325) (lf 13423108168) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025317) (lf 7379562420672666271798) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 90169080578056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 210014640521278) (lf 1099008059235991584) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615985488007) (lf 7896017195049270280216) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 13690896460) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054863) (lf 1062926485121400844) (lf 6376054863) (lf 6376054863)) (node (lf 3522875) (lf 130854232637496) (lf 3522875) (lf 3522875))) (node (node (lf 303139) (lf 109961766567966) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1130531059885998102) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 130851816718356) (lf 7047274535) (lf 7047274535)) (node (lf 3457393) (lf 1098997068683182136) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208351879) (lf 878300895061114926) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 819750794927980590) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 138004682096720) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363561) (lf 11140382752) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9530605704) (lf 1597518) (lf 9530605704) (lf 9530605704)) (node (lf 93696104730989123407855654) (lf 12214501430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 130851011411976) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 130852890460196) (lf 3227913) (lf 3227913))) (node (node (lf 31337759301641) (lf 918817892505059352) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 131955757547606) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345474265) (lf 891790796242812942) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211591) (lf 130855172161606) (lf 3211591) (lf 3211591))) (node (node (lf 8412526040113757855906) (lf 783718699374067752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 130849265942555) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 891795194289324054) (lf 15503777959) (lf 15503777959)) (node (lf 3506559) (lf 1062957271447371844) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1107994367903793222) (lf 1138823)) (node (lf 8486322024707295297670) (lf 112161460944936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 16845832248) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 134150485868566) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071952929991475342) (lf 112161863598126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197523471) (lf 6789068426640514777096) (lf 61028197523471) (lf 61028197523471)) (node (lf 134706416615604) (lf 1098979471933243424) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12147925139) (lf 7084261376612771282968) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 12885540928) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 972886380290555912) (lf 778323) (lf 778323)) (node (lf 3178789) (lf 1153055656032239652) (lf 3178789) (lf 3178789))) (node (node (lf 972861642219094152) (lf 8855211861385427648542) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548469) (lf 137998104789004) (lf 1548469) (lf 1548469)) (node (lf 1990851) (lf 1071934784022380558) (lf 1990851) (lf 1990851)) (node (lf 3490133) (lf 134156257230956) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 86867056287774) (lf 1108013059601662032) (lf 2483200005)) (node (lf 128105521160359) (lf 7379508371979579588652) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532526851584983048) (lf 1130534360702631992) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1080994218402152652) (lf 9076680872263355498518) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1155211) (lf 963875884313002048) (lf 1155211) (lf 1155211)) (node (lf 64325255864357) (lf 900818886755680308) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716465226540220488) (lf 9002686722688942260232) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986913337) (lf 129749620490272) (lf 7986913337) (lf 7986913337))) (node (node (lf 87421443301523) (lf 6715398552731947221016) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1080973869248528456) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1098997065461956616) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 1098969576328790054) (lf 3391797) (lf 3391797))) (node (node (lf 86441664369572614550798350) (lf 7527091324072197799966) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 1130504671472320532) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 118757188173844) (lf 15638241477) (lf 15638241477)) (node (lf 3490145) (lf 8781541992974418231352) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 963877533915988008) (lf 1153055660595642472) (lf 4764803079)) (node (lf 15772000427) (lf 1080958476085788716) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 118760543928347) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131957436235950) (lf 9076870023447705403414) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9961448981879698046982) (lf 112163272900684) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 7896071254737473241142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 9002749773083725561864) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248944352) (lf 140753863868448) (lf 17248944352) (lf 17248944352))) (node (node (lf 6715326495144419672198) (lf 7084369463003828371480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992488) (lf 131948912214094) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6375989279) (lf 108861046964236) (lf 6375989279) (lf 6375989279)) (node (lf 3440961) (lf 108864805060676) (lf 3440961) (lf 3440961))) (node (node (lf 1400995) (lf 963857187447881758) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 137999715434528) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 7305793440084505690132) (lf 7986798663) (lf 7986798663)) (node (lf 3408249) (lf 1153049060304551992) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13356032135) (lf 963877534318641198) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674252) (lf 7379562416274619760686) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 112713566560397) (lf 138004280311912) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663541484) (lf 13288128544) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1147016) (lf 131948912214083) (lf 1147016) (lf 1147016)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 7231952413996934955016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 7231952429390097743908) (lf 3195149) (lf 3195149))) (node (node (lf 31338296188937) (lf 963853888912998424) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056381) (lf 16845438984) (lf 2056381) (lf 2056381)) (node (lf 140752589652184) (lf 90169483231246) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375433) (lf 15570108496) (lf 3375433) (lf 3375433))) (node (node (lf 1368103) (lf 7379508369780556333096) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 17180131355) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161833) (lf 140747554947094) (lf 7584161833) (lf 7584161833)) (node (lf 756694357796782104) (lf 1044953873959944260) (lf 756694357796782104) (lf 756694357796782104))))) (node (node (node (node (lf 1204363) (lf 783715955963707422) (lf 8707908146763358076998) (lf 1204363)) (node (lf 57727112241189) (lf 8265105207707556298792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 2056408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 7305739397988488773654) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261243017) (lf 963870386754863158) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466419) (lf 963865983540953134) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 972858892499451912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974935) (lf 118760409694240) (lf 974935) (lf 974935))) (node (node (lf 12147925125) (lf 8855148807692109463576) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 8855401031261475225664) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 9076689871766028861448) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326245) (lf 11140726822) (lf 3326245) (lf 3326245))) (node (node (lf 253979) (lf 783713201815928862) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 1130531059214909452) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 1153049057485979662) (lf 7315726437) (lf 7315726437)) (node (lf 3473751) (lf 17181818990) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10000343173) (lf 963877533244899358) (lf 1108016358136594512) (lf 10000343173)) (node (lf 128104447385737) (lf 819749695416352812) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 891820483057057819) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 8781541974282720559126) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472331) (lf 12886237248) (lf 13758472331) (lf 13758472331)) (node (lf 93091568007182266614972436) (lf 918833285667848244) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7718215763) (lf 882780298318970888) (lf 7718215763) (lf 7718215763)) (node (lf 1693418338862825528) (lf 17180524576) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 100615985504407) (lf 783709903281045528) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 117661166649416) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 9076842994153359736840) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 140751985229862) (lf 3359031) (lf 3359031))) (node (node (lf 122056462221454) (lf 100066161770526) (lf 122056462221454) (lf 122056462221454)) (node (lf 1581121) (lf 1130533258775068692) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 90169885884436) (lf 15906676901) (lf 15906676901)) (node (lf 3342691) (lf 1044936275599687736) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617434119) (lf 819749701120606252) (lf 1153056760912593012) (lf 2617434119)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1130534361642156102) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946257) (lf 828752495148040224) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480967) (lf 1080976073842098252) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 7896107283534492270646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 8707610875103090622472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303352131776) (lf 8707610890496253411364) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7896026205551489900678) (lf 7527136356769936703512) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845361676440) (lf 15033172046) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967038111) (lf 9002839847275296391180) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 10603888670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 107756703186971) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1062930883168305172) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 972886384317087812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143286557491204) (lf 878301994975412276) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 7896071250339426730030) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 138005219836022) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 15838576672) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8265042170506912530496) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 8560117987306438590472) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277077) (lf 7305793448880598712356) (lf 3277077) (lf 3277077))) (node (node (lf 10330428900450345582600) (lf 8855401009271242670104) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466539) (lf 891787497707888648) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 108861181181966) (lf 1892581) (lf 1892581)) (node (lf 3440973) (lf 16509747280) (lf 3440973) (lf 3440973))) (node (node (lf 88859811120682653817520134) (lf 7896026211044618059816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1130534359360454692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 8781388851895389683734) (lf 132506789404841) (lf 132506789404841)) (node (lf 810737553325326360) (lf 140751985475652) (lf 810737553325326360) (lf 810737553325326360)))))) (node (node (node (node (node (lf 90119) (lf 107212584894488) (lf 9003074065242245660740) (lf 90119)) (node (lf 100616656707719) (lf 7527172394363048755240) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435608825863) (lf 1130512369261789222) (lf 43435608825863) (lf 43435608825863)) (node (lf 132506789159081) (lf 101165136543766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268778631) (lf 918833290969448500) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971407) (lf 900815588623450158) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 1130537662727225452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 882806686598234144) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 7896125303430559924288) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 972885280778911752) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3424537) (lf 8560181053094384680996) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 6715371534432717832222) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 1130531058946473992) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 828740402130911246) (lf 1925351) (lf 1925351)) (node (lf 3178833) (lf 16510550134) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 878301993499017246) (lf 129756868477008) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 131952670539816) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 16846340214) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930162339885) (lf 9002839852772854530070) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 123156980039726) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 6789077433839769534472) (lf 62127843434569) (lf 62127843434569)) (node (lf 135805928259798) (lf 118760543928352) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836387863) (lf 8264898033328603856920) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655849) (lf 918844280381472840) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 1071931485487497224) (lf 1827027) (lf 1827027)) (node (lf 3326247) (lf 17181229094) (lf 3326247) (lf 3326247))) (node (node (lf 14765490324) (lf 7084360459103108497438) (lf 14765490324) (lf 14765490324)) (node (lf 516151) (lf 16845488142) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 8707538824106122330132) (lf 7315693637) (lf 7315693637)) (node (lf 3490139) (lf 882806687403638840) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 13087522846) (lf 1099008065946943596) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 900814488709169196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 1130531062973005892) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449731119) (lf 1071975468637208598) (lf 7449731119) (lf 7449731119))) (node (node (lf 1679501) (lf 109964249645128) (lf 1679501) (lf 1679501)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1062924286098145288) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 1062977062656868384) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488019) (lf 7084360455804573614104) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 1080976068271784012) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338127) (lf 9076870015751124008968) (lf 6510338127) (lf 6510338127)) (node (lf 3391803) (lf 14497022008) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293663) (lf 8855301933377975222302) (lf 53330676293663) (lf 53330676293663)) (node (lf 1441187618913452064) (lf 16845553686) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7449944167) (lf 9932767252) (lf 7449944167) (lf 7449944167)) (node (lf 3244397) (lf 140749837041720) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208302727) (lf 11544059948) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 98967723868206) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 138004279394384) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792527921232) (lf 1098968476816801824) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 783713206178758790) (lf 117660831105102) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 14496628744) (lf 122610110881943) (lf 122610110881943)) (node (lf 3547567) (lf 14496858148) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301653) (lf 900803493592891416) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 16107044948) (lf 516147) (lf 516147)) (node (lf 1585320401457250336) (lf 1153002877996924942) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293509) (lf 14497136710) (lf 3293509) (lf 3293509))) (node (node (lf 99517413499013) (lf 7379472340983537303592) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 14495776795) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1153051256911921172) (lf 16040911015) (lf 16040911015)) (node (lf 3408255) (lf 1153030369411907652) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 963877532842246168) (lf 1044943972181082182) (lf 1204357)) (node (lf 8486322024707362447522) (lf 109962437656616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 1130537658029604902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110232232) (lf 14496743446) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11342520453) (lf 107214463991860) (lf 11342520453) (lf 11342520453)) (node (lf 131404458745999) (lf 918829986730311726) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 140754334695542) (lf 44535523106831) (lf 44535523106831)) (node (lf 134706416615604) (lf 1044936275599491104) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83418980840614172431630340) (lf 6198817661073102192664) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 105558754050112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 9076680864566774104072) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490079) (lf 140751985213476) (lf 3490079) (lf 3490079))) (node (node (lf 119309428007061) (lf 7895963155152276619294) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 1130538755527983112) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 882783597659455502) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 134155988795496) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 918841536971112478) (lf 17181638736) (lf 4630585349)) (node (lf 101716168335525) (lf 7895990184446622285868) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 138001057972280) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823949) (lf 8560172038198548529174) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217674763) (lf 107215269249088) (lf 42334217674763) (lf 42334217674763)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 8559964864919107715080) (lf 62128917192781) (lf 62128917192781)) (node (lf 135805122822326) (lf 140750776483872) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 84022336846697872777953286) (lf 7084324427007554584600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543157) (lf 112163608428616) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 1044953869933412360) (lf 2056403) (lf 2056403)) (node (lf 3457327) (lf 9076689888258703278118) (lf 3457327) (lf 3457327))) (node (node (lf 18144022421519) (lf 7896017198347805163550) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575607) (lf 1130493676355878932) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 828743699054985236) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 891813886658396216) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006706695) (lf 900812295390167080) (lf 140753864687732) (lf 1006706695)) (node (lf 3154485291) (lf 7896125292435443646508) (lf 3154485291) (lf 3154485291)) (node (lf 972888033719779464) (lf 1130538759554515012) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080995317913796782) (lf 8781713111068560949270) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758734477) (lf 13422362691) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 7527136373262611120182) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 7305649318299359805448) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014103650366) (lf 140753326932000) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171532423) (lf 8264952076524132401176) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 117661435084876) (lf 101716973658265) (lf 101716973658265)) (node (lf 778327) (lf 140746883858444) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 134152767569976) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 918821190637289502) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1130534358420930582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 828743700665794580) (lf 7986864231) (lf 7986864231)) (node (lf 3482023) (lf 1108004267937939512) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 819750800632234030) (lf 13355835527) (lf 13355835527)) (node (lf 846771849111306380) (lf 819750795330633774) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 138005084799056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419347177) (lf 140748628738080) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9530605704) (lf 117653516222531) (lf 9530605704) (lf 9530605704)) (node (lf 93696104730989123407855638) (lf 8265105215404137693238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 134149546344456) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 134151425392676) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 8855355973274968883224) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 131956428636256) (lf 1564861) (lf 1564861)) (node (lf 123709958095064) (lf 78070694543374) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227975) (lf 134153707094086) (lf 3227975) (lf 3227975))) (node (node (lf 8412490009117514285188) (lf 8855220874082240544808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 138004682096672) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 118757322391574) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539327) (lf 1098986069003206724) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 140750776565830) (lf 1204359)) (node (lf 1384489) (lf 1080956277062484008) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 16845930564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 135249997512726) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342651529) (lf 13087703092) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664260750) (lf 95663149400110) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465414) (lf 7231790284410349322248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443539636) (lf 140749836845088) (lf 16443539636) (lf 16443539636))) (node (node (lf 10268876933) (lf 7526983234382605828120) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558581) (lf 963875879145603136) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 8560181037701221892104) (lf 778315) (lf 778315)) (node (lf 3195173) (lf 101166210285606) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667668) (lf 94568603549726) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548461) (lf 1130494775330652172) (lf 1548461) (lf 1548461)) (node (lf 1990819) (lf 1098956382189256718) (lf 1990819) (lf 1990819)) (node (lf 3359063) (lf 135255768875116) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 107212987596830) (lf 140753058463824) (lf 4630683653)) (node (lf 128104447402121) (lf 7527082324569524437036) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532530700077006856) (lf 1130537659237564472) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1080994218402152620) (lf 891795194960723990) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11610988683) (lf 963877535526600768) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864341) (lf 8265042163909842763828) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078771784) (lf 9076473698983914684424) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986815033) (lf 130849266335776) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834835) (lf 7084333434206809341976) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953443865) (lf 13422411848) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321749) (lf 140751984984072) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 1107976775717748774) (lf 3424565) (lf 3424565))) (node (node (lf 86441664369572064459407374) (lf 819741998834958366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 1130511268542185492) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 1062930883167911956) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 9002902921859335503928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 11275624488) (lf 1153056760107286632) (lf 1543626759)) (node (lf 11745452171) (lf 11543412780) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 138003206422598) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 9076897045045469675542) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9961593105864873598982) (lf 112155823800387) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 91268592222216) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248944320) (lf 140753998102560) (lf 17248944320) (lf 17248944320))) (node (node (lf 7895918115861830975622) (lf 7379517368183718068248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 688206) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778271) (lf 9395896332) (lf 778271) (lf 778271)) (node (lf 3473729) (lf 13153992772) (lf 3473729) (lf 3473729))) (node (node (lf 1466531) (lf 1080950779504345118) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 137999849668640) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 882786896194338836) (lf 7986798631) (lf 7986798631)) (node (lf 3424633) (lf 1153055657374416952) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 7527136368864564609070) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 138004548747372) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541480) (lf 655392) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 1335380) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 131953610063926) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 7305739390291907379208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 7305739405685070168100) (lf 3244303) (lf 3244303))) (node (node (lf 10330428900450345598996) (lf 1080947480969461784) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564851) (lf 1130504670667014152) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 7231862345302922264590) (lf 843877) (lf 843877)) (node (lf 3457353) (lf 15838576720) (lf 3457353) (lf 3457353))) (node (node (lf 30239724216359) (lf 98967321215016) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 16845668388) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047028777) (lf 90170020102166) (lf 7047028777) (lf 7047028777)) (node (lf 878294296514854936) (lf 1062968272469459012) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 1335435) (lf 878297595452440606) (lf 9003056051943247773766) (lf 1335435)) (node (lf 31338833174537) (lf 8855401018067335692328) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 16846225512) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 828744800177422358) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793297612932) (lf 963870381587324982) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3691421747) (lf 1080959575597416494) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 8707529810309797806088) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 1044942872669356064) (lf 974903) (lf 974903))) (node (node (lf 810731505810817156) (lf 86871619387416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 1153030365385375752) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 14496874534) (lf 3162407) (lf 3162407))) (node (node (lf 221195) (lf 783713202218582046) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 1130533258238197772) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 1153051256509267982) (lf 7852597349) (lf 7852597349)) (node (lf 3490135) (lf 135256305746036) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 1008895937332641822) (lf 140753461166160) (lf 11074084997)) (node (lf 128105521160329) (lf 100067101294636) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906183) (lf 1130512371275055172) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080994217999302828) (lf 1044917583902015510) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155205) (lf 12885450816) (lf 1155205) (lf 1155205)) (node (lf 93091568025198314593222676) (lf 7896125296833490157620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 891787497707929608) (lf 16309215443) (lf 16309215443)) (node (lf 206716105818168) (lf 127557845188640) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 118208171548823) (lf 783709903683698712) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 8855446071655795523656) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 1153049057083326472) (lf 1843421) (lf 1843421)) (node (lf 3408183) (lf 8707908129171172032550) (lf 3408183) (lf 3408183))) (node (node (lf 122058542669974) (lf 7527136360068471586846) (lf 122058542669974) (lf 122058542669974)) (node (lf 1441187619047702584) (lf 1130534358286712852) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 7305649324896429572116) (lf 16443547845) (lf 16443547845)) (node (lf 3178857) (lf 1062950674377605176) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764917767) (lf 878301994438541356) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 131952938975276) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1130537660177088582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856913489) (lf 882795691481792544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222791) (lf 13691543628) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 8265042165009354391606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 101164197019656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293443) (lf 101166076067876) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 864774696573861912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 1080981565829988436) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1153022669072302092) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 130855037943876) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414891845003001860) (lf 8855401012569777553438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 138001863180320) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1098959680724140052) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8560181070686570725444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152082650513412) (lf 864790095440904244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567594852390) (lf 8855301942174068244526) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464516) (lf 1130533264412213352) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662547) (lf 15972810784) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8855337980866691924032) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 8707691939896383438856) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162391) (lf 972885282657959972) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 1130512367248523272) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 9530114062) (lf 1925349) (lf 1925349)) (node (lf 3457357) (lf 2097232) (lf 3457357) (lf 3457357))) (node (node (lf 88859811120685952352403462) (lf 100066832859176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 1130537657895387172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608430249) (lf 9002749780780306956310) (lf 128108608430249) (lf 128108608430249)) (node (lf 819744752580083736) (lf 8707908145663846449220) (lf 819744752580083736) (lf 819744752580083736)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 83568521404440) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 900812289685913640) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768226848834) (lf 138003206160422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1080992019110461640) (lf 107762206408726) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11342520455) (lf 98966985883700) (lf 11342520455) (lf 11342520455)) (node (lf 105015105872015) (lf 8265042160611307880494) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097415308) (lf 1130538762373087342) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 891813885987192864) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 16107462768) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 8265060184905422045248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 8560172030501967134728) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490073) (lf 9002902910864219226148) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007063) (lf 7084306415907579953182) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 1130533257969762312) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 972878684111699982) (lf 1990887) (lf 1990887)) (node (lf 3211601) (lf 2097368) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 864780749256523806) (lf 130856380121168) (lf 872488965)) (node (lf 57727112224777) (lf 6715398563727063498796) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 2097403) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429734148749317144652) (lf 9076626829067826954262) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 7084369478396991160372) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192783) (lf 7231799291609604079624) (lf 62128917192783) (lf 62128917192783)) (node (lf 135805928259766) (lf 1044943972181000224) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832447000599) (lf 8855193843688383250456) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 918844280784126024) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 1098953083654373384) (lf 1827019) (lf 1827019)) (node (lf 3457321) (lf 7305739406784581795878) (lf 3457321) (lf 3457321))) (node (node (lf 14765490316) (lf 7527082316872943042590) (lf 14765490316) (lf 14765490316)) (node (lf 4228243487) (lf 1130512367651176462) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 8781325800401094754324) (lf 7315693605) (lf 7315693605)) (node (lf 3539291) (lf 8560172056890246201400) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 819747502097350696) (lf 140753327816812) (lf 11074183301)) (node (lf 1044936279962468488) (lf 8265042159511796252716) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 1130533261996294212) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192090799) (lf 1098997066401480726) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758734477) (lf 109956800512067) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447589) (lf 123157382692916) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 1071931485487104008) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 210014640652382) (lf 1099005860212703264) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118208171532435) (lf 810731501045317656) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107875993) (lf 13690847308) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 9395503116) (lf 794719) (lf 794719)) (node (lf 3440955) (lf 127555697705016) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293657) (lf 105563719991326) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 1130504671606538262) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986815079) (lf 127553281785876) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 1044953873154637880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 11543273516) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 7084369475098456277038) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 138004547862608) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192107241) (lf 1107975676205760544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722761) (lf 131954482479182) (lf 9597722761) (lf 9597722761)) (node (lf 65424633159703) (lf 963870381587415094) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 127552476479496) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 109961363914776) (lf 18143619768329) (lf 18143619768329)) (node (lf 516123) (lf 8855446079352376918102) (lf 516123) (lf 516123)) (node (lf 1585320401323032608) (lf 675618014800035854) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3342661) (lf 127556637229126) (lf 3342661) (lf 3342661))) (node (node (lf 125906229502117) (lf 94569274638376) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 138004279394336) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 10066591766) (lf 16577781959) (lf 16577781959)) (node (lf 3441023) (lf 118760409792580) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 1008895936929988632) (lf 1062958370958999622) (lf 1335429)) (node (lf 8486285992611741450374) (lf 918826688598081576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 1130538757541249062) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992018976014504) (lf 129752439291926) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13490004101) (lf 963877534721294388) (lf 13490004101) (lf 13490004101)) (node (lf 855780147877691534) (lf 918829987132964910) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806735) (lf 8707493781512778776584) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443654324) (lf 1062950674377408544) (lf 16443654324) (lf 16443654324))) (node (node (lf 10268876947) (lf 6420178589958019465240) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 963875879145553984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 1153029265873731592) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 8707908128071660404772) (lf 3522847) (lf 3522847))) (node (node (lf 119309428007049) (lf 8855193846986918133790) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581245) (lf 140754333794312) (lf 1581245) (lf 1581245)) (node (lf 1925315) (lf 8707754993589701623822) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 17181769832) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 107212987547678) (lf 1062977062656868432) (lf 2483134469)) (node (lf 128104447402149) (lf 95669054717996) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 1130531062167699512) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 8707745990788493377558) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217674757) (lf 105558753960000) (lf 42334217674757) (lf 42334217674757)) (node (lf 64324987412517) (lf 7379562419573154644020) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901350691461298487368) (lf 8707538817509052563464) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1112522164304265398) (lf 14496170016) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517438318590189256710) (lf 94568200896536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638497305) (lf 963880277192065096) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 1062968268442927112) (lf 2056395) (lf 2056395)) (node (lf 3506479) (lf 118758396526630) (lf 3506479) (lf 3506479))) (node (node (lf 86441664234464075638292494) (lf 98966650126366) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953575599) (lf 1130494775867523092) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 891794094777696276) (lf 15906709733) (lf 15906709733)) (node (lf 3440993) (lf 972886383511781432) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543577607) (lf 918841537642201128) (lf 140753998905462) (lf 1543577607)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 140754334285892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080995317913796782) (lf 9003074039953478221846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 864791189248278582) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 972867688592605192) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1720439936224313406) (lf 1108016358136594464) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118209782210711) (lf 8855247886883911794712) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288604825) (lf 123158993305676) (lf 106115288604825) (lf 106115288604825)) (node (lf 6376054815) (lf 90169349013516) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 135252279214136) (lf 3375425) (lf 3375425))) (node (node (lf 1351843) (lf 112160789856286) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 1130537656955863062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 972878684514353172) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 8781695115361749106744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 7896026214343152943150) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 138005219033168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011731837160) (lf 12348489760) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1163404) (lf 117660831105108) (lf 1163404) (lf 1163404)) (node (lf 93696104703966975552176150) (lf 8855401025763917086774) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 135249057988616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 135250937036836) (lf 3293449) (lf 3293449))) (node (node (lf 31338296188949) (lf 112160387203096) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 1130494775062216712) (lf 1548467) (lf 1548467)) (node (lf 140752589668572) (lf 1071934784021987342) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293511) (lf 17181491270) (lf 3293511) (lf 3293511))) (node (node (lf 8412526037914533249156) (lf 95668786282536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 138005084799008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1062931982679539734) (lf 1908841) (lf 1908841)) (node (lf 734173610880778264) (lf 1107993268392165444) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1044953874094161990) (lf 1335431)) (node (lf 31338833174565) (lf 11274928168) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 16845946950) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 17181098006) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490135177) (lf 900827140072210486) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176664227982) (lf 963865983540903982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100948774286038799349235726) (lf 7305577260705321746440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 891820483057057824) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 711652309242986520) (lf 12147957909) (lf 12147957909)) (node (lf 31339772813353) (lf 1080969471202066496) (lf 31339772813353) (lf 31339772813353)) (node (lf 778267) (lf 8707754990291166740488) (lf 778267) (lf 778267)) (node (lf 3260709) (lf 107763280150566) (lf 3260709) (lf 3260709))) (node (node (lf 972878684850667656) (lf 6715398556030482104350) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 16845471756) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1044953870336065550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408215) (lf 17181802604) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 963859941058854942) (lf 1099008059235991632) (lf 4630814725)) (node (lf 101716168319113) (lf 7896017206044386557996) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 1130538758749208632) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855504637150434525356) (lf 972886381230080022) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 1008911880586788928) (lf 13758472331) (lf 13758472331)) (node (lf 64324987297813) (lf 8855337974269622157364) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 9127067656) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7852597305) (lf 134148203872288) (lf 7852597305) (lf 7852597305))) (node (node (lf 118207768879251) (lf 7379481339386699038744) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543145) (lf 1080973869248577608) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 8707908112678497615880) (lf 6510321741) (lf 6510321741)) (node (lf 3506485) (lf 1044953871946678310) (lf 3506485) (lf 3506485))) (node (node (lf 105014031999119) (lf 7896026205547059920926) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 137998642053140) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1071938082556870676) (lf 16443613413) (lf 16443613413)) (node (lf 3539297) (lf 9076689898154307928120) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617368583) (lf 13087604776) (lf 1153052362329145452) (lf 2617368583)) (node (lf 15772016811) (lf 8855401020266358947884) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 1130531063107223622) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 1153056754604359702) (lf 1974385) (lf 1974385))) (node (node (lf 10671480971) (lf 112163272949836) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 7527172402059630149686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 7305658325498614562824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248813248) (lf 91270471270436) (lf 17248813248) (lf 17248813248))) (node (node (lf 7896026205551489900690) (lf 100065759117336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 833265998702641304) (lf 1080981565829988430) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321431) (lf 129751768203276) (lf 15101321431) (lf 15101321431)) (node (lf 3506497) (lf 14497120324) (lf 3506497) (lf 3506497))) (node (node (lf 1351717) (lf 10603839518) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 2056224) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 8707745989688981749780) (lf 6912794663) (lf 6912794663)) (node (lf 3449251) (lf 1153056756886061112) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 11677491246) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 864786791201767470) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 138004682965102) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753663525096) (lf 1769504) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 688195) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 7527172407557188288576) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 828737103596027912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 972878685588095012) (lf 3260687) (lf 3260687))) (node (node (lf 10330428896601853558792) (lf 10201186328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 882780298318929928) (lf 1564843) (lf 1564843)) (node (lf 876647) (lf 7305649321597894688782) (lf 876647) (lf 876647)) (node (lf 3375437) (lf 15972810832) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952419553314) (lf 7084369471799921393704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026932878649893058) (lf 1130504672546062372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807456308923179341512744) (lf 7231862349700968775702) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 783715955561054232) (lf 1098997069488488516) (lf 783715955561054232) (lf 783715955561054232))))) (node (node (node (node (lf 1597579) (lf 810737553727979550) (lf 1153049061244076102) (lf 1597579)) (node (lf 57728185999399) (lf 117659019165736) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 16846258284) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722712109) (lf 972878684648570902) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9597722763) (lf 963877534855512118) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 11677630510) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 8781316786604770230280) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 1062957271447273504) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 6641584554839210524696) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 8855446067257749012544) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 118756383260680) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 127554489745446) (lf 3211559) (lf 3211559))) (node (node (lf 12684796045) (lf 7895990176750040891422) (lf 12684796045) (lf 12684796045)) (node (lf 532543) (lf 1130537656284774412) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 82473304375316) (lf 7047258181) (lf 7047258181)) (node (lf 3359067) (lf 17181868148) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 10603487262) (lf 140753998102608) (lf 13221568645)) (node (lf 828755251310133384) (lf 7379562415175108132908) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502125705) (lf 138001863278660) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1062931982679932950) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 13087801408) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740197) (lf 112162266251316) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 74772159660040) (lf 14430134419) (lf 14430134419)) (node (lf 206716105719864) (lf 130856380121120) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 100615582834823) (lf 7895990173451506008088) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810637) (lf 8781713103371979554824) (lf 1810637) (lf 1810637)) (node (lf 3424567) (lf 107764488110136) (lf 3424567) (lf 3424567))) (node (node (lf 122058542669966) (lf 864777995108745246) (lf 122058542669966) (lf 122058542669966)) (node (lf 11806208975238779568160) (lf 1130537656821645332) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813)) (node (lf 3211625) (lf 1071957873766563896) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 4765048839) (lf 4765048839)) (node (lf 11068316684945203691532) (lf 6715425586424339398702) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 1130538759688732742) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 891802890870751264) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745353871) (lf 13690830915) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 8855337975369133785142) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 107761266884616) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 14362001492) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 1153029266142167052) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195205) (lf 135253084520516) (lf 3195205) (lf 3195205))) (node (node (lf 99517413531813) (lf 117658348077086) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 108856349032475) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1062968269248233492) (lf 15638257831) (lf 15638257831)) (node (lf 3416479) (lf 8707755023276515573828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 878307492533633076) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594852366) (lf 105564793733166) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 1130534363923857512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 16375513120) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 109964048269376) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441666201) (lf 8781478916191355863048) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211543) (lf 8560172045895129923620) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 8855446045267516456984) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 137997836746760) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 129751902421006) (lf 1990885) (lf 1990885)) (node (lf 3490125) (lf 15571026024) (lf 3490125) (lf 3490125))) (node (node (lf 100617059377319) (lf 7896071247040891846696) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878448541828) (lf 16845684774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388489) (lf 91269531746326) (lf 132506789388489) (lf 132506789388489)) (node (lf 864780748853870616) (lf 9003056050843736145988) (lf 864780748853870616) (lf 864780748853870616)))))) (node (node (node (node (node (lf 1106053) (lf 963859940656201752) (lf 1153055658179723332) (lf 1106053)) (node (lf 127005875364007) (lf 8265042157312772997160) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 1130533259983028262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 108861718052886) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13490004103) (lf 107214463942708) (lf 13490004103) (lf 13490004103)) (node (lf 131404458746023) (lf 8855337970971087274030) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 1130538762775740532) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852433461) (lf 101160438923296) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 16107044931) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 8855355995265201438784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 8707745983091911983112) (lf 119311374549144) (lf 119311374549144)) (node (lf 3359007) (lf 1044953871812460580) (lf 3359007) (lf 3359007))) (node (node (lf 101715094446217) (lf 7379454321087469649950) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 1130534357481406472) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 8781478919489890746382) (lf 1892547) (lf 1892547)) (node (lf 3244369) (lf 129757942218856) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 878307491057238046) (lf 134154915053648) (lf 1409359877)) (node (lf 57728185999369) (lf 783720898397323308) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 1130511270958104632) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 7305793441184017317910) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 909820592747806859) (lf 900827140743299136) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308920467) (lf 7379517383576880857140) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 7305586267904576503816) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928128694) (lf 1062958370958917664) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47830836371463) (lf 92369177608216) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953542185) (lf 8265060189303468556360) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 1107960283043332104) (lf 2056415) (lf 2056415)) (node (lf 3391789) (lf 828753596270444582) (lf 3391789) (lf 3391789))) (node (node (lf 120958896734348) (lf 810734799580200990) (lf 120958896734348) (lf 120958896734348)) (node (lf 516143) (lf 137998239399950) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 9002686729286012026900) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 9002893914660080746552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 878301994170105896) (lf 1108016364713328750) (lf 13221666949)) (node (lf 1044936279962452104) (lf 8855337969871575646252) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906121) (lf 1130534361507938372) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058031) (lf 1108004265656238102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11610988677) (lf 963880284506996808) (lf 11610988677) (lf 11610988677)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 140746615422984) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 210014640652350) (lf 140753058463776) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782145171) (lf 810731501447970840) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703145) (lf 963882476215369804) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338079) (lf 828739301008474124) (lf 6510338079) (lf 6510338079)) (node (lf 3473723) (lf 129754720993336) (lf 3473723) (lf 3473723))) (node (node (lf 1297089471455674392) (lf 900806792127774750) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 141300197728441) (lf 1130511268676403222) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 129752305074196) (lf 7047274567) (lf 7047274567)) (node (lf 3375473) (lf 1071975470918910008) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10134610055) (lf 13087637548) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 7527091332868290822190) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 130849266335771) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363565) (lf 140748494503968) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9530605704) (lf 639043) (lf 9530605704) (lf 9530605704)) (node (lf 93694038668630720082395158) (lf 12214452278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 129751499767816) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 129753378816036) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188951) (lf 918817892102406168) (lf 31338296188951) (lf 31338296188951)) (node (lf 417835) (lf 123159664394326) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 9529720846) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162439) (lf 129755660517446) (lf 3162439) (lf 3162439))) (node (node (lf 6641602578041397330052) (lf 7379481348182792060968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 138004547862560) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 828744798566613014) (lf 16577781927) (lf 16577781927)) (node (lf 3473791) (lf 1044942872669454404) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 1080971123154092056) (lf 1098987168514834502) (lf 1597573)) (node (lf 8486322021408760414342) (lf 8855355982071061905448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 140754334040102) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 130851950936086) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325701) (lf 12080930868) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664260774) (lf 7896125293534955274286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197556295) (lf 81372987424776) (lf 61028197556295) (lf 61028197556295)) (node (lf 134706416615604) (lf 1071957873766367264) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190675) (lf 6641539518842936737816) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 1080969471202017344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 891787498379329544) (lf 761939) (lf 761939)) (node (lf 3277089) (lf 1153049058962374692) (lf 3277089) (lf 3277089))) (node (node (lf 828746454143238280) (lf 92369580261406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1130484879725854732) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1062927584633421838) (lf 1925283) (lf 1925283)) (node (lf 3473749) (lf 130857722298476) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 89620801552414) (lf 1099005860212703312) (lf 4630618117)) (node (lf 101716168335497) (lf 6715425585324827770924) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1130533261190987832) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057627309) (lf 9002893895968383074326) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797121270128132100) (lf 107215269298240) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632502292552) (lf 8781325793804024987656) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986913385) (lf 127550328799264) (lf 7986913385) (lf 7986913385))) (node (node (lf 84023517546404981246148614) (lf 6641611576436974796824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 1008916274136858696) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967398977738) (lf 1071975467697684488) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3375413) (lf 1062940778772955174) (lf 3375413) (lf 3375413))) (node (node (lf 86441664369572614550798358) (lf 7084369466302363254814) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 16845537300) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 81369229426708) (lf 16443580645) (lf 16443580645)) (node (lf 3473761) (lf 8560181064089500958776) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 107213658636328) (lf 1153052362060709992) (lf 2617319431)) (node (lf 11611234443) (lf 11543363628) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258696) (lf 138001997496390) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957436268718) (lf 1153051257046138902) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 43433863667727) (lf 112161125417036) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 864791189650931766) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 8707601867903835865096) (lf 1761367) (lf 1761367)) (node (lf 141303419248833) (lf 140753461166112) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118209782145159) (lf 98966247473176) (lf 118209782145159) (lf 118209782145159)) (node (lf 7084382990303170461848) (lf 131955086458956) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778319) (lf 107761535320076) (lf 778319) (lf 778319)) (node (lf 3408193) (lf 17181376568) (lf 3408193) (lf 3408193))) (node (node (lf 1368227) (lf 86867056377886) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 1130538756467507222) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 8707691946493453205524) (lf 7449927719) (lf 7449927719)) (node (lf 3375481) (lf 9003056044246666379320) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13355901063) (lf 900815593925050414) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 100067235512366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 17181925456) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990184) (lf 13153894432) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1163400) (lf 123151745450051) (lf 1163400) (lf 1163400)) (node (lf 93696104730989123407757334) (lf 117659958689846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 17180983304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 17181212708) (lf 3326217) (lf 3326217))) (node (node (lf 31337759285257) (lf 83568521494552) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 9127026696) (lf 1548459) (lf 1548459)) (node (lf 140752589668568) (lf 140747018076174) (lf 140752589668568) (lf 140752589668568)) (node (lf 3342663) (lf 1769552) (lf 3342663) (lf 3342663))) (node (node (lf 8412526040113556504708) (lf 7084360464600666636328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 138005219033120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161865) (lf 1071939182068498454) (lf 7584161865) (lf 7584161865)) (node (lf 878288798956634136) (lf 140750642348100) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 1597575) (lf 756694358199435294) (lf 1108004268877463622) (lf 1597575)) (node (lf 22542605918217) (lf 11274977320) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 2056272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 7231952421693516349462) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490266249) (lf 107214598209590) (lf 13490266249) (lf 13490266249)) (node (lf 8781505959233624260750) (lf 11677581358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 666607517010395144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974951) (lf 107757508788256) (lf 974951) (lf 974951))) (node (node (lf 99516071190661) (lf 711652309645639704) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 12885590080) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 9002902895471056437256) (lf 680011) (lf 680011)) (node (lf 3309861) (lf 108862791794726) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850651272) (lf 7084333437505344225310) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 1130504670935449612) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1098997065864609806) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 135255903092846) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 963857187447791646) (lf 140753326932048) (lf 9463472261)) (node (lf 128105521160357) (lf 98967589650476) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 140754334187576) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994218401956012) (lf 8707754997987748134934) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11610988683) (lf 1080971125838446656) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337380) (lf 109963242962996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 828737101985218568) (lf 5839167571) (lf 5839167571)) (node (lf 206716105818216) (lf 135247849717792) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 87421443301511) (lf 7527055291976643887128) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 13422461000) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 9003056017858387312648) (lf 6241820749) (lf 6241820749)) (node (lf 3522869) (lf 1108004266729979942) (lf 3522869) (lf 3522869))) (node (node (lf 104464276177038) (lf 8855256897381701435422) (lf 104464276177038) (lf 104464276177038)) (node (lf 864796144030826654) (lf 1130531059751780372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676933) (lf 140747420729364) (lf 15906676933) (lf 15906676933)) (node (lf 3309923) (lf 118759604486200) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764852231) (lf 878300894926897196) (lf 1153056760509939822) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 117659287601196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 1130533262130511942) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946281) (lf 11006148640) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 963882483530252364) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 900819986267308086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 972868788104249352) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303352131776) (lf 972868789983297572) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7896026202252887867526) (lf 7379562404179991855128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495894168) (lf 14362001486) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101321375) (lf 17181016076) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 127556503011396) (lf 3522881) (lf 3522881))) (node (node (lf 29140078370853) (lf 1080950779504394270) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 138001057775648) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 891794095449096212) (lf 16040927463) (lf 16040927463)) (node (lf 3539321) (lf 891820483728162884) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740061028098481635332) (lf 819754099167117364) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049810471) (lf 864786791604420654) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 138005085618292) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 15570108448) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 1597524) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 900825483825446976) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 972878683709046792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 9002839860469435924516) (lf 3195157) (lf 3195157))) (node (node (lf 10330428900450345598984) (lf 10201235480) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2056383) (lf 1130511267736879112) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 101164599672846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 16375513168) (lf 3391821) (lf 3391821))) (node (node (lf 88859811084653856798556166) (lf 7379517376979811090472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 1130533259848810532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404873) (lf 7305649325995941199894) (lf 132506789404873) (lf 132506789404873)) (node (lf 878297595049787416) (lf 1108004268743245892) (lf 878297595049787416) (lf 878297595049787416))))) (node (node (node (node (lf 1335443) (lf 878300893987373086) (lf 1153056757825585222) (lf 1335443)) (node (lf 57727112241161) (lf 8855446054063609479208) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 16846274670) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564993069) (lf 8707691947592964833302) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11476770955) (lf 1008906383028650038) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 8855401021365870575662) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 6124994647185017716744) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 140750642249760) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044108140551) (lf 6715371531134182948888) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362543159) (lf 123158187999296) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 1044909887320621064) (lf 1810635) (lf 1810635)) (node (lf 3260711) (lf 134151559610406) (lf 3260711) (lf 3260711))) (node (node (lf 12617678988) (lf 8855220868584682405918) (lf 12617678988) (lf 12617678988)) (node (lf 4228309039) (lf 1130538755796418572) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 6789077440436839301140) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 17181884534) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 10940039198) (lf 1099005866923688040) (lf 10000375941)) (node (lf 1044936279962468516) (lf 7896071249239915102252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147913) (lf 118760409694235) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211023) (lf 1107967979624726550) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472325) (lf 918844288233209928) (lf 13758472325) (lf 13758472325)) (node (lf 101716973740181) (lf 12080234548) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 118756382867464) (lf 16309182611) (lf 16309182611)) (node (lf 206715971502136) (lf 134154915053600) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118207768879239) (lf 95667712540696) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 9003074032256896827400) (lf 1826911) (lf 1826911)) (node (lf 3506487) (lf 108863999754296) (lf 3506487) (lf 3506487))) (node (node (lf 35736342749209) (lf 864777995511398430) (lf 35736342749209) (lf 35736342749209)) (node (lf 1441187619047702560) (lf 137998775877654) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15369543845) (lf 107762072190996) (lf 15369543845) (lf 15369543845)) (node (lf 3309929) (lf 1098979471933440056) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597689991) (lf 963864889196724268) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 7084360467899201519662) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388921925) (lf 140754334302278) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171752) (lf 118758261948448) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 96217938911371) (lf 13691805772) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 108860778528776) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 108862657576996) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 8855301930079440338968) (lf 18143619768341) (lf 18143619768341)) (node (lf 499755) (lf 1080987063388209236) (lf 499755) (lf 499755)) (node (lf 1585320401457348640) (lf 8707754992490189996044) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227973) (lf 17181474884) (lf 3227973) (lf 3227973))) (node (node (lf 99517145063557) (lf 123155906297886) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 138001997414432) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 9003056024455457079316) (lf 16577847527) (lf 16577847527)) (node (lf 3359103) (lf 9002902928456405270596) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205152083657170950) (lf 900818892459933748) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 96218744414351) (lf 7527172397661583638574) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 1130537662458789992) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 16509747232) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 15033720928) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 918839882334961728) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622395033) (lf 7305793433487435923464) (lf 123709622395033) (lf 123709622395033)) (node (lf 3277079) (lf 8707745998485074772004) (lf 3277079) (lf 3277079))) (node (node (lf 119307280507029) (lf 123155503644696) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004373065187498) (lf 118756382826504) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876163) (lf 17181032462) (lf 1876163) (lf 1876163)) (node (lf 3359055) (lf 15839461484) (lf 3359055) (lf 3359055))) (node (node (lf 96218610196615) (lf 8855301938875533361192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 1130504672680280102) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 7305658333195195957270) (lf 132506789388457) (lf 132506789388457)) (node (lf 878307490654584856) (lf 9076843027138708570180) (lf 878307490654584856) (lf 878307490654584856)))))))
set_option maxRecDepth 524288 in
private def p29795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17540fc840905ba133c35451bd8baa072c1eb90b50d4e162c267864b081209d43b691b703ed46ee26786a6a113001c00b90888ecf1d9c0b487d90dca01f28dcd0cd0ed146de3d38720a36b149423d44e38b16194a26fc4e309be14ba8d9d12d0f7546c631991358b161a2227ac3df087244d2279c4f30a4613d2870c07121c146be33c85bb0b2946b62dd9136a35717442698408a3531efc03e91a78f4e1bb28d2c1832347018404d430d8bca019420b430b86160dcc18651a18b5e1822379c7cd0de5467e2738416a33b002c0038150a337001c0a9441187be10428ccc1cb01ea058c16f81f9025e1c7c8cbc7c50dfd0b6e035841485af0b6c1b682d6a32b15542b550cb80e2432a8c9c4e508214646557918f87060e1451b4db19d1205660b78db082ab05640098154a31b073402081e6a2330e6c2a391188d270ce419a89428d1b1a4c2be868c8c77006405c908e8c6f18ec2bd8636a3171a1c58b5189834203dc84751878da615ba8c2c5bf03dd460e308864aa3030dac8bfc557037945f629d916884230ecc1da8210a2f70ec4182517981ee054a3e0c74b0f811aae07b811a8d4f1a9c2c286aa8caf3dcc7ba86571ee1427e84f852ea2ef073c2f38210a1bb0eb486e51758a7615aa2b8c3dd0a720ff22b7c5710a3615ba3a4c7eb06d21d643a4517385d645c63f2873d8faa1cf28b7c3dd0b760ff28b6c3dd0b7e0ff28b5c6a50d460c0c27751698aae15aa127c1d1049e008a8a3c051228d459e2eb8648a2cb0b840fc5163875a0f228b0c2750c99457e2ea840787ae101a824d0490d6a3f2a8aec3d700ba10228adc29d06fd45663588fc4a2af073c2f18594a2ab072c0b282e500ee07e48a9c6510dc9454607f84df09811c6e212871aa29f08bc2f180630419453604d805f01d9452e3ed86e6a28719443dd471b8e36450c03d5149a25a1e0a8a3c3d7080e01ec8a2c76722871f6437247df8fbe1f843c45141984244fe3578c22a27b1abc636513b885e108c5bd5139849a0a325decc33055e2ef23c6c7d50f1944de1ee8443226b00f41fd51339cfe1abc73e51238b2a1b0433f852e8e370f5c0e5871b0ece07e434e8408858316d43338631058211e48918632a263175c303512f864a0cdc56447d387320eea36fc6df0fa50fb61ea83ec880b0f5c202512d8fb21d9a895ce571cee0864734512985c227da0ecc1c903b1367e0b5816502e2367a893c4f70a0d41d62eb86048583449c33385b50c6618c433386d10ad2159c369838b0b6a44a423e852d0c9e42ec83a90b1049a0b02894c5b508e619ec34451278cce16d431986310da61b441c58539224615ac13185270c9e42ec83a90b105831a2c160837ea24b0f542ce842907d9448e369838b0c9e42ec83a90b1049a1a2c164826aa243115429a846aa1170ecc8455119a232157a88fc199074204840d7511d83320e9406781b0a2371a643625119877e445e3d887b30ea94456299855ca2271e5c38443d3839a00ec2de82c9046a07b21e8c3d306d60f42888c04707ed443e30b845a883301bc20c510d8ac2442e3658703a0d61ea2275c7d50e0510661ef84eb0bca1062884c5b107e9441e0e782f90462083a882c5af0c0d440e152837ea2030a7418350ff808e046a87ec01902a543ee07b8156a1f3093413546f78fb61bda87bc5bf00920fe23b1c7a70ec51c4e3ed8712a1eb176c87650f381f20dfa878c0f7008a0b3c08d471989ca1aa236ec6dd0e3143be2e185c51f2d104e1ef8412a1db0f7c20a50e98bc217a414750e187be43a2383d0e10e0d41fe31e82928f0341fc3c050eb8c221922874c5e90829439e2f3820ea1cb073c10850e38a760f0a870c7e10f51437e2c5868aa1bb093414950db8bca43661ef8418a1af0f7c2f48418a1ab073c2f48210a1a70e341e7477f8fc21dfa868c7610df31f1437c47c38f9a1f0a867c6790d111cde29c847c8dc71b8c39b50cd8fb61d72865c5e9041d1e4e3f087928dc31b843c047278fba1c9a3cdc7b30f351e5e36f8796a19314f4863c38d0349416e29e905aa18b1d743ed87bca1870e341e450c18be2075c77247c78c2218ca330c7c70cc119ee360867b0a5d42fe126828ea17b1764302460d8af21a92305c60b0af2183285dc5850b16192285cc5790af6192285bc54f20ed42d62ef86a48f8f1f7c3f087c68f931b843e450b38a9e18fc36250b187160f22857c34d079142b61a49064852f0c3c1bc8296a15707440e9837ea1530cac2a7839d0c7e429685283bca14f093413850a5a0ba1b2a830c63f20c1428e22c852e83bb07741c7826aa1430e14524509f81fe06ea84ec74f0e631f74398509b87c20f8c2975099896e136284bc29d212b09341c7837ea1270e44848c1150345423e0d281a10722046a846c29b05d5422e09c81baa11316ec1fd50878e2219463ec871a8c9f193c2c18650a10b1fac1dd87578dc61d5a841c6410d361b1a840c63f0a9e1a6c362507f8f961f9a83ec6cb20f709f43f3872b8f961caa83cc5530d9541de31f86caa0eb0eb4369507381ee008a838c74d20df1f84383506d8fd21c2e3d9870aa0d71f843ef506987920db41835067868e41961c483c8a0c70e3c1365061873a153c365905f877e41763ef87e10e99416e06583c3872606921e0c4a50a8615821adc3c306b60f022b2c45708f5158e2b2850d0ac5) (ReplayFast.packedGroup 6 0x3b6c6b98a05138e06dc1d983af15ae0c6c57b4d738356395a4d3c1b707660ed4104470d871a068a37ec29f02011bde0ae85091dc245543868189031a492477e8d731bea014c72d81ab1de23bcc11980630bba48748e991a105ba0b5c4d3848b1df236ec78280f500660acc261812b02161bdc37e49a793120cbc4d34ef38e1a06349248d7301263bcc2458ede9de73bf477991df8bb2477a779cef11bea35cc72d81ab0616493c92585009de33bcc20e8ef0a49f26cc1918988a46f146c0d14e5d8cd2181272dce5b083a39728e2c5d92389487603185dd243945560768037248e492491b8ee09bef455476d4b2589862c926facdf7083a37d2926c02f0b8e47a48dc84089e0314942b54efb8f0e1d7a386cf0100ca1f7477d84291e0d14663868518a497155c0dc524980ca104a923c5b123d5491622c80a6852f0ec414b523f86f20c3a6bac3ed0ae6101a6b9cd75083a35ca284d23f00c21424005815702a60ecc01b8039037a146c0d0523f81121422781d0c524713bf677e8f0308523be2284c0610a1248fc04d91a503023bd2921c0a108e2443a920d2390b3a00cc3de90cd07dd48fe049911aa47b0dbc0d1523b8b8e101a91cc59d0be948de76f84231dc948d68a484b28a13142472b5233a2be47de8db91c2a3d3118c8924efd8846107477e45098a12469477151d7a37e182a8dec6690c1546ae1d690c2a2db02c4011450980c23b848de809323563b8c284916d1b7205b44b1848b1ae141d685c9074a17742ec91051bd9dc2018404991ab1dc614248b691bd1ae146fe36783d0a37b107424583111b723b740b691ad05ae3bac1598944a35f15e489b51ab88263b7a8b6c0f723d12cbe4b18af7038a0ca45978ab122d714ec1c881a4a2b314ec0d051559dca087476a51218bc60832780cf01083a3bea88dc5071dc5446616e81548fc317a420b47dd8bb6105a3edc5df23791f5602e91be8e37174c38d47cd8bce45aa3e5c04d22a91f160e191188f7301248b642c18c220b023dbc3dd235d1ece02e91d68f630f5c8d547a780ba47da3d2c6af22b105660b881588f47152c88d4759893a44820d8c1990361076e0e481da87d70f541f543f187aa0fc20d9c199036506be0cc81ae835b06640d641fb839607ea204c3d7081107de0e581f683eb072c0fa440b87ae102a386c7590e191d1e3d987468f231ecc3d8477d8f661e423a5c7b30ef91c163d987048ddf1d2c37740058f4e00123b6c7a70ed91dee3e5877a8ee71f2c3b947258f961c92399c7d50e651d163ee87448db71f7436d47778fba1dda3cec7e10f391ce63f087388e1f1f1438747878f9a1e1a378c7db0de115de3dc85768f431edc2bb45198f4a14623cfc7a10a311e763ce85188e8f1e8c28c47458f3e14621b4c74506d11d0e3a383688db71d0c1b440058db600128d8c5b5236148c62c58632a45f175402e848b080d470e02e91c285b70f7c16d4211839e08428c2c1cd230945461f19150a2bf01748af510f87c2443a88ec551223944461ee9110a45b0eb4858510987ba4422341c6c10d05095e0e88256841b073c106420b839e082a22dc3e108b507be0e681ee83db07340f641e9839a07a20f5c1cd03d508260e7820887ef0f741fb43fd87ba0ff220bc3df082d0aa60e982a889830f8c26041e7839a079a1fcc3dd07f10fd61ee83f4a1cf01b4873510780da441a86ac07121a943de1ee90f6a4570d541c48356a45304c4011522781aa008a139c1a901a509be137836f04e5489603290d8a29f019484bc5e121d90c3621e83df09ca0c32143c5850af21a22140c3b1212d083e1178063039e453c2f18281050e083a911c063045e4732391c74b0e45083e10782f185e20dfa910c5df0d45450e8a185f4a43f00f422191a4a21b151488650e7839e0c0c873521d839e08440db51b3a36617d237dc6fb0f75486e17184d315b118ee29e863aa39b073c8e651938bca464a90cc7ab0f171f743c550d780de435a90bc07121ad48560e5827903ed484e2da863087df0f541f741f9839607e2908c5b5219d432e0e790ca85970b2c34650cb85f2432a907c06b21b14836015807aa4170b7435345bb8b761a228e6c5e72399482633c92078bce1a8a902c7bf0ddb1e9c376807aa407184431847c18dde1f042fa51c1830e47028cfc06f233d466602c9198a403176c20ac3df00ca10521fdc017000e0fea8eec18523b947fe00c80e2a3fb06248e0c03901351d062d891c08dff1f843a083688dd71bfc3e286eaa3f70acc261810aa3f30ebc0db51f785be470a8fac3df0bb610fc20a51f3839e432a8f8c38b04d547be2ac91ed875e06f28f5c3dd07f547a68bc815723cf0ecc8bf51e58bb2181a8f1c38d033d47861bc828ca3bf18242be86a2a39f0eac182836d07911f6622291ce8df71f6437d51dd89d20bf40aa4081839602028edc0f5025d467e2ed83df0876467a8ecc5890045475e1eb82e52356470c8dbd1b70ed9475623b84710a5d0c068a2807e85ff0bfc180837ea3a7073c10751d18bb610dc8e7c5b10c1145960e5804f0103174c8b2407f80fe000404051cd85f6083a0bec17d21f5472e33285d70c9947061ee91c0a39344d4318514b84aa0dfa3aed14b0eb9471e0e585d305ca07e28e2c6790d45470602391c0a387072c2ea81f8a20f177488351c188820fea8dfc3d70396)) (q (ReplayFast.packedGroup 6 0x1b8c3eb53318d1a412a314c62d0c521652997c08901e14cb61ce92f98a964be2995c69926530e743644e598756396257ccaf913914c9e95284d8a64b0d041e446638be2198a991c54525594c8634d86baa63f0e4c060819f021a044c0418093049e4bda3efc4b70d3213243ef86c8a63b0ea497c40bd8a7215aa059c0bd01654c6e83590778aa20ea483b53198d020c2a98bc5dd0c094c5632086ca816702cc011445f88be1312989c45909024c4623e930f8b6e47aa986c1c31679080e101830495f32be40e192a116794c2e2a992aca6130eec3a6906b2555424629d90908a5314a4240517185d645c43645307818a03c2974c38f25d102de29d80b6a60b153409493038d3a426205bd0e3034600fc05b810d00454b9e1c992e695f32be457e530187421534094869d03660bac39e8708a5ff178c10552fd8a76068a35cc69b0d924af435c52a187264a8297dc2171e394be634c86c8a5ef03040cf827104d6044c97952f58aa2033c0d952f38b7207b2978c11505a94bbe3f292eb8dbe1af257ccaf907164bac060819f030e03c2975c55307520e2c1e483ab25d62b7c55b869b06321b243f28b370dbe4bb634386baa5d70e2c974c11525cf03040cf52e585361a6c0f982e90e7a1f9495652e38d321a6c56c52e18be21f9436f869b0d724b7e3438b36892f115424b52dd9e02120296dc6410cc14b66320863f15014b5e02f80e295f32be44b252d18d364afc9564af9837e07049688af8a5ab18bc969c0c504e14b469688b3ca54314ec9504af9a59a14ec57c52d181824a52330c6610d954b3e5c4816517994b361c992a0a597155c84552a9876a4aa2964c3a90d924b1e83681b0a58b153c22a8780a587190c36547818d961e0424b52c1827e008a95fc6bb257b1b7c3f252bb8e961fa295cc7470fd14ade1d683ce89b7100426d52b58a9e100434f84b709a94ace29d870ca5631a1c5b152af8d3e1b22956c3a325571a6c36452a981ba45fa953c34d07a14a963cd87e89c830eac8694d959b2a3aec0d58e40a547116c29752a181820692832c3ab0676419294fca09065e2ad294ec04503cd4a6e08e869506114a660fe828ca52f0d0430552958a76431a4f5c0cf13d54a4e29d81a49bff01bc2094cd587560d0c1e64c9f9bfe335402e805b193d33566ff8cd500b2329a6ffc04d009e01446ff529182f645e2947c03b03d5400e2d785b1200541ce0339072a51b17540fb4f0380d23c0a945c0e3013a03c28ffc06723fe056a944cf03051205340714743873e09f43958742a12f01ac84b5287808203c26ddc4c31b751a060348680a50b46e48af528389ce4362376c41b0dd949d60229274a50315640de497d80da0be48e942cf808a16f416781ec92e725cc24e897ca4ff010c1fb527d875642b2887c0a1221d49ee2e384270052167c3e0527984ae0dfa30cc61904ad1f063e0807aa4ef16fc02491ea89c3138426e852e8e2b1c540ed51b38b86196c24491b2a4eb08dc2d99273858e07b2936c2b124d949c603790f4a4df16ac1f6526d8b52076a935c5cd004a12248a352698bb60b6a38ac7150215499e2d884410c1127de16f89f6a4cb17a410651458b9a01440128489080e451403c51b3a366101a931c3ed218a17d2930c05905be07e23cfc78d0f3d497e14e83b1061113c628d84f0a4bb15e4876525b871e429a92cc0c508fd495e09a8100a46716cc0f5522f875a419a291c5230ad539762eb8e5ca44f16fc0f6521387160f24904c37504e147d62df81eaa24300ec0f3511980ca47d238ac6f90e29439e08a8391090b14f40d1447f88fe147c2424f038512178c8724e6581ee489c8bc46818512448225fcf031cb5058e25f8681020104ae07a81630255034e0698d709cb30d0c1e4426384c6185404f4d7587560f2a4d3c02f08c61da23c1c55f0e8a1eaa3b4c4b10f0a1e0c866912d1ae91bce32d8ee88637179c106427384aa1652069ce5701a61da4911822f24b6018c18d841b1dc606347708eed00ae122c2e884070ed61bcc13989a713a237ca139c2f90412055413a827293a306ac26989d08ed3034c18d87691cb2111c72f4e599cb2398435986b51cca4824731476986360fbc772831b01a6018c92d91191dc2106c909848b00ae171c203876b0de6179c873820d04ea1da46f952139db61acc7765119812e0c6a387d149080d1bd638786f4a1f7160c3184ef98c32027e04f82568ed3014c92b40d39ae23b5418d80d307df111c77140d38636106c92d8ee1245e1dac3c3848b07fe49647728ee308863b741f78df300c2034a1f7cee308363be42f890fa81a748bc3b787230ed61e1c3798769219a175402b848b01a609e477483ef21f7495425943ef8b3a195432e85f11dce48cc30883ef05ba43ec6dc40d3a232034a1f7c03307da0fbc22e84c324263baa92dc31b1dbe10f47715119835244640fd5259812a0c6a92bc1ab01a549562ad8504a4a7118489252519df612c2927d15f229212ba90ec5ad0c0d482e2cb9130a3d327440908ae4a2ab0dbc0d2511b8bc2436277ec67f24413be620d8edf09161ecc919920b1dd93bce7778ee705823baa778d1490961396e01791e89beb19e49104dbb8b4e0fba6b9c36b061d271e2d883f88def14942b6431b8636446a284c5d90c110c6e6b88ee3031a492437b850901263b7c770848b1be6) (ReplayFast.packedGroup 6 0x4eae2ab86cf0ad94ea62af93a78e061b2294cc3b125314e96287850d073a1a6499386c8a74706f4124517780d245da9d0c53d034911d6268874488df010413381ee85df11bc23a852e85db0bbc1b182ec842317a486c8559042206ea3ccc549096e1e6426b539f8b7209940f5539d80c203dc0bd8156a737139435351c98b6a47229ccc2b503b54e5e02e91b2a71743349c55143800e43b20fbd14303ed4e5603380e2a2c3175402e865122c14e4e1169386a72301cc077538f84621bc29b7c48926dd46c633591b0a71b122c8a3538b8b3a0fb29c3c041270d1bc62d686f0a71317cc12453878b72099c0f547158b520ad438a47cb8ba61f2a843d08703b14e162108406a707089c0b4807ea703085c03d537f8b9e196c2148219097d4df627f84fb08214dee2a981b0a6f3001c07153779df60fb29bac599043e17d29b9c06901c54dc683883bca4cb01c4932530b8aa64c2c836911ea4d7109493551cb812a1822001c46300051bc63358606815f18448e54003883a00bc25889a70f0a000c37880aea6db1774303531b8bba4db21e0c3c126361ea29b7c5cd228d4db61188606a6d7162c31c527b80a249ea9b4c6670bbe43aa8b0d16103ed4d9e0288408a6cb18448ab536385f61a929b0c5830c714d7e026816100ed4d761f6875d00f54d6e2a392bca3b701340b091daa6b317741065357812e180c2265153a2a601ea9aac39b077918ae04b8240835b048c0d646278c4e18ac2ca5353828a052c011534b84a60a4a9a4c3dd07c211ea9a3c53526754cd62a293230e06157a0a6c3b30ab205340dd531d8b0a15e4347530d88a2112c2ed90d8a5db0ecc09c81b6a5cb156409d81b88f3312543708798a5c3156409d81baa5b30e9c321907ca5830ecc0a481b6a57b06c47f3c7070abd347e7f38d1f0842402a3f7c1c30fdd4a7e20e842b19e52a160fe8290849327245428249037e25928b8c5790b06437e31c866ea09f02a4949424984922bf2786c61308b52a1612489c9150a4c3457e4ed9999e3c3410f8ed89e9b024c07842958b6a437c3194291852a0dd4148464b8722192a59ac54d26392a161248a8515f92be625b879c954f0cac18f8aa6950b27242a9839b150a2cdc57c8699148d2be655a8b3895b716cc0f74ab58a760da2523c6c9257a291a559c621093e4cd2542c7db156d291e19592ec94131a6484c47db8a76424a35cc0c303410da62aa84fb0ad509261c68248855b0a6c980424995f2272415687db0d72413c29d81a302060454542831106860924367818b0add09260cc8a4714122cd455a8add0752154c1c386870cbe1a6c14d872f0e660da483587390492092c36682e9150e18f40f883ad051d2a1629d81a3022a46fc1e48e5914124a7c55a8395075a2b742a992e515111ae61c68a49209e39647a683d1079e0c441a48395075a1ae456d8a07150a2acc2a992e48d731ae455b4f4d9cb23d3456f832314153d3672c9171075a0f147a683730d722adc955c11525e2067c16880bb0b7a07aa7a6cadb140e2a1434d832303e63d3478991dd8bce082a8b8ce59079242b41888ab7167a1ae656f92df070e0e8414d86b9056e075c50546b98d721cba827ca4922e2413c1c6834d07920dcc55b811525e2067c16881cd03be07843448591012602c40cb818f0a0204d4960504f869a46fc8278ab4a2e306648ee92a70d9e0ea42a98387071a424472c8a8922e22b728eed1dd071a424472c83a90a8e0e1c0cc8adf0e92092c5445297897a04028eec1990752154c1c68387212239645428adb22e3092c3a45091875a42ba83cc5f1141541562a983a90d3e4d2a3edc2ad13922be43ed8a48a09f0e248484b27871a3962558c5f1209d1f6e1c68ab1164e1f6c5444b279cb22b7c15f9163156e0c441a692e114152ac655883430aa641dc9568ad695630e348b192d9148b0ea483c47db8aa60ea412586410d961f9c395827d019e2cca35cd06b2555197e1c381d7065e0aea12ec0a904b9192e08a819e857f0eb485642ad93922be49a489650382291494a82ad268e2922156c38d15f227249a489650382291429d81a30aa60ea432a933d0c6e415415f83ad07920c4415686cb26a61f943f387e90e7a1f24385865f0be2282c1a08adf0d3604841778f93036601543ed86a723ba139471b42ad8622195431b8553075218fc325865b1f0e182c94b9275068e2b7c1568ee68c97195431b8f72855b45c435c82ad15610afe9a492d915f227249a48965038229141c6853b252a068c99e8b270caa18dc01f93531df20afc9aa8f46857f19541e293570c961b0c1bf82bf01f2046a9abc6550c6e175c2ef8f930d362b7c1a08a0b0be23e1a9aac32507920eac56f5353a6922be499e86550c6e3e3a82ad33d15f24d2432a86371efd2c9e32a92b725b2193c31b9054948b1954522933d164e188436886370a1641128b8c55307521a6c09091708e931a6c14d87490d914d460ff820506a94d3e34c934d8d764af4364534b82521b3483681b2a69327249a48b3f0a761b3c9995349967a07044b2507f819a41fa9a3c62101862caa0f4c5b903d11cb6385872ca68b0eac861534388da144c2ae534183fa0a3a99fc34907a14cf606190c8a5571514955425f8496097a99dc45508d94ce628393378aaa15b299ac39d0c7e153c33053338ada15bc2aa85068dc7))) (q (q (ReplayFast.packedGroup 6 0x14cc5a452bd8a8e0e6c95e53f3a8824fcaa58c54109a941fe835906f049a0ec483f54af8a9a04a40d954ad873a421497c468f8b2215fc34754ab812603ba8eec1bf23b952a6138804525e509ee125827aa94f47d40f4918d08fd1b6e14d86daa94b134c6f954a38d1a523c7ce41ada31a4a740cf4177835a048c0bb54a18b7a1a2aa47d48f1589527e2dc81eea907520c562549d8cba3dea063c0c70226067a33fd09b0cfe14baa4dc1d3003e00540a9830e811f0d2c0ef808f04794f5610493d500da063a348c5b50d2151de85d830a819314f408980c8a8cf04a48b953ef8ab24fbaa29c21f1e4550261d19452a55b0ec4a3340c98192068213bd06b281209da28ad06b28ee14549565499851e0df429751238bca448aa3fc57928fd1b6e12583870db54b4e31792d2a8170a6c18b940a89c71614271473987521ce497c53fb8012006408d53b9876207f41d4855327724fec1835497969a29643108b6aa84317fca1054958b7218c2a49c69d0d75524618b82eaa91f1a1c5b0467d8cfa1a2a8eec3a923b90a961528306a91b0a6c15b548b83fa52261d890bea14b0e7485242a78d820a9c1bf5487a0de41ac83f5485870651aa992c3ab2649514e2a59452a8ef0a6ca3b548386262bc2a40c1cd039e08faa3fc57b0ca542be1d790aea8fb04948b9547b85460c22a3cc38b079d51de34d8276a8d70e74a3554758e9a51ce83592f8a8e3180c33a546f8bb61652a36c1fd052d51ae19583bc81470a0c051506983fa0ebc834517387461a7c8b992aea8d316e401d81eca8cf41bc835929b06f241fa913c397077941fe1d4907e80930124913509da13a0adaa32c5af0d15518e292847c95d71a6c5755461873a42daa2fc553075206ba9bdc3a926f55156a2a803b05a149be20d926ea3bb0ef483891dc84a70e248b140b984a602e4922545d8b6616bc16b545b8c7a51660668290a8af07440e7828ea58f29141d48553258d5156168944103d5514e34f86cca2971b0c8a5517b84fe45eaa28c5ad0c0e513e2c18632a89b18f452241498292050c01142a18d820a8230cc293051a178c8e940a381461862a25c6790c1a1a22a24d2a509a9511e25e852ea8070e4408c9402a88b0e141df41738e1213ac0b954438a961a7c95784b7024a4c9a94dc553075241bc835929aa8830b442de82d4a87f0e4408c82d70082067a101c3b304054f2614e93c88e731fa438593ac8dff180c1224277873e41ac39c82770dfd50f62ee90e489b3145c26c507b8c820e9c83d9314a87711849375439874e190413e5437875e42b2a19c2231e391326288878b09914beea198ee525f63392a19d433043e089476a54358bee19ba3c0c54f0f01099e13381a6a1070e7c841542b99de3c8c10b8eee857b0e3c15e942aa867332410c8cd2a863161c2c68648a7f71a5408e93faa8331764a0c86a482ef05dc38453f98752154c9fc8a44a85f14849e24aeb8d322baa687c41f1a1d50461d49410a85b0a74182417789d605daa15c26106fd50a60dd80670379509e1c78119018e067aa12cb711822089c60d54238d120b4aa10c5f90b29507e34482d8a09b1414826541d8bb21a92a0dc3a725f150662be860685870b0c1bf541780c2055aa08c24d051a42fc066863d28224deaa0ac293051a178ca09c06323a550468368a4484070524101540f99de4f54791540d8a964c52a05c12105d547762a9911ea1ab477486a820900da13ca0a5c14b03715006a008af0a813145436446c78d2a4b2213bc2770d8d501e34a863d0d995016317826ea807077c1685401944207cc55152c38a9e4b0a9ffc6d51d014ff60c281baa79b4f343f553fba7764fe683681aea5374eec94d81aea7ef074c9f253f5840e42fa83fca4520fe4dea914c53121254256361825106fd0ba609b922884ef0d9c13b82e881c30a7c84a40df81c2037a9f9c68905a94fc6088811900454fbe9a981baa7db1844136427386f20dbc13940df81be008a9f5c1e10132091a9f4c10f00454f9e16982d5008a07aa382c7050ea94f9614f8022a76b018c9da53e3851e4f6c14953e188ae116412b53df80861142139d0ab04e60dfa9eec0412465473603491cca7b701a48e942a185420dfa354c57d0af21aa20f2c1e504dd4f669b8911ea7af010c1fe467f8cfe1652912c451244a11229eac06304114f4e0518256a7a30af41bf53cf858e09ba9e6c75707794f2e301866ea5a70e4c96953c987660dfa9e3c1e1048d4f161c881a28c8f093413646458c8a191c2ca52db874e4b6a98fd2e9263d269e20e89a6a72f108c9cb53758b924dd29e1c53309914a260369288a367108c8d944bf885212fa926c423249918ee004863aa62b0e9c98a53998a824262108c071042116a62d49398a70b01449c25347893a4d1a0d6c54d03594d7e013935ea593154c96452f187224bc28a2c425228949ee112927aa777154c9dd52af87464aba937c03524dd4a3602e928ca00716b48014dbb806636ea948c0612521464e1ef91928f63016c3d853c1875e45fa824d0490d5e1acc7e4446f8b7211ba8fac04923e91f8603887e0a30b01248c253bf875e4b829dec535095615829ddc3a90d914ee60fe917aa55f152c95753b78a8a157a05bc393016d4ed602f8290a767080432390bea7631ea42af53af871e03041408521034d4eb62a68123035d) (ReplayFast.packedGroup 6 0x304c027920c95b3084c17088950b92013c0fc82dd0d82254c61086af18463064352939b154e30524a9c6c112a52ab6a99804f0d823054553895318412a9e2cd86af1846177c60f91b3182d255e372912d237645724a9c2c92941225617082371835102e20d927687971b0435186a5099e0b7462f42e185c2433c12242e19822102c86783710a4e0ddc1bd852b039a16cc61b82e10bf217642fd8307112a255c2768bff07962a9c4a986c106e20dec0bf93f292af2ffc4ab8ad90d32322a4abc69b1915254e8978953063e255a553caa715920c645564895839a16cc61b927716d90b860e685b3186e3134608840b219e1b0c36095330b2a0b8461d802b112a30062158c4e912b084c36088952a821a8a44acc03009e31748a9916485c330042108c7518460dec1bb830704260b8460786030d362252607cbff181d0b86170869918bd31d6600842104261b0435186a5099e13a416e8c0518bf47dc8ae4c0184261b0460085d518be312c35186a5099e13a416e9555238646dc9b34c5f9802175410991650e421db402886990812109461e4c4da19e2dc261bc6c30d820f7ca374c338d8614b42938521189630ec1ef912298534e8c5ed4bcf804a009c5c74bcb8d6a31aa5e2c5bf17831b043444bbb8d6a2e225c6c6af050e30ca56ecbff186d2a1e31f8a86918f119c1f647b38d621a2463f440b86f60ddc18290cf0426149c2958245283a231c2e085f90bf6175c2ed84f708162ffc645440b993e0df41bb828f06f60c146088c1508162db43d9921b17811ece17087b315ba2e343208bca88170df41bb828f08162f0460482e309a62e343208aec88170204390876d08162f0a5c6c69914d9102e17084d308162bb48cc863f17761d0463a4b6d97fe317c62684211719231e0e6837b06ee0c1486782450b66507436186c12a66165412285270a560f7c27b837b06ee0c145e788c716da2f145c58c5d0842312a5e2c89d05c20b945e24b6d96da300c2108c00979f0f7c1bd8377060a084c20d8603179e2ffc60785270a560f7c27b8c8b05c2227634c889c97ff0dc41bb83c90da52f3e5ff8bc518521ecc61a48c78a4e14ac1ef84f706f60ddc1828895118e1a7c61a8c0d05be2f3aaaacb8118a61084620541d8d825072aa9cc410852318262dcc5b185154aea958c350d6a321aa95c6b32a55316e35a8c5aaaa3312caa7c6b3184d55362738dfeaa97552c21184291875552e627841f1879552663695478d6630aaaa2c42318c1550e2de8688aa8313a4629553f8ad61b52a9ecc110d66308a867c2350472306c60886b5184216f435990cf184554ee60f865b182d54e632d8c152a6f178460f55358af21a8aa99c6c30d8207341ee85bf0b2954c613a8652aa5f1acc625552d8d6a320aa95c6af186554a662a8c4308422e0a9bbc4610b464ddc25a55278bae178c120440b80b6134c20541f78b9207da9dbc533276d5496320910caa4706ec1245227863e489aa90c557075e06ea8d4c02b044e171c8d49238aa3f030c23f551d85ba19448e1538180524e028aec5d522b9546e13a928caa333b847df9517856a372aa8ac63f12e9544e2a385610e064eea9d3c545274d5446031820caa1f031413749e58c4227929f7c3af27dd543609083a11e0d542e29d81a6a8fb0a6ca3e5509877a445c2b155078bb61042a82c563222e51aa15ec32b2959099e15e852104cd41a61a09068a75b06fc9d654af874252ba961c3a7258516a601885a8aa0716bc98d542f80523b823efc54b0fbd1d261d18748a5ef0e4c97b4769883a1da2732c0671cc91c6e02e871a948f0e7452342c5858e50bc162550187224fc49fb82d8a9ff0e8c532510b8a8a442c2af54fd86ee14baa7dc1c1104d3fd668184291a5534c68138ff5085634c23f6c1c50fd91c1e0e18706a9f30dac184429f821e0a7aa7bcce1042e3c6278accdd1e2a086c79e53ad87364eb2a7ac06f082d53ce2f48594930b11e44c24267871e0b1c13354f18af2105a9d3d3a70ac153be3588f76a9db04540cb54eba22e0d6aa6ac1cd29a953a63dc844ca9cf4bec1628c1b16e2539610f8bfca9c70e7488654e1996a39dc10f8e68a9bf10b47f254dd87c616442c386a509d9536e9f881a2a9b30f8c2c8858729af1a9427b54d583a209b2a69c5350a662a3214fc4bd053d04b6375812ca98353047b951358b6a44d431c54d18b5e16cc16954c9a9920fdaa67c533162d533634e8e468efb1df43aa54cb8a6a14cc46a53a98a8a4ea2a64c3910232010c0cf4ce39dc63c6c10b8ce2a6d715f49b554c78a7a11ea9e8c1cd27a1531621e80eea51f02fc01152578b724a3a14fc29f24ad4d862bc9360a7d3025c07753d7807e4fa29e8c1cf04793f9e8049021084e347279ac5b707e926162db93d69307261419a831f13053c1e2a38fe7035d0b1616293d09daf15042af4cd7923e0c7c4904ccd9e0e333410c822519ad3336666821f1dad3c1e7838d2b042e3cd2a61c5c30be93c76a618f131e3a089c66954c3a986339410e8cdaa987087c10d8f44a983354c2338f52a97f14d44e654bd870a218aa5dc53516114f961c890ab27ca0dfaa5cc06501dd52de0e694b583a6508aa59c5fd07f94e8606193a0a847164c2c094228e0f07043fe41b18ac21c1c0d853d38722162c9e982a0935f4dc40d84985930a0c8c4d754418a6a)) (q (ReplayFast.packedGroup 6 0x178c32943d38caa2d0c1e5807d0d82307460d8ba30b46231c340875b17fa44b410f821d22ba2dc460884cf07a648848a04b8f8006199c6124b4380ae122c4d34003983e1c64609848900062d0c38c8c1d16471b0ca4a40038e32304c5918655171e304c03e938700062e6e2318b948007304c244807d270e1c6436185b90c720964001859d07962eec1f690cd1735000e0018b98977701f49c3802f17292e6e24483cb0f0a12c25c7c719182619bc591c5b309121b0c5918631183a2d0e230865916852c8e2d983cb0d861b040e68655164611842318c1d00fa4e1c5dd4b2396862c8c46885f70b2928365068c12971b015c245923a941f1dbc6254a0d8e3201f45cd8b8d141a16cc5c7807d17822f12506cb9b171e00cc38c83cb00fa283c2de8a0d176a2f165e28c6a976b494c8628bb4941b318c63f846109862832507cb9b0e3201f45078b8d18c5283e5e38b9b0e3201f460b84610cba283a5e3cb9b0b462e3c01983cb0d82195460d85c70bea49043de84c3219a494c5e54b9b971e1c641e586c30d822f1c63285b90c6219545cd8c630b8e49042618bcb8d1231aa5e3c7190f622e3c03e8bc708c628342618c20978f2e3c3d8807d173a2f162618a16976b171c32e9238973b01f4641938717392e3e5c78c16918f00bc4634b9b8cd631ba5c7c07d171e1c643618bb508c2118c5cd85b3183a4e1c3188bbb8cd62e825cdc46308c201f41678b9b177601f41679387185e54b463d4bbb972e2e7435a8b98973701f459882c70b724a740608b9a976b1c645dd4b8f8e322ed45c78bbb80fa28425c7c07d08c2118c5dc9387171d2e362308a10891f123c3ce4b7daa462f525bdc6c10bce4d8a5bbc6af18412cc602292728f87086c8b2440b8c86190459843cb8836102c3e190f707962b7656e8425084230f256ecb7d083a2dda1e5c40b08361f0c87b83cb0f9b2dec6008c3a8f87106c93b87188ecf109460b471980fa14b4290847d270e11ea2bad13b16fa109c627440b879630542ba80830796102caa5871900c2005c20d807d0d861b04293852b039a1d9c2d985950af2142489347b398aa1d9e621841d18c515d620d807d0076026c1b8837b0f661d9c2ba80488f6701f420d83cb0e3247f41b8852103451d9e20d807d07960df41b8871923ea43dc96a860b18a6551463847199882314c20e8c608797106c38c83cb0ece1ecc03e803b00ca026c3e19553031a0c34aa847c387961d9c2df84f48aeb46b42ba47b380fa00ec032809b05c2310c8fa92e900910f2e1808719085e0f2ca9987b30d661abc5c6895318d51ece29383df039a1484361852d0b7e448c63643cb8d8231043b783cb18951dbe35986af184e254c62447678e32102c5bb475f8d5e2e2238cc3010852305a2bad1fd031a0b520e5c1cb0cee0b942bb872303f50c0660d82e1839a16cc61b422d8d82179438c407d85c201f420d90e10ebd01f603e822d0602313a116c1cd05c217442de8301045608b46318bcb18550c06170807d039a0c042de85d118290c0662682e1045608b48678213039a0c042ba875f0bd21744a9985970ece1dbc32e85f50f7a1efc86691a70c4a309c9c18bc68edf310c5e4802b08c201349ae476780e217a494185e900e21144876475f80fa3052312c02b24a515d62ba85b9183915d62ba807d05c208ac0e68c5b0ba31b0c36083df29e515d603e82e1045a1b0c36081cd18aa31ec1ef85e90b721652180c2e1045a08ac62685c12a660c0403e86c30a5a149c29081cd0aea171460a8c23183a0f7c2dc91228aeb0b841168c1a86030c0432e8c1a86030c042b9cc2718861ad462443018ae615d4015846107da1d7c3e1862480fb01f486782e1045a2e0c1158b730d820c0435a868917110c06170822d219e01f45c1822b16e616f45dd407d87fe0b8411690cf060201f420d92772a5101f6170822d06021b0c360807d0b8217442e68c8118fa1a940fe865280fb0b84116822b060230b4028821300fa16f42df8c7f18861ac40158c8118e2303426784e926ce1d9c5e4407d85c208b41158301185a01441ff82130d82149c29587b3188600ac5e08c7f0d62320460684cf26ce1dbc377807d0f9a13a40b48bc88f670b84116822b185a1b04a9985e70f663202180c2e1060254cc2f38add0d6a1acc5e28c869767196c60f4add85c20c04a9985e704562e3461a4301884e171c02882e10456084c1808c2717662b7491c4bb380564812180cc0305c208ac18087b118ee2ecc0b48bcd0d66321c62ec4e918192ece2138051235219545ff8c888f631b04aa1430198063124180815d02de05a45d990f1178d0c0621385c704260c049b384cf05c2109c3d88bc72a5e1b042f383030d591ec626786c10f62481c6254c0385c208ac60186b5184d300e10982e10456109c028802b240a300a606c6c1240d300e2e392390d6a2b7632a8adc85c30b845fe4b6d8d820f2a56cc52707ba07342df85210d8614b48918c0d12a61abc6054aa788de03c244ac41f1b750b8686782e116e10f2e2f284e50d450b8644a8ad904260b84213804f12a630843578aa70796308a56ccad90ca21eec44a85c905c2084c0e6895316da0f742df95331806303e2cd8c209807300c21795390be9300e361852d0a4e14846278c6b224644f25b6cad90e42469c44a821316da10bc2168c3c96db) (ReplayFast.packedGroup 6 0x1814377844a97031a644714b73a0b618ca276c55509d92cee50783df07ba11244664b258536519a258c4b11ec52c8e2aa84ee95b33d9c76f825b1aa12ab61d69138941f0f745078aac915f22a41f388ae9017202c45981bf10712ab61ef8f62943f173c9304a0f9ede10747aa4a0da432131a503c8f70d0e224a501c3b50379255e29c934892a7280c4a983df17be1074739495392a6280c1f083e312ae159c2b4852e92af0f7c4ab8e7292a7254c46c8ec094070f745ed8e9f0eba3a624abc41d1d45254e1ef83dd1d3e107475548e5885a343a46ccbe10eba3ae2400c09508951dbe1ef83dd26ad1d7e2c385910d451d762b4856721351c661ce83bc8ddf025c30345e19002127440145bf8b7e234425588e48b7f127425288d88593122416443f189860fc22dec03727bd12c67c184d31c150bd6217859d00560fb43ae84b085e30bd4178457380c64702258c04b085e01ea1e5c59f0be90c061c692b6844739dc1118e6c859f3dc41118f4085931074942943a843f087c50f85ef140d087e2f885f31675000e0018c16843b2ff410e8c1080fb10e49244003800616fc03e9137183101f61678301059e30540e680030b7e17442588ad9000654cc2f08bb300fa012437781cd0b7e17442f685730a4e0f7429086c30a5a448c25882c9043e17041e5804f0b7a01ec8d387bf181e17d2258c2cf09620c061808c1489630b3c60a80030b7e0f74361852d0a4e14840e691232a790b3e37780032a6612c42f386c307ba1b042df91570bba1d7ca12876f059e32143598c30859f1dbc5d98003079601f4244871926de284c1678bcf0f632614337476f843e01f463d8c7d270e49ac5cc475f80fa000c2df8b3100920b2437786c307ba1b0425891572a66179c2ee9141043e01f463d8c7d176e2f949c3816b228a2e6238cc051043e49ac8d9859b17391bbe10f807d170a4e1c07844b196e201442588655043e000ca99807d00920f2c60e8bfd270e2c8c5ca845d004a1bbc60d8bb30ae601ec37286512a36193a377cbfd0caa175c60f8489184a493c2ad86d08963000ca9983cb0dde306c5fe85d7183e12248af876b0f0e12c460c845d088243da377c6ef16e217b41ff80032a6617ac10f807d00920f2c02885730e321d7c03d8025172a4e1c60e475f8dca54744ab4719843e01f46038c09270e49ac5c946ef8dde2ff403e8003009217b42b995330bbe0ffc61186b3155a30422dec5ed000616fc03e80270b7a4e1c7c98bb90d662cc461745bd800616fc03e8025179e2cc42de46ef800654cc2ef807d00922e2c3598b7305921d7a312c48b09122ea22decb99173e1acc5cb457380e60df41bb94e728490b8606287b8843f000c3dc807d23ea14b4290861b01961202001c1cd164a087c2e8859700e217a400182e10f6201cc4a983cb0ae6310c015846107da1d9437790e121b211442738bc9009a01e40b28be48ae70734592821f0ba216f403e91f300060b843d8807312a61c641e5857308c23084312942505f644fa312ca030d5e11445b68c228ae70734592821f0ba216f41708573164a087c03e91f305f6283a10fcc1312a6000c1e587b1164a0b8460d865d0c4a43343de937517f9000e60e821f12a601f49c38b9b039a2c942dc82e100061dbc621421f98262c941708c1b0f6200ac0398b2505c2254c5c084510e320f2c2ce91250eb6433432887bd043e2e3c5918a0d0caa530a5c7c21f164a1ec45c78c070b92013c0fc82dd0d3608b47c94b8f964a07342e885bd171d2e0638c83cb00fa280c10fcb2505c21ec40e68c1b183a087c2dc85d117f91ec600187b105c230523d8c7b116492ca62468ba4964b000c60a47b1964a306c3d88b70941b0f7c36186c1039a16e4a9b85948f63000c0e68a0d16521ec41ef86c30a5a149c29081cd18e631dc2dc86af224631e2594c03b12a61c641e5807d0a4e0ddc1bd843d061a2e0c59491a52a4647cc2318bbf15aa2f4c1728bee965300ec1e5807d0a4e0ddc21e91a52a462f9c9c38b90964b0f2c5948b81164a31f4638852706ee10f484b93a317c92c961e5852706ee2c946238c41087a425c6144b25807601f41bb837b164a47cc60c8b8380ca10f4186809b234a06341844b2592a6118401d83df0e320f2c03e86c30d82073460f85e10b2a16f45c18c051816019421e91fd164a2eb25c1c065170608746088c19087a2e260c6809a970717242f0865d0b321b0c2fa87bd219a494c000953103ed2e0659483df0d861b040e68b83170e17842ca85bd17121abc5c58b6d17012ca65b883cb12a61c6432c863d0c36304c3378461165210f460c4b8f99061abc5b68f9296874e8c5ea4a0d988a16e43b7c76f1865254e0018c4f05c2318c5068003189e0b8463183df0d8614b42938521039a16f489189532a91283663586af18da2db463040038006305a1e9c6c322cd000e361800307a6175c324866918490f4e0018c1307a611842318a0d00fa2d0c9c3866717412d0e60983d308c23072506c719164631ec5068b4287a7306c38c83d31646000c1ff83cb00fa0df41b88b43141a02a41388b8f007642e40f54b8f983a113432e8b2896871b0c1be83770c92193c2f1828c87a7306c00183d30caa0f2c5068b431745283603e8681172a2ff4506821f01ca2dc25a1c48b1de22e321e9c003182628345c783d2918f)))) (q (q (q (ReplayFast.packedGroup 6 0x53640788545023a054403983af11860f2418884830aba1ea43d6906b09d605d43fb44838bc205d4380906b09050a0e6fb8283042a50ca381c7032229217699e885c918703749f483af02ae161c06e829323f20a441b7897d07911fde40192c30fed229629e847c905722944158eb3116712446b548a582ae20ac244848b1ad921860ab83df1d561224767485d8d5a240c42e88bf10c23dcc2c6857f0c712186452886110cd22962bf885d0b0e18243568903299615142ae87a920d64c8c45288af86824d12454c25b1ee5224e31092da90bb217444986ad0da1224e2c6857f10ba18d4449890890bb0e34449876f10c221742238f6e90bb224c007857f03d63b8442e8587002e03bc42a94f7041a474c8b188a784fe0bc2449c6ad120623a424e88de90fb1224474486182ae16342bf90de90bb055c1ef88e9182e214660a8489183d1ab62c6857f0dde1ab436785690ace2144319895710ce307484d485187161bbc35685670ad21b3c2c6857f10a2416c3184851a1360df461846ad8a761ab2423c423085e33fa421c15707be40f482b8489203d20ae0ab83df1d4235a42468ea88c4b20ac3128c6909222e9a415c15707be31645948c4e8f9b2b743e64827818a11f240acb730c611ab640a933d254216342bf863510ce161c2c890d306ee0eac84d85550d5a22747c9481582ae16342bf92a1178a18e43384475a9ee3b820abc58d0b0e50c40ab890308ea1b3c61e47a3904e1ffc09186991ca911d63d1815712061bbc23a88bd102a23341ce84f911ee23f42a5869925f21f943f487970e164264606811d024a210c4528557076606ea23ac7a302ae240c45e881512a606fc23a88428f47055c48186ef09f61f6c45e88f711fa224c30cc6990a96291a23ac157120616342c392a90ca50aa684d837106fa000c13542839e2608647a24157850621845e2863d2996055c6208475076a0aa461d44758fde538c88683a9104d055e2c685870ca650c45e294cb050621842a2863d0afe0eb41808667186611d406e815688eb532c617855c82af0e348b183ad0a8a15fc0108017187606dc8f7851b02ae0bf4386906520d2157459887a91dc241ac3d18850841f0e2c10742a990c215145e2863d0aba1ea423a906b0ab21fbc556428390c22f14a18863d0b1a161c3298619019a0374141828b105639cc42382a90ede024c4548248908f42b461442a98b0e15fc007859125ee07b4770885d21860e341a182a90d4a211c1bf869b18d920ae2a2839d0d961fa4385887d29c64dec29a882a90fb0e741dc8c2b03864b1441646198b0e16343298861178a18f407794ab012a186443e8395075a0f74a6588af114e3d4a457c54529c61b2c0e187e910661e4488a487d8b0e163432980ef2956186404a88611165217643e884903ae2172453c8af114d22ce7398249141e06348618c288c33005c1da8c3b25da4b940db851b0c324e7491e4861978a16342c388b30ca622fc06e8c0111862f142f081c5167650c42c3858d1166194c06e8bc5076a22fc940855b07be0f74468485190a222340eb886091872f14459863d0b0e1634a188653076a037445f92810ab60f7c1ee81b7023a230c59d88d1a1a619a4282844891870e748858535274a235a459c8c3093a20b445981c1102a18f452287e50dbe22cc46184a7049250c41ef83dd012a200427e844d0bda19a447e8c290d321adc99f8a0691872f1446f48bf917e234425388c2917f127425088be91672f1431e88b30752532c88548b3905a127441548a9a8620f7c1ee8c0f0cd23fbc80984211a5111d631e87a90f5641ac3bf86cb0d8a0d941ce88a9116622ac22a84750925310e28d84f697430e245d04c418b1a161c3294c3d8602194a501c0dd140530ee06e81bc986f0e6ca224c35986a30dc82986b11fa130de35786b51fa930d67e990590d664142484d03710cf2424433862111bd0aa601085911cb242b41544c33872603040cf80f104de430c11a8b30913b1a6c44e4c31800609b2556d10b148a30c2107caad041e48b2618c39d104d30be3d4906b148a210a616c00306fa0dc4136485ba75a41c49aa47ef90b61fbc3ff485b838a53ea423c879108e075c42d4c2b9152070c4154c299086070c45e4c0f87be0f746078d1f083e309e2138d00981f0f7c1ee8fd711ca402a606c815275a23f2605c8e30246200a603c5051d812f1e20d8bc6980b445c1de4c03893a1582600c09501dd2fbe2a1854710590f3619d83cc96772cec4544be78d363e4a5f2c5370fbd2f6e1ef855902760534a6c4bcf818203b25e6c0c1214d2f2e08e81749793075c76d4bc78a16283a065c3e107ba18bc0654bc18042003c1c98bc0978b0f841ee853d018611f25e0c0c11777046c0cf4bb9893e4cea5dbc5f11f992eb636883ce97530d1c1e84b9d873a2e725d2cce119ba11846734ba1867635d235cc53d0d712e7e1728fb4973b0e0ca3a946a97371a6c7cd4b99853a0cfc9784483a6462292065c53d0196120a5c9c3ab28f12e3e381855c96771274455480187be0f7440046ef8a761bba3afc69925de4be2377cb3b0dde15bc33491690ad615543af8b91171e0f7c1ee86ef08961b3c5c94b97866a52b25c9c8bd108606fc04a8814972323a442188fd0d323adc766848d25912e3e50788cc971708e40f646ef9676161c2bf83df07ba) (ReplayFast.packedGroup 6 0x216a05ac00f016a4a3a1f1c00f017645b21efc3df1bce32dc0b08daa87bf367c648815f19450f761ee8921065624721eec331066e27ba152c00b2335055e33c82a4803b1ac481a4017864e0d6a007c475003a055c3bc839d0b7e240c1ee800f0d36005c08e81411e0e14cc44b4017801e11d400b83e307be1a540ab8c43212511d63bc839d0b7e240c1ee857f2751005e23a869b002e21e223ac01d07ba11d42508625002e221a312d2c320da4472250c01710d111d600e8779073a16fc48183dd002e222c9db87a90f6a41fc3ab944510ad005e00b85bf12061de41ee838308ea541200ec157002e1de41ce85bf120600741ee800f105220cc29993b727521ea434a862520d6050441684a12586206c2c8881f070654122c8c33f24bd055e00b87790b7e240c00e8bef07ba055c99487e90f2211d42b141578d3223f200bc779073a16fc48183dd0ede005c9d48591257a03340ab8b808c4b007434d88228b23007434c88388b0f134c751457f8b7e005c481401d801e16fc5ed801d07ba003c2c3857f0b221a8c36a86891da63b4444e8b99140d16fe1ee862512a623321eec00f0b0e16442df86ef09f614ec3ed868f0d460f749658557113a426c5038c8687bb16fc2c385910dde003c27d86a30c4a0f7c12483dd11da2f1434c88d511c2126c200901087bb16fc3128249001e1f6c34786ef09f60f743d1888d178a1a1c46b88e309360f9c7f547a38f46154c3bc839b0b7e1894124800f0fb612dc34c92f9148e1f943cb84d50802221a3d1c5bf0dde003c3ed84fb0ef220cc41c8619103d1e3634c8a468b7f240c2df801d18511dbe00784fd100116fe0078bdb0a8a2f14a6587790b7e238c46b849d0aba1ea48359329258621c406e92ed113916fe2df854526561de22dfc00f0a8a2f14a65877907be0f743f287e90dbe1e443c680950aba16fc226876f0bda1f3424e87a3109d1f363bc884d0f471a6419a86bc8f1b15145e294cb08ea1572312c625001d1de600e88bc8ebb1e343bc462589fe1bba2f0c699091f152c25b85330aba1ea483587930d921b1426a8365091d055e0ab882a8b1b3acc4598ea088eb2f1445f43e187060ca41de42a98ab2280a00bcbc52995003e00788cd178e003c00b86ef0ace055c3ae837706e2178494988cd055203940de83e085530f7c1ee87cc802f1bbc007853b2671003e23a800f002e1bbc22381570ce6055c377875d06ee1784154917f07c3189443342a98dde159c2b4844702ae16342bf83e107ba039433782a90e6e18e22f0c6ef02ae0f7c46c8bdf10fa2faa23ac01d0da611d400b86ef12ae236223ac0170dde13e442e802111be14ec43384752135005e3f78903001e005c4be8bc50bc21e8c223902a8f47055c33940179206003c04b8e810b0e15fc303801d02ae005c0e288b710162ac4424401782ae203c40187f30c7e2ac2007c017001e240c3d188430ffd202e00e88b70c7e22aa3ffc7ff0836055c2c3857f07be0f742268bc50c0e16fc10990131a5240ec7f78fc3005617340b891470c7e203a3ffc01d0ede2f142f08d291f8605c440583350ffd178600e85e1038a2cea405c01d10920cdc3f947a3801e005c1ef83dd1016210c74f8eab198e2144007841b07be0f743d1844c90a300ac02881571d9e106c1ef83dd0caa113475c848926de269c3b4821b0442352c2308e6b1cce4e4c7654843801e1fba405c01d02ae0f7c1ee8e831d0a32dc7498e8f0056014436b8655089a3a1c33584891d1a11843b447a3803a055c2c3857f07be0f7436b86071d9e3a7c7558cc71d72218410985cd0056451a007c6ef09f2005c474800f11a211d600e85870b22155c35188f710861a6440540218a42149c2b6400f8afe164434486ef0042003c2b4875d06f60dc400182d303db046c0d140178b0e0f7c00b83dd03da112c3d180ef0fde13e448480dd0eba083423a885111d111d6001847510a924262c385910d46055c5c8875d10ce305c428c15707be2142433c01d121222aa3f7c01d0da91e8e1ee83df089600740f6835710ce1e8c27c89030fde25f675c895790c223a23d1c01d03da0d5c1ee83df0896219c3d188f78042005c0a98eb91be22184605882c8f47008400b8153003a161c2c8880b0d461e8c47b8909900606fc41648f78d32210a433c14d24aa237c48141ed803a1dbc369886712061dbc109841b02ae07b481d8bc50b7d07b61ef83dd1ef63db47af81ed19dd219e43388df8aae234629d856c90cf1dbc109858d0afe234446f890325422f1431a88671f29237e20d801d02ae0f7c1ee87ef1d9e3a7c7558cc700564dbc75c48d18ede217600e86d283db00ac9b7401d91a2007442e858d0afe030499e863110ba15fc007921304de0d341a481ec91a3217400e838b0b1a15fc060933d0c62482442e801d0b1a15fc060933d21862f048f18631279d230e2698e708c37186c9a347f786764402380c54526291ab61d3952481970eb485f401d819621741c581570b0e396400e83ad049a42449f1401d8b0e164442e838b01963964352801d075e4efc856889d0d1e281c7cd401d90ba005c00e80e3179d120e060826a82eb2e3c99140cb90ba161c1ef85910182431c5e090650a361a9406594dd113a3e0a065c6ad120621745e090650182431c28d91e30206032ca65838b07be008400b850b0a0a)) (q (ReplayFast.packedGroup 6 0x3c9fb45cb801e4f922ddc00f27ad165600793f08293003c0a442e9801e0ba206fc00f01bd09ce00782728aeb003c9b240b7801e02da277c00f0c5111ee00786448797003c9a9437b801e189a059c00f01650c26007931e860b003c732424f801e093a159c00f0b29008e007802284db10aca1d4243a1da160c22d422d884648d45c6421d80762e2a0fbc1f708f63064184821d04865534121837706f60c14116826d0b760acc636842918950ace15984292a8d0ace2dd954e84db090c1bb837b060a08b4a95424380060dec2ba85ed0dde46b43608377047e487c182952b235e1a9210ec30908f617b40fb8003047e090c27781f708f60c2410e852706ee0dec5e98bd7037a09b44c387e90752154c38581af023a0f2a136c1f708f60c2410e824309de149c1bb8bd317ae06f433c93bb130d090e0fb847b061208742f6800304da090c505426d83ee11ec184821d183217b4001837d0d820dc41bd805f047e47f416889f105661a2c2da826d13c603942e544ef861211ec2f681f7000608fc0fb847b06120874425852706ee0924a14952306e214840d181a501ee0f8a184c68f0ec6018c34784ef03ee11ec60c90e10a4e0ddc1bd87792a460c2410987a300062f7c5e88beb17c22efc2cf805b23651e8e27787a28ef33174a9e468f89de30940fb847b0ef217b487086ef17fe00f434787a38d86231a3bcc47b21c215d23b1c47b0bda07dc0018247284a282a277cc2503ee11ec1b8837709de0f2436a92a90ef11a3e987866e89df4384277431b807a0fda184c31b061208222fccabd146e1884563447b983607dc61286c30d8211ec2fc946517fe1d8c0018c1117e61e8c5b88c1704421a3a3b1c00f27a25082347c9f10856109460991d1182917e6001837106f617e223dcc1b03ee000c1b8837b08f617e634782d288f7003c61281f718361f2c1bb837107921b0c29686c10a421fbc03087630da619ac400847b0f9a17e42ca85ff100517e6290837100c217e4401d1fd03451fbe3f788018b621ffe01e91ea8fdf30941bb81f706e20f2436992010ffe17743f747ff801e30940fb87cb06ee0dc41e486d30cd61484296847b0cd248043e686c100060df413686c306f616542ff87ff060a018c9ac829301ca172c51b47ff801e1b04361866b0a4214b423d87cd0b2a17fca0987ee8fe70c748ee47ef8cd219ac164876e8f9b21fc44188850936305a3e5c6c1055651943d147b380721aaa3b1c37706e20f243b147a3800630445f982b118411d8e29385212a7d0ace001876317ea2fec1598baa8ec72ef415882b5176117462d683d28b97000c5f98b9504b63072164c2c9182915ce2ee823328250f4e335863287970c144fb41f7800617440fb859f17e507de0fb8c250b960f4c1e585730ba253945fe87630f7e469c027800327022fca3b1c5c92a7617d20fbcb710ba215cc61283d30b960f2c3b1800317fa305c5f98c1f17462ecc2cf821904f201540fb476386ee149c5be800301ca2ff460b8bf3183e2e542cf821926fe4e5c6098c15007a1d8c3bcc24917a91d8e007805f01aa4924876814523b117461e98c1a8ae70f4c60d83d31832305c2b9842916da304c6118b770b771b042dd43cb9836305c1e58573085e10a45b88c1918262db48d691408797306c0018bf317fa08642e48c170d82174460a87632386317c32884cf0f7648841e58c230cba1abc60e82c118411d8e36082dd216a1a6c61145d18a4e0ddc84b8b428b970f4c2e5852706ee306c60b8c1917aa17449d18573085210bc0388c1316e200f4117c22f171117462938377212e3c0c2b982f92a45172e1e985cb2a76306a2e5c3d30b96000c29383771836305c5f98c1f0ba230542448763140a08945b8922318462f54a91869b05f22b5a3b1c00317e6167c109822f236601445b845d1983e306c2e18c170b96073c2e8876304261de460985b70cde2cfa3bcc00317e60f2c3de87130b3e00d49318461183a076c2da92df18411d8e293837721962df2377d54b0f65172e8708573983613be60b842318290f4e0078c250d861b041e981cf0bba08c45bd85950c161bc48d085970b6219a40018c1717e6307c60e8c131842308c0e480350c1e11841ea85cb0cee1e843b1943b07e210ac5d7857316e10f4e61283d31832000c5b6919f09de084c11d8bfd17e6308c5ea8bc316e200a43e544ef96da467c2ed91d10de21484296847b06f60ddc1878bfd182e30746118c13178611841728ae287a730942778c1518320f4c30586690cd61bbc3b7877905932ff460b8c1d183e0b246094779831a000c1b8837706f61d048d6921f05b20c3c1aa476f80062fca377c6ef0ecf000c5fe8bf3042e2dc2377c37d06ee0a3c5b8876713ce1bbc50243d3801e3054361837d0d820ddc11d83d30cd217e42ff828f0b2a2dc43b388c110de1bbe3218c1e87a708ec1098c1509de0f4c377876716e11bbe1be8377051e000c2058bf9170e30246428c6900521c6a295c52b0c8618fc54f452b952a19045aa440b88162a1c54044ef8a4e14aca0e876f05fa13bc60a800f283a0bf42ec86c30d821de43d1823b0dde2b723d1d2671826107460b47798a4e0ddc5be476f8d82176435146ef8b62165400691ea8d1f1b042d786888cf30ddc1bd8695060e44a22dfd2df156d15fe07d909f09430dac0d144758652) (ReplayFast.packedGroup 6 0x155c29d86d30ad909de301862a83db1604429888b0fb209dc0f68593100f217c345887d1f3907b624187070b12005429d856d0aaa43642b7880703da1604006839127420ff49ab850683db0d4c0f6836b11a1201e24187070a7615b42aa856f039e073411f86030a0d09de3ec8853090609dc443883e8d4b201c0df883484ef214c24187d9111616040e7800d0b260734460834b0daa1a2c29d887d04ee068c0c3818b0482180c12491eb1a6109de24188c1069621f41c9838106d61b5429d85890b260d1435285810d160c440e781cd0126209412083690bda19a4a2b8819103a3e6c13b8876903b21ac2a992d084ef21cc13b48198b12164c3528821103a206441748d18b12164c35188d09183120c41fc8b9102206fc41f41ed803e0034383853b03d922d6a5e94ac9117120c369885309061f640e781cd1116090404b80930e0e14ec99947078e0e22d2445c8530b12160430280970b02163c44586331f2a2304503c0c301e11f664298a07130e0cf43ec4a078b02164c345887d1cf921b634e8e7e904b0e741d483a7104a086c43644838906054241dc1d1039a47c40a8480d9db2203479d82171a692036112821919b11fb60eb82ba8e0f1fb441d88b50e0e06fc4064a0587224e824fbc24b28711fb638387ec916b209438388b493e33ce478582171a6527be34d8e7e8fb316242c986a50fb239fa4f3c5890b2623e435189e38d3239fa3fac8070b12073c2c981d30d461fd4a5649a79f4e3f3c2148fbe90bf0e4442f4987872252da4bec1cf039a22aa313c4f92329078e0f1862692e7091401d823e92d748dc0dd49678bc60a248c1495782ba141a4a9c2a3252d24268dc88d8920b1184a1d865924a1240e2d883fc91fb133c8ed48f7884a4e32479c0f50e2923b600384128fdf06e40db851b0fdd23a6024847e82c713ec0c481630d450b3e1678ee091cb0cac44c48a99152354a130c00304c111d61c1847491c7151499543f180660fc2470c42911c9236e18b947c916f180445b47f787561fda46cc423171909ce1ba82728d1f11cc347421d8b66087246bc00317ed235618c92be8c8b0e4432248d1839e526a45ec1c3257922de1a593ea86fb0e84a05427386fa09ca450c24d25a52266602855e90ff0c6443f4883818a5012241c38b03a20734241485f869652da42cc393090509de42c829b10be1a7435e82770f9d21fe14d917290d31a6c13b48638b56202a422c1cf116e3c8c10c8f8c90331a1c5cd481787620c3a330c63f093e19823fdd4d50de223323fac311060d08b6245822c8fe30cf443444f38aae06ea1f7c4f90add0f4e4418d4910fe3512169d37b28b6291210dc1cf03a20ed445e41518b260f4c1d585890d4a086c43183ad075e005400f82d3068e0d240a883ef0d36073c7908e1303e6206409087f487df205c3f8869b0242384a169c1cd07a60daca5a88628437218c1e983ab06d6074c0e6821b108a0d1ca11421b8756084c1d7882106d616240e780150b26074c0e686a5043613cc16982d9078a0d24a158f9f1d02470434c87fb1f0a13e444c421b8b12084c2c081cf039a3b5477783c505063b6c304821b07de332244fc6651dd113ce1d585930b121a9410983af039e005400f81cd113e085c10c8215114250ac7a78f9f1f1a0d2434c91a102a2226421f844709e5228610985890b02073c0e683c50506336c30484471e85227e2c482130b02073c0e68f23078a0a0c78986090442334c2238f1a911f190c06790548ff7227c0e087fa90c70f4c43183af07560eb443948778d3621da439c88f107e228443983870332154c125874887a70f4c2c0859310f21a2c43e8c2087a7419c46883d310a51f6634d88a087a721e4164c5890b021824303858f039e07345f98767184a1f6421f866907a60b22468c8d511a221e246ac3472901234642988cd839e073460d8bf304322ff2460c8c110c5231e2c485810c0d2306482862111b522fe7758f1f042e33aa45ec0dd051922de0e68eee916710a493148ab9db6336c10b8f1282b3056467b816d193105660ac816b1b9922760b881651c39225e961905d0fa5223629c92dc9117163c2c0905b072618c4a6a488781264f42411c54d0246208a442c885110e375c2158dd0910f10842128dd2910b3254649841d192d220e73c887f84b6395a43ec88f0d0e23ca43cc38d215521c614d949090df176c907486983fa4402433c55b10ce25cc4b54867894a12ac4b3486182520c6434e83a1211921769b881ae90670044003883290b70a7419f82d490af11ac28b84c690ab155c3bc485182463c1a427cb8f258521361da80dd036d212e1f3853709990af61c182bc9093131c421c103278920e634387de9067155c17480d9037120b61c6853b252620ac0d14487890e12243a287e30d8920aea90880327811c160bc8705077920a62ab917f001e06ea411c1bf073605ce0b981ae903f0e749d442658052085c027908703f10986130826506fd206e025817100ed203e21184ad229248ea405c02b0856013c9ae4803813a00fc0074801837a1fbe1b581a48fab01ac20947cd88fe461477047cb8a66157a23ac1bf08e91e8e25b854109ad1de629c856c8ec704cc09e80b48ddf177c3ad8651225a45842c587d48d1f184c050845a801f003c8394679801e4fba322c00f29b518a600795008c4f))) (q (q (ReplayFast.packedGroup 6 0x542a1dfc3f707ea001c92e41af835e0efc8be41af91ea126446588410f6e14dc1ce83d507b60f5c1ec81990aa61e743a286a510261dc43c487e30e0e131426393bb086206ba3dbc803156a23ea352c81311f61a9442043bf877e201427d88f50e0f14ec29b839d07aa0f6c3db884110261c1c0a692a9066e0e14451887507761d343a788690f160a6c26388431121201640188fa8f6f06fc40943bf877e1edc40247fb85ba1fea3dbc4fb0f6e155c84586a71cfe200c34d889a900b0efc22e83b909320f541eb85071082204c19b814d11461a6c73f939b1d2a3a14a6483528f3f1e7c2634707a54221921dfc55303320e741ea83db07b21c1c29d881d0f3a1d343c48805098e040c0d18381077d201640888048e0f12642a98199073a0f541ed83d707b2206440e879d0e0e06bc3a687710f121f8c1f093bb1112220426284c708631abc0b084309033206440ec53711e920662a988f507b20f6c0cc879d0f1214ec1ea8848902313ec40188ea9013126446584a907aa0f64234846b0c4202a48718864900f23b41fb47b7900620da3cac4f9230d126647387b70aae280c3ca83d707b20e742a788752586190c3f287e70fd61cf43708757093203348bf924b07660474451869b063e0bac1ae83ba8f6f1edc4204803873a1fe23fec103020e4f1444847fb8d4e21b23fcc3db07ae1a6497c854b289114663a285188feb127c3c0479591761edc23d88408e131e543c584c6835f06641ed83d9035d1a962a693ad0e121e5c35245198fc64be20d7c519035d1ede3b188fb0aaa1eda3eec53b0c4d1ede3db91748a1f1d1428747b789f213fc3db88090ec715341ed83d70d321d8c26a47d98ce6111c07747b789f223ec2a686a50ec71e5c3f28b348d4b0f6c1eb812309ad143e3ca86a4899b0e248ad44cb8996143c266426585ca0992101c29d067a500c10180228e0f0f641ed87448d4b1a6426a468b8c861e0233fc393179919e618f83250632250a322c06b0fb918a61f19155014d172e08683e28b77155c2cac1490375164e1c283ba8aff15fc297458f885e01fa2c4c5b50c2606d2006c00d10051606006883289df00343b144a1801a20a2241c00d105511ee006882c87c700341f140b5801a02d2007c00d001d0fe6006867887970034322437b801a18a2182c00d0cfd0ba600685ba85a300342ca4149801a0522164c00d05d1037e00680de8567003427741eb801a11ea0e9c00d07950746006837a8167003405940b7801a02da0e7c00d0609073600687b6836b00341594023801a008a0a8c1c12a19007e13081ea803701648e340158a7215ac29280c326222232006c00d07f2054400f821303a6162437881cd03a21a2c1ac90630592005400d85810c12106c46386691cae1f647398e791cf6111421f8e6f05a239c200ac00d07f2054400f821303a6162437881cd03a21a2c1ac90630592160430485ed09060c444128015279214ec31381b513ce22d4352401582a21a2c00f821303a60e441ac400d803e05440e982130d1612840e88015001a07340e792fb01360c4442c853b0c4e22e445a88f88943007c10981cd039e074c46681510d160d64895801b8906054434581d3001a074400a801b0e0e0ecc2e5448382a21a2c0e9801f04260d5a0a8c1cf003e073414183f90b12084c2c086070cd6074c0e88483066a0cbc19c87f902a21ff2241c01f042625f40e781cd050616242c08609087e111420d83f90c0e19a43358edb1e8e3d047a48f3d09060b46244890482a3418c0a841d3803e074c19a81cf003e07342508283042616242c091cb12f9074e0e7801f039a128414183f90b1e16043fa81d302a220eca6a80c50cd618c20e9c5930fea073425081d3022a0b423fac36b06e221e445c459390f6073c00f81cd09420a0c10985890b02182404a832f12f9128625085810b26074c0e68391022a507a250c4a10d170fe400f82130b1205441c587fb0d15128625088b88d170fe41e288788943007c2c081cf0b260734250868b10fa22fa3ecc01f039e073472b8e69042e32d231cc19f03420dac315c51b037512861dc801f04260d440c0818707720fe42c481cf0b26074c36a853b03460dac18783690d45120e00f81cf039a3b7c78b82151e7d0fe600f81cf039a50ac42282130b12160430484471f09086e01888f2803f007c2ad84830daa16042c98853003e201c241821b1022071445c421b8ab6120c9ff41ed874e41f20dac75f1161007e47f885303da18ac25085570a76120c2c785890b02073c00681cd043645f42b681b506d60e041c891810376194c00f823d048203c41a9866b0c06467c061819d029a22e41fc87f50fb218e40b589e68c732214464401f8a76003400f80e5211d06d642981ed0c5614ec0e684a1039e06940d18639036a08f44c387b301ca492a31cc1cf039a42ac8bf81f701ca180c12041b590a6120c0f6853b104a07440e68859034a22e4a5e831107761d4427581a3020612840da807301ca492c5e58810836b00349d0858107fa07b4429862b0a7607440e688590b1e18e42ab856d094216240e78015048203bc3018669036a43b43ec88191022059472b8e731cf639bc738802908564dba40cc1cd1c12381c6f98e0f084a00a49b747d9974a33a466f8ce10912233a250c5570a76221c8be93fd03161282315c1ed0906) (ReplayFast.packedGroup 6 0x8ae128864c83ff4ecc126822b03fe43e432380b3054e0aca105c20b25fe177433644978a86125a478cf1904323dc2128c25127d923be158951691db1a1c4ec42b9923626b44ec8331020e1a1c15c42c5858a09aa475c51b23690f261d793bf029a0d541e4460d8afa1832473d33514d123762be857929ad23560a3895291a70904a9390e491a33b8c78d82191ef9233e7918f8d04323bba466cdb1197d232e2bc90fa919314d44b648c784e216e413540a7804602cc05348c5819e06c2460cacf15960f9c56448bb873a226245cc14d06a619e474948b5807a011c0c848a3889e240c22541b18a8e06c2132c5d30b56099244dc617014a116a33cc8a30cf2226a458c8912095228e33c88a2915b053c0a3802291470cdc1958940913725441988aa49123462c557488b864a27d2444c0b3078513c628e84f0910f0a74187487b873a0f82161c00305851b2e365887b0c864c8c53248859a3e23846138fd691030e9ca7f4243848614ba341c51f014d12ee25d868290fb006425e92a290f74c8c5664879827e21e237dc6fb24710ed699a8ad281bf15641da81bd0376051406f4879826a008a43bc40d089521d634387838f064c8a3bac3a5019e1dd2439c543093a4452381c49d0e064b0a436c201048121ae0098007023521a600c80f924f12196a4289aa902f081c40b485f8d0e1afa352c329020e1a92429c5330a6a2d1a424c2a3061d21160fe824090871a1c08393c290831a6c568483f87624d0241dc69b15d920de36890d2906b1a6c4fc41758a8a05d2419c131021a25aa418c513222920be2be9230905b13fc05e482b87ce11aa063c393018d20a61d790c2904b1a6c1928e2490431b0488141cb8202008a0d7c1af03951e860d787a08aef06bc2bb4005835e001240ec69b15c92066066811d2495204e2f786bc8ffb0e443cf47f98a8625c224cc49915dd1fbe18e93d88f6f0e341d68bac8f47141473a479f8a764a4c0d1803f0f3b0ecc2dd809d22fd1e0e34d88d48eeb190c24e92c48ec74b0c24e8b8e8eb30e7482f93148e130cdc44c468b873a0e1482f92c28c730a7419e93b8854309341d8828128220a8461682070565143e0eb81ad1cad13d6367830089331a9c4f743f9900606f21edc0bb10050f66021916e87af1ae4061853d0192043438443d5822a0a7c32583e3027e020c0c84361849607b20d7c49911f60d840d784f507b2204c1ea81c11082239c2ac91ef029a4cf450180cd1146237443a83a3093a1a2a1eac36109ea15141ea88410f6e06bc40984f50a6a1d621eac3d507ae15641d783f923de06ec08188f5001a1e7c8648bd917c61d8c5ee4361835e13d42a288bb102607141ed88dd0a6a0d821edc54511ea14f40e287fd0fdd0d8619b8360835f06bc27a849911f6143c1ed81030a8a1e8a1edc54507aa0f6c1ec88bb277e1c348f188410a6214f4054819911ba1e743ba8818835f13d41dc8545035e0f6c1ec863911ea14cc3c186d517e11fbe1ea83db0a6628343e5463989ea12640e188fb0a1f210409dc13b25c24b941b9836b0a1e18e40d180bb0a3a0404401450f82260434401437d86fa1cf428743f98ab20f541eb91ef075e478c04e81bb07f2010c74c84e71d291a961c186870d4a0ef23b1c43522211d661ed83d90332151c0e087828dfb12f40a281110df912562a18494898f04cc09e83e2893312643fc8763035e131ca208900898f06bc1ea83db07ae1d640818113021a210448088f51012131c45187890f261a7ca58479990061fba3acc8f5035e24041ea884111ba1e6405480bb01620b2442688750eb2239a3ccc3d707b206840cf86390a360dac08e81bd019a239c24e87988eb31d6495d92c290331d6447347f9a67a1fe2384c1a506d6200c0db8801026e1c24164480381b2200a404d2ed0efa200e06a80228ff3200c45d47a3833223d43cfc3d507b60f64299879e89331264409477d81b24b021b0c3db07b2157c3fc87a906c21e7224cc7a309321df440188ac8ff30f6c1ec889906ca1e0a3bed33d11a614d43be477b8d321dea3d1c499035e23ba384c5250c5113d60d78900893306bc48084cf035e0f541eb849909ea30fc61c8503087a1c245ba44f58932133c0d783d70f46140c62884f516fe1c2638487f88f471264299854b07ae2024384855f07aa0f6c1eb87a90f561e4c3c584d702c2131a384c53307aa0f6c1eb816502d61c243d14809901231442218b78901310d421c8b7e893314cc24c44f580ca53c427a47f9835e0f541eb8be317ba1fe45ec4805875e18ac38647f9886a140a383c1f305d910c60838706835f06bc218853710091e3e0619294886310c447d877d89320d943fc41af886223ac0d78763106106be23d81af11591dee19886ba8a1f1f949dd449987b60f5c1ec854b0a1d10c63be87b708621df42aa84990a761c342b681030d9e1dec46284a911e11dee1ea83db0a6e131c3c7877b1012241a218c43110091d76235875d098d10c63be849908ba0e3421883d52542204436786371fd2241c3108864902314ec99b48058efa1ede99e88dc8efb06bc45d4771948a12349bd46a58efa132a0d7c6a5035d1c1e34384ca8d4b416c29d8865073a0e143fc88fb06d2204c31d83370d72040c9d080c306d603c403980390e0a12840df8840835f06bc46e401581920052218d11124fe)) (q (ReplayFast.packedGroup 6 0x156c0d3866d186e1a0a1e4c17906b60f843d4853504b241fc1e443e986b612ea1f0c5470a6a219c2b0435b84b20d6c0bc853512a6151c2ad856109e20f261d493a70d3625521adc25902f2032c1ad8953071a0ea429a93a70d3625544579065124e06b44a7868d12ee075c1f4435b819624b215cc3930182429c31881dd8726093406088c683ab093442c417986b605e40ee81c50a6a075424e93351365075629a8175137105e60bc81c503aa1ca20bcc1d502f214d42a2855f120a157214cc3b10726093406090a7118e208415981eb27e907561ad87ab0e62077412c81c50a6a07542a2839d1172264a0eac3b1072609340608859214e0754001826105020a6415c435b82f207744e242d381ae036c01141dd8a6a151c0e0855f079207042a387a920de447c3da875705a630dc51d81c10a8e1ea4837911f0a6a1ed43ab8259049a03040e0839b07c21b2c1ad81dd13f50b4e1e481790382151c3d4906f223e0b4c579853507822b3239ac1fd247e4a621e4c1790382151c1e482590ab60704278c1a70f510b4e0bc873485874ebc1618858834f41ac9dd8695148a18f4837945f023a4dec06682d307624ab410281fd290e4d2c1ac836f05a223541f181a70a3a146c27884f70a1610f407547358a6a156c36a83a90382156c9ad8ec122160334285863d0fb11ca62a283c88cff00dc04d461b86b23a4c2c6c3dd065a1a4a2a1c7c90cc505e60bc84bb84b20eb44b84433a0ca22bc0ffc24d0db505e612c81790a6a26ac0658993115e41944c789ad13b21a1c083865f0e6a1e4443989d48197093416286db075a430c869838d0cfe07fc33380ca87d31a1c73141798382151c12c8655075a430c29a83a90a8605e40a8855f1e0e442c9ad8a3b15d21eac3d6811f0c7a0334398878b09d61b7c14883e90d960d1c8f9858d15cd05e612c83ad0382150c1d4854721860c441c68535115e419434681ad0abe4ea4885935b02f21ea43d587af0d2a18f40668ac113e6521c3bb877305220de412a8207097606d42198ab70bfa03b455f866f0152186a219c4a700ea17cc2194179875207042a382590ab6157c9d4910b26b61ea43d686950c7a0334a4384eb05220de412a8207097606d43948107272205e2394ca53142e075c72f8e630a161abc2fe8e608b1b12742c642c581820b12365c1511555150e2a383ad049a521c29a93b0879314d42af425f8c4212ac2a1872904bd09ee1cf827a84b309640a286ca84f707cc13d425984b20f244b6425987920964383c1c11399150e29a87910e964d0a1e4c3c90d96051449f8259038226841e4c6cb028a1c1c3658543028b0ebc2ac81bb028a50a48f6838d0c8e200c1f183c88a87150c12c81c10a6a26ae4dc899992b605d2473c49d02e9150e12c81c1029a150a3bac3c706fd1c1e48d877512e9150e4ea85350a861d8a362c545171e1b1236dc38d01822164a5491e286430c84383462d874e1b6a287c1ad2255096612c8a9104b2143c0a68ae328824cd2287cb450c4a273212cc6cb0c5a39cc24e8535135612744ea8259093a25d4985838d15ce41944578abf0a1e2852316c9e71ce61274513849d0a6a239c0a6862d075226624f3ce73093a14d41d389ab149e266606089989357053499a8ae6933303b4066935b13a9261e99a8a3a92fb0eac4b8c55b106d18b60a689a083cb18b40f243c98792022c07849598c4224b248bc6211325125e2a18496919b18fc4cc4863870a2932053c24f014d16e610b8862803f16e400f44978a6a300a0d7c03323f5016602c81ae859b127424b415982b22332161c2cd058513361d584cc8b770ecc2dd48b3870a41821adc33506b51fee26787fa845f018c11747f1838a21ea2d3c3b10fe10fc62d383f0858b48b412683ad07160b12377c41f0ddd121e2a7848690bb167445947b3873621720bdc17b0f6506be2e981ae90a30704428471580621c5248ac42526dd244e20e8bb4912f03340f646cb922e225c3658915038a070c48949158d962d143658897139a2a442a1911d20de1ea43e58b48894b12945a746cb8d96245c44b849d0a6a24544ac895b0a8e0cdc4b5d4eb0abd256e24e89d492b31b2c4a9c49d12e924560e281c3122922e61c28708912f245c44b88b9038a25b244bc9170d96127445c81c5112e24e2494c3290706226248bc6cb1612244624e8b10920b24140e089bb093a26f2483c907160e12745874907894a12ac57f490592b212744ad490386520e0c8524901820605e403980ea8d971b2c2ad93fe87d30e1c1988687020e10c435d86bf057605e432f803507d20f9c2e287c0918b0e9446248ff866e542247dc399288922e62ad86d50c8e22e2219c3e7086523e618f932320ba23c244bc14d0c8e225a47ac1d30375225e4ba8955129e0c4c1c1889691e30e143e946cb8d96070c0e288f1121a24542a189130e06245a478c6cb038a0534323867906a623c2479c9390f2221ca478c68d129e25dc3438fbe8dfb02cc07646478ab21bf432380bb0162200c0e981b88c8f156437e88810f32074c40186468d971b2c0a688f1038226f44cb89bb0a8614d442748f192b224cc4ad8775122122061c88119033d1b2e3658acb297605d2365c5450a6a2e3c2a288810d951a0e34d89508cdb4c8c494464d8c822c3a323c1bd06ea1a0c40042a7a09240fa128c8f11dc1) (ReplayFast.packedGroup 6 0x1cf434d87d306be0d74a1c881905d51ebe22a863f0fe91eb62a48af888bf06642a684b708bd1e8e5dc80a901d91dce29b8455093620aa28cc5370a3115863208455093e15820f6c643019e07b2394c55911e91586067878087a70f4c4bf87290ac11d2e34c893c8e531ca4367853b0ada15543538e7f0e8f1a644bd47298d9e3902150c38f05410f4e4bf92a112fe1ca44b6896107a624b23a2c391278a04441f181a487a74aa448d855303320e7429d897508aa25dc29b851912f6189c4b2849b07ce3a5c79a87b924fe0f4a28cc4b70a31145628a874c8e532584496893f0d1625d2383c1d712410bfe32382fe8e034f3499446cb819a492a356d0ed05b652e2349c4510bb6112a1eec3dd065e1a4a33ec64f0c823e62331cfa91ab6118c7e1456192fe25b44c092a10c6e256473c420f841e4372278d51513010776a2081dc837b4abc09281bc83bb07740bc8151038a0d945a541dd89e207722a1c7e50f2e4262278c17902a22d2c58481510ab6141483286a70cf907760ee817909e22af40e0817911b627345718179091e2a445a483a7020e20e2278c151169507760a8817916963b5c3d4906b255e2b8c0bc8151169607744e68ed70f5241aca0d848f15210f361c483cc89b3049498142ff8726030417f8881033e4b34088851b100613c222fc45f0e8d13462ad8c0688db127446243c381ba280c3be884d0a3614940a1862907950bfe0608393284e0f0c0cf877d0a42044412793c882f305e40a881c50772156c17f43658d32207a0eac383079106f634f93268363150c3d7417982f214d40a8854503aa06c41b284ab163615743d487ab20d61dfc0de92af15990d965798b19255e1a7c09287e50f2e426458a41b183aa15140bc853502a206c44838b2106ca15743d487ab20d61dfc0de8b1086cb1514365848f14f106c62a2853506ca12ac0d881dd0aba1ea43d5906b0efe06f44de41b18956151429a89c103820ea4a8993bd0d5a06c488686950f521ebc53c80cd0c7a41bc3e4907f28be28fc08e862128da198c4fe43659386077458c41d58a8a05e429a815109a2070438383650ac212ac38c81d50aba1ea43d5906b0efe1e4c3bb8701037a4abc5348a3914062134310851b023a431c054846d0d3213620eac1510e0e05e426881c106ca075406e8a03109a1a0e28d868283ab158425585450a6a2e3c0ea4719875e030496691e30e13146c861942902fa06ea2b0c5450a6a2bcc2b092af0d3e04943f287e90f2e1e449cc855d093a2d421b2c5450a6a05442ad870909560d942ae87a920d61c0495787b713290d960a885350e1212ac1b2470995e6276c957869f024a1f943cb939913ad1c1e0bc897c8bc312742f044d182f20544268456195e614d44738b5489a3156c28286d11d81123e06e81b686cb05d44da42f1875620da0dec4550c7e42cc85b849309a20d943a2417982a20bc40bc81c10e0e06f424744f183724e7407341bd8a8a06f406e81b70a6a2c4424e855d0f5241ac9578ad2837b2c442b08a7c836f0ecc0de81b70a3613c2247c15105e207040bc870703821a644de8905091e26fa383c9c10a6a1c1c06e8a03109a2c3428d84f1093a05d456847078a8a29e4365cb0d0ac314d43b1417985e207040a8855b02f21aec2b086cb0d4e055428289b90d32049472346cb8d760e3406581c120ca22bc0d689ad131e264c0eb895b1dc11aee06e8a03109a146c27886838e1a19b69ce80ee8ac307044ee41798ac205e433686a70ab6141433ec6991f0519b61d790c3062241942a085350d3219b4a0d87e50fd21b7c3c886bb0aba12745a98687157d19b654b8a9d093a123a0bcc66d038205e43f287970a8226e4092869d213227620bcd2af02f119b683281c10cda1f8c3c589ad13b212dc421466da83626820ead32303a9158629a854505721fa43c8855d093a2d5a278c77d02860f8c84780e70072068225dc5031d81129603080ee85ff1b5460342f182a209c215ccaa125862d5a140c03901e109c62ad87a284b31a9c4f141dd875221420eaca6d25862b920bcd41b132905460a8817912d9069e31f93f882a309641548179097605440e28ae3261627320a8c4bb02f2069c0a8886303aa12945a241d589e212ea0a8c1510ab61b6412c83b1049a0e4c06081d503ba0ae41388003212a1844140867d217e522c17f82f126da30d20d3c4bb038a05440bc82590ab60a64431833707921c64a5f81a70e9913c61ce81c511fd12ee0a8817904b212ec0e082a9137512ee12c82a902a205e44dd815102f212ec9858aca897709642a3815102f2156c0d387a90f962c020a8c17912da09641548151038205e44e6415184b20aa40a88179168a51044e683a9221612349ad415184b20aa40bc896d02f21c1c0bc8b450ac613c4a2084bb02a22b8a278c259115e05e41d687a9139a41ac8378259290e4dec5228379019a124475080ed01de3ab405d8b82897705d44d841df83be091a1f4c331070e1fb20bcc1790ab2280c12c43c98a8a0e74384435b812e03c20bcc17912360d6c0e1817912c209641d683c912e10f860eb8ee687930d6c0e1817912c205e44a983c902f214d41f0817512a90f861c69065115e06b4496894f124e075c77043c986b6070c0bc8259019625821adc35b02f2219c1e4817906b60f843d4906b27761ed43ab83e904b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c0ef425993de133c12c84d093fb36dc0b78cc684b309642ad90650da909664f784cf04b1080610085fb048927be502827182a227ba0bcc0cf018e05e413842d185a2067a0bcc17908da246c267855b0a0a41944ddc1550d4e255409494cc88db246c0e1896082f3077499e81c5038228140bc89ba84e3033c2678270819f031c067846d13fa4ba44fa49fd8e4627d699e89ef83ba25ea431c603089d11b6067886308d9279e07780ed010602d2431c349053f0a7c08a864b016202ec1f188790106063a418c08907a51cb6006819488db033c99e815087ab190c32089d2819f033c43380c707aa1cb44ee81c30a6a11b45ab472d819e2c6a1eac0cf140a2d2a067c72d019e219c502883102a24ba429a8151022a070c14f864b07c60f544f348318e5a033c4338a0502a24ba40a8811503860e942a3829f10c6510432583e311320f56041813f0622063a067c72d0a8e281406380cf0722054408a819f01522c2458b83d509fa092425391150f561ddc3b98b10819f2814433872d29760e949ad80cf16211cb63968a0510ce031ca5f839902a20a7c4e68391022a067c1ea92e901520f8c4ec84fd1326020c09f89c9070a063c25383e706220eec3a787550eee1e44418846a8e5b031c5028867137615144df8703137909ee396827a93cf151c1d288bd1132033c4f1c385149d270e04e802293634534078499d81da4b5c07849378a662762497c53316a5219e2988a628e97025407844c7853a0e4408a864b098e219a3a3c4a702e91c8e856837324fa0d241c481150e464aac433809323fe03ba391c349071204548f18867016202ec43c45318e46031c3a3838906922684849933d022a478c974853115222a7405880bb215a49f41b98a6f25e2219c99181750d0a21e43f187e915421e2c22f4747818e1d1c4d081c314f91d1e39180c70e8e1d2c53e8aa1073648a44ca474b932e26741ce89950a66266a3a3c723018e268453e839b0a8e0a7c08a864b25d220cc05880bb07c628b443c8083070a063c18888988e47298c06387230e8e24342ad933d20ca0544498893d0e9614140aa86a70252391a479cb8f166920ce2998a9c8e47031c50281510e46077449e890d126e070c1cd853513290f6ea26866e818f0f6c063810114c51c8e499817914e5031e1ed80c70e4624bc3a3d33d03b91c8e8328a0503ba24dc464893911ce24c2063c3db018e297c3a3893287b723cc4e183af21860e34391883301de0f6c07848f3938626c499e88f2938726c40638aae8e4706040c388048aef1c8c2bb49738506448478e48f9847e25cca4f464d8c861932471c0cd1801210634c88408e8f28140ee46c5864a4c82063c0c711c6298a063c8e3018e2afc1eb813b0c861d1c0538a3514661a6429a86c48e8f092c47c87471555031e47188f320b6270c0e2894e814f4b9c96680c7021a147c05349c3957e1a2c51b48f3957a05e44a748e393620404502815103ba24f449b893b11c623cc3f446c5893a1b124d8c101136126d634c883a936328140ee89b08ff315043fc49b18a8a0e449d0944112da26ae3b189748203424c32580bb016204024caced728e61ea225dc55b09751a7e34f92af254a4e62474c0c50c5e23a4441497d818603b2404c18f021a044c4044971874a4bd24acc38d0359072e04481870395254e2bd91e483d33b840f487cc924304cca3d40d787624a6a05cc0d7017116561d98594920f0db46b949058016001c0ad48ff99f63a340b58dce91eb019c87e939491ab3fd468e48c780124de2462c08d010e008a45cd48f1fa5136626c92a5281121de04184fd10ed064e0c9818f112f02542804881827a04cc059456187521582371c09328d10ba6371885e82030b2428e851b037606e41b980d910060ba408040bf817e03c226cc54b09b1219e0c7809328a9214606b934a908b1abc7764843819a09f241cd447016914561c3851511e11cd61d4906f20d64deca2f80cd023a2a14a038734906f20dc0b88167195d20de67e81651c4120ae19c8bb68fef0cec14e94d10c0e4db42ec87f6904344c4774481f8a9e0d8240cc5f10ebd1fbe1cb81bf0fdd01e620d80788e6b0ec439a47f5a3c20c3a3f6d305222652ba3d1c699257e506a3ccc20d061d1d1e84592ed0a7e225a053c0c110061e6409b80a68d97044c0d0430981820c240784519896e4ae4a0444f1819a1eba1e9c0830045045e3ab832b0b25043e0878117004507b60f6897f09e21b3c40883d289e326040f6897f08f625b44bf92a112b213c44ba891b12ee115424f9077075214dc3f187810eee03343d143d383da25fc23d896d12ea25ec48d897708aa153c0cc83a90a3107b64b081ed12d909f612592d883db25fc950897f07a607b4954893f12ea45f496187eb0eae09f4283814d0c8e19e4365427d8a76189c13e46cb91e224b213ec9750a9e190c96187e50fce1e5c39583990e8e24b44bd89772132092c08e86cb04f91f6619a83ba83db07b449f891b0aa625d429d87d912f6189c4bb824909360f9c3f689550d364eec52387e3129e1ddc1c8904f0ee51fb629d86270fda1d14a6480db029e38a40d58d8a8fdb25dc4a7868d06561a1c7df8feb06b21ee41fb9109007a21123ecc4551236154c0cc839d0a3225da0f6c92d123625d4125855303d91f2618f90830fd61d5c3f3872b0fca) (ReplayFast.packedGroup 6 0x4d62ad86d10c1604d450889fb0e8e282a09ac1d71cce4e2478740d7819e2b1c06b8abc81d327342a280e8825b1a1c5a440ab800a033c0558109164e04b40938b5d10ea2bba093c12715d204a426341278a8e14d4093412d95822b0c08a8aaa824f1a1c59a87e30fd21e2c3c8845f0ab9042600282bd019e2c9c4d689d910ea26e206bc53501ae27ca074c45d079a278444989a08157001415e80cf267a042432a8b27015627345a5944101d22d22084c005267a2d2c002933d019e04245a480050ab60e3499e86d1060233541e14109a67a2af2074c199096e150434383a9166a1a643ef87e30fca1fa4084878b0f2e1e442628a0909aa445409384870ed102ae55489a51572045455d4005800a290409f800501560af4067855b297604b434688911d7e03a427e89c50a8e157c3d587770f162bf42538134827f001406780e9025a04fc27e868d11222444813413f857a00144e28547025a14d4067855b0492129c2ae87ab0eee1e2c09acb17155e0f9c343868d098a145c235846904b61b5480391851e2104b600280ab16110416343832f0be60ba432f40e9800a02ac15e8b09138a2c6c58b8199162214d422a88730f5a1ea2056c42d044a1f0203bc38703ae02b2002c077000a02ac52680e90a6a0e6c0e18547019e463c47240e9819e28da054c53306c901de00282bd132500161e980050a6a1f1200bc49d157d00161e98315057a033c00289ad070a0cac00b89d90d1a1a1c7488ebf068a13f44dc89c9244e445c2884005892e0f4c18a84cf01560af4067813513b21a3434380e9000a13f41699026800b024c10989d90d0e057412483e7000a02a493f84031a1238bc0828109009a04b403b4005894e024c41e8535000a039a074c2bd019e263c074832b057a033c343868d027e1afc2f9824909fa02540c8929d1e1104fe19583850fa21f5c3988757056e0d8c1614135857a125c18a80cf026a050409f89b907c60e5c14d89d90d0e3d342894005819a275422a88730f521eac3bf87770f16125416685cd0009144e1958385131e03a484e82c2892f0af406789ac802f263c00b87550f22125a288c4a70ac5125e24b89d48973151445d44038a6a129c1f384030f56157428985110eb9100e3bb878b10ad0f4e06782bd015627341c29441157a0d961cd81c30bc10c5618a82bd0a8a0e1405580cf0ab60d94201885307a5100e06782bd01560c541b28545070a156c20183d38daa156c1e988971d81100e2998535173a2ae21e9c39b0ab622f47838899019a04741888c010a0206521b2c545297e157c3da875706ca219218ac1c3057a151406789dd135a1e344ec42d392b62732074c9ad03ae263a064c6290e9902b618a948c81574e841b786b9021a0324061853d057a02ac169874b01e2020c98980e2815749141e980e8800b115434383e70ee6212c2018469098a02b40558105000a187c31184b90f4119b614d8319260118a6837906b0ee1045e1ce90b7022e1faa193c327179117862a388e483d3075c0f4431385360c4c8b944c790fe2ba21e1ca9107862b8a09bca6f026e2b9a15ec13b07ae151409882bd098e51045a4876316a5131e54c8a93151a534c33642bd827615141eb85e10d960af42f085330262031c2a283d7098e1d8c34387a3065e2c4450a838d215d131e5a292c30fca1b7c58484c7164e04da2f0c13102762a8409886290bc22a5a314c13107ae2a4215ec131018e04ec31482bd16b918a63148131018e04ec2a283d70f1a1b2e5a5870316ad18a609880c7027615143c68aa0826f14cc3b18ae28263280c42680dd0a36149409b813107c618a43658022898f1a1c263466d8a8212744278a9c898f0c64a4943c38d0e0c643d140cf819e14cc29a83c3140a07744b443c3a452033e26380cf140a07741e1891a8b231fac3ab82c287870aac2638179140a0544501884d01ba146c1c883c30a6319b40d144c782020ed487380cf137226644e643cd93c212ac4e642c3870a1f62129c1dd1235064e4c0892d124e035c4b640cf819e064c0e181c112c2064c06783b5140a070c5698b0911ce2c420d8c0b913ce036c05a932f0045064e06781c103520aac2ad819302f206c499e81510a0a26ec4fa41b1875a0cec12983cc832706a42ad87230692094c1e8411582521a7a06bc621095606c42ae40cf8556035c06380cf0a82045449b82c30abd045612c9229022a0aac06b8531074a033c2a082590abe3c1c3da81290eae0ed456988fb1475045615582592452035c29883a5019e133c2ad8f07023a04540c942c38f5241aca0d853083270d240c94201963604a456940d781ae0b0c12c855b098e0ee449b83b50b2208044c1854512d5164626383b90ab61b6474044c781ae0b0c12c82bf1389080632580bb022a1ae41a58093053e065c2808603116e08041fe8a6329550ed619f84c681af09641da854704b22a042af898701ae1ea21daca73076a48a43e243b58a8e0964a67855f0f5241bc1d493a928be1a5408e859107691f161c287c4950314cc52940d7853a0cfc06b4a73857e0962129c2530da9298e27e920f08990b0e0808258835f0fc486881ae849b0ec412682c294bf1aa42844a398a6625da102c3b1040a221a513c207110d0f061e08b10941f15943244a0da1d2483a4f7c425202914a628e852889a333bca298f8c83bf)) (q (ReplayFast.packedGroup 6 0x1458b8b1f0f36025427f81dd0752152c267811d0402065419f831111224d3a1eac69324490f2636086c303690f060328416874b14ec9e2436395164aa44e5432f8a7245a20d8c3b1124206c2166c06b22350a9e2c38e7e84e314e4413426b9c8a06ac6cb425991da26b2129c2a70d0a1e948249040849f42dc3f587570b2507fe3108be683d3001452c41d591aa0754810842b1fe1075621794de838b001434688b88387285c34389f282a30e4c12780b304d5033e0029482818f0014a5140a989fe15ba00bcaeb000b005c29e80a920b6030c2a280cf000a031c0e283b908da25ec49682a90ab225d449f88431001045632681fe82130dac0dd40c7878202a40028017019e4e8406182530d722c6c1b5863b05021ca2054c109018e0f04054811502a2070c8c883c882a314cc5604109878202a40638115155d02ae55588af13e502a606380ab015205440ea81090706031c19489370971075605480c70a8e0424194838326aa1d543c887cb0fde0cbc0848547018e0ca41c180ab07360b3406680c326aa1d343a884eb0152521c1b78901090904261e0810883870f54063410982122b4ca6793348213151458b87cb0f5241ac83780a9018e02ac0e188a11482151408a80c302a227149bd8a450e6a2c4424681091401070e06381150152070c0ae855b0dae0aa413841c3938a533c1b14109842607a2063c00504b2253c1e080050a8a28e44b08383073a2392054c3a503860e9408480a9018e29f441981d4874b0424002893e83ff29ec31f8a74821304240e181090152031c1d280a902121514063855f03fe533a1d2c7a90f6a41ac3ab92c30fe22c420e1d33d015504261e08005002e416c4ba89610d1624b2054c0a902121514002890d10ce0f044cb887b0eaa1e443e5899a8213070c0548005021226b41e083a70a8a0e94299892913890e964e789bf0c86240a0e1c0a9000a246a054c0a9038620cc1d485470782219c4948a7c838702a4002893b10ce00141e08403126502a631283a50a8e0014084840d015224bc4948abe81530014206862503860e0c054896e881b18941e08b1088070e0c05443d5a0b602aa1e9c70b079b1fa497c425384a625821e1c0fb02350f0699e8016876b1774185436580c2054a0d0d18d253a06820e0c36d29f1064e2bc920e824f145c24940cf819e049c0c981c1022a005c99e83650e72268a1b2c0cf024e064c0e08115073a265429987391351070600b81c1038a4cf450289a28327005c0938192862722a43e642718d1a14144584253838207144e241ff802e4e841c0905b065212e4299883316a61a2c5404127802e4cf409382ab019e133c00b855b01861b5400284bb06b6186a093c017024e4cf406781c50382005c0a889c4824f005c99e80cf038a0aac53e833111221e8a067c017267a00140938259019e253a0e1c00504b20d9443386251289049e00b8127267a005c00281ff140a243c0e1894283ff005c0c9c0c702a303744be413f818625f402f80f0824f005c99e80cf8556133c002855b0daa1a34282904b0d0e25da00bc00502a202ac4bd855b019e1b4400280ab027e0c4c1298301021225b409380171299049e129800506260e341e0932503fe02ac09f85470325033e067800504e1033e18980ab000a0ed406580cf129e0014055825312da049c18983b50196033c1c6932512b2001405581510ab61a3428289770d0e3c2449681d7124d0ed60558005076a25b21e0c0050156094c093896c876b0014055893f015604fc1e143138626001405583b504b2253c00280ab02a225ec5ce83b584a6070c189c00501562582129c31304a600141e083b5015604fc4b683c382a202ac3fc89aa86270c4c129c00504a50c4e00283c314060374426851b023a06dc96680cf06260544055894712921a7c4a043c3800a0424055836502a21fe40a880ab0ab6141436a868d209622444bd878d12ed0f0600281510d750c4e00280ab02a225544b0831312f50ed6055893e86cb0424063890e826f0f5409b899e86c70f04590432f87622ba218ac4f125c90bc6164939485d31a6441a42d39512189459942cd838626ba0bcc62f110605e4062925a800b0c2400242c5842625ca161c54909b50af6198885e856f0e243fb425f865614520dec54b037907fe95082f083bb152c504417991d2529a098c131091d05d616281fe82834ba41da413f919207b208ac15d04b104261558178815705740ee401789560502002c0ab14a600140558b27002e1a1c3c18a3a802f001400b80ab0212033c593933d0a6628cc517811502ea28d4253813f1461005e0028017071a02ac2ad86870f061b4466a8a3a8283151c479413787aa233209acff31bba130c82140e98e5a065a06bc0ef001a03c2055c0050156035c99e813f002e04242a39441164e0e3409a909101d204dc5748747166d04de3438783026d04d600280ab01ae4cf409f801728822c9c0678959026a03a209fc09509fa3004078809d017621e40c885cb10ee10341fe85fd089d04d609a868725be1d1c57441358f0627ec56f81d7094e3b82074cae310ea2d2200bc005267a033c593944115562af400b817481af02ac00282bd019e156c99e838d0f6e510431b86d1254e33544ac80e90a8e035c1c3855b0da204d404a84fd208a435478589f104b62844511825f13d9) (ReplayFast.packedGroup 6 0xe9c0e341b986c60a542ab81b9019a06ec1d98395016e11543d794610a9e1fac83d875706be0eec249831f15a9124e14a8655001e0c5222ac7c915ad0d8e14a8557037203340dd83950caa003c57b87af062a2bd20e3c00f038e2bf2197d2a11479071e05b87c915bd044e2c085570a76172c08988031001066e34c881c81a3010c07840b7801e02dc954865501a2071c49d8a7715320e740cd8a6b076645fc54980cd0f5e2a3418ac6d310a9066e1ce831d255e1fac3ab85930335071e06892a914ee02dc06881c7255224ea0e3d2a9029a29ac954831d073a2a4c127819ba54228a2068c0b7255203440cd81c7029a0c5400289310a72189c49a85ef063e1a6c35e87cf20d6420449c431581a2066c0e3814d25524a843238315063a0ca452e4315873a2a5c1278a2c838f02dc954893d073a4a8451581c7049e2a520e3c31d065229b43fe8a608337066c9548a968337066c22a849f0a6e4aa432a864f0a9212dc068863f28c2319c95c419b8aae071c0cd81ba838f4aa41b583b3038e18fc26c93a114cd071e1b580b727420012068c0d10aae0ecc0dd814d255229e453a819b823a049e34c81dd254a42ca068c0b7255224cc32a8a6514ea045426c8a7921021f9436f879514e20c9434d8812816f0f5c05b92a903520d8c068813b151d034631f92a92596299c09394090fca1e5c95a8a7f09fe45f205bc58125964aa40688a69001e299455980b71449034695486550c9e2a5c1d180d1062a13c49e040d188aa153c31f849f0746049c29b815d0352518455987af0fce033437092e50926015c197851903362fa40e386f501a10cbe2c092a9016e28aa18ac63f093e0e8c09392a9065e0c5453c432f88aa153c29b8c670a31049e9548a93255212e49658a6b0746049c54c84fb25ca0cbc06687af151912e625c92a9150512e696592a90aae195441684ff151a29ac2b783a30da64f0406687af1525123e2a58543265103a607280e888f7048c59a92a503b9049e34c812687a70e6c1e993ac875f15e4a27437fa1d6283a131c917139905160918125136d003e0a2800e84af371c73c816b19cd069601c803723c505f673f8ced02ca384a0a4c8371d1d03f647f80fd198605b464d40fd82de05c46d9400f801e05240be91f9100a03642e580fc82fb052405880bb059203f434191ec81fb1c6406e882901b211ec28280fc82930ebc1c6819f0e120692007c3af071a003c0cf81a50a36422c8f681bb0502073a007c77d02620e3499283af01760f8c06080b10292003c15182570b16160c351879881fb0ebc99e847b071a005c353902901fa02ec1f180b1001e098c12b8ef91f2615ec2c1904707fa439486c8ff71e6e405c230841d091212e207ec19f034a05f4315400f875e0e3424791ed037603f4007837f0a421c32247c3af071a146c29390f30e1911ae2998005091e0cac502846a818f1b540634533866e011a28bc48b095d14562d885b70ce9144e9af86eb23b5072e0c081ca8a23031423f92772a1d08360418093041913ae22287fe89af10ac26b41ed87621a845134005800a07b226dc005101d08b6002822c843f001410f44d7800a4dda265c005291d131e002949689770014a0044b9800a493a25ac005154512be00284ae896700145b544ad800a2d32255c0050969129e00284b2893b0014578449b800a2d8224bc00516c912560028b66838f00140e3448f800a2572243c005163d12160028b0488db001458e446b800a252a234c0051589100e002897e8803001449143db800a28621e6c00514410f2e00284ac873f00145ac4369800a2d7a189c00513bd0a560028b3c824f18fc20084a3024d08be0038013177508060378061089906f64fe8e9281bf1b4c95986d0808f037c0238afc824f152436687e50fce1e5c370812709a9037e06f80091389037e06f800508d2189c58f417f84e60a4a023c1bd000a106c58f92a1008e14ec0618a05162205fc59084a304024c3c14a847d0a4a115c2b685d1112217bc8174201800a030c58f8a0525420c4c520417f8d72040c502841b162e011c00489c502fe0f9498791eb0b622244265878920d60f6a0bfc005163e14ec9d0836f06d6281455780c3008e106c004951f08fa149422c856b0ada199c346866b112205fc09f897d01e20da4071828f045e258419889a6837b2c242018b090836011c1fb8b1707ce3d4a0bfcafd163600244e2854d1622100434c8b350fca1e5c26a84b7162d037e58d83a904020f32023c047007200fc0784047800a011c58f4009800a2c7c06f8009008f02ec8ac4009800a2c7c29d80df0012001c1e5917d0aae011c01c8113007e1a34949836b037604740bf8b17163612dc4b08aaf0a0e22441cf81bd08990e7e5888b1b0a920ffc26b87930f9e1dea0dec5ed057a1f3c3c981dc82ff001458f814d0c4e139c1a9867911222bf47d3929f1f7d037e0028b11163e14ec0bf8b1b029a037c1b48ad314fa2584192839f0a9e1a6c9a68647112105fe002846b163e45f42ab84cf162e12dc0de917f037605fc0e741bd800a2c7c29d836b0766069456981bd12c204342c083e288d7001458f85570a7645641d281a30f3a2abc1b5918115a606ec04e82c903a6258446d8b1a88d3001429d8b1e88bf0f9c7fc440d8b5a480a201c49b162108063cd8b170402258409181dc8403))) (q (q (ReplayFast.packedGroup 6 0x48bc0f483cd0432097407644c792e20e7a25cc37922f512de14494768933371432e8dc6886708ec30541cb8106072a218cfe7096e12e468843e981164a1a1f0c69909310d067c98f970cb23de217dc247262e08f2179d0e921d90aee15d816502c236b215dcde902d636820d2c123024a26ca0bac1651935047e2be9534820b1bcc77240ab815622bc0ba81a5071a41940d6933d2552041415d8581131d04161d6838d020a430c179914b034a4a5405d80b105f614ec9598b27267a13d483285550d42047c22d864929310aee08283a9075a430c17d8311164e4cf400288af034a13d415d8a1110322d2a15dc69527761fa438583a90aa642ec14880cd03661ebc0918b56815706949598103075a430c18888af02ea13d405592a9020a1a545118a5b13c20e1c0eb93bb0fc61cc495882ba815741941a08ac7075a069495482dd135a4cf486188af02ea14ec05586370bf20c442f8855f1f0e189c305434189ea0692074c4ff0e96025407480ee85fb19a436841a5a0ca11a40828695075a4cf41c6800f21a62c9c86188af02ea06b4002831305f60bf41e681e903ae06949dd87e30e620d0428792c90cd251621a0cdf302be132c1f441a583d218dc26383e0820b10c42a6834308060d041e6906508d20e340078175035a0c4c0f481d7086612541cf81a509361a342658107020a37ec7318f0907d20a540b2872f19a241ac770843d148a122478241a5871a0d0c17c8147029e0f8c0cf868d09961aac0d288be88671a6477644318a9a0d0483292a9086210cc27a8ac713c24cf41c68175035a4acc1d48b4f14b6040c3468b63020a075c3438537167e3c243ef84f916d1129634c8ac2886713d45114431a55215341a09065086210cc4c783a9267a4acc29d8a110206189c0e18a1717ca2872219c54d255210c41a09065086615743ee85cf075a15349548431094a41941a184330682195418887dd267a0e3486992b3252a14ec9fd917907c60a8c07d914b061e178430b85670abe075c3b792a28abf157c56146178c6e15742b5852721e609fc07780d303ae17e47bf45e18abe295a2e7c9dd135a264c34c81d71dd9160632a8637135a16044c944318a9a0d041a1831120ca173c2d586550c161a3421889f3156e01d499e8175256618dc2fc886b238234d2218c5ab25521784218868704923b12218c5ab0622178442f81070d0e1f446ef878b10d64704218902f085634da2f0ca17071a05d40d690c114a5173e2d592a91236253c1d48975216e1f9436f885f12ed16ae2f790788b273e1c32c8f888a8f2b1c4c681d71321129606d84a50a8d161e3468f908b03098c1f0456388b60f0e1e1852e8abf0ea440c455d83ce463401d80f08ab71a3470845478a9a0d0c832935101b6151a2a6c3b12185142e265850a8a97288c4f28a108447088c72b45498cce18da2a3c3b10fe9150e23185431cb51516017846308560fb42a1cefb0955150630893610ca514f62ed91708a6b173c90a45339656188452445238cb239ea290c241048e0bec8bb451f9c6a3eb40b48d108a3b3e8c7d5842119e9142e2858fc88a331b542659330838b1b540e24127801e195436c81270cfa12d2093c2a9109a0e7c24a811d024e126a28bc1e9156612b2278c6070d26182a26ac4d51425136631f864113d113564f5898c898b185c24044b9884634aa24bc04b09161c3c24b44b7885e27ba24bc4250a2d124e75786591d85123e12c81bf112111b621e9248822b04dc0df811488ab3f1c0b38e428817147429143dfa61e22321ddc35907750f4e19b888a877716341ef43998c4e47aa1afc35f110a238442343959bda330c0b08db286d337bc0b08db486c7182c10f8ec686c30af45ad435f910a0d7c215841d1a250d7e68284251fb50cbe401924a8653147c37b43158a3e3c0213dc53928c602f20eec315037e07741948ba115e604841c492b717520cbc24b8a1b153e4a845aa852b14aa09ec4b8432f862a0cbc29d84b2865f4cdc259432988da204458c4315862a0c7e0df8046862b05740d486d120ca0c541a3831f02aa46742aa853b25664a548ba8627001a4694077431f862a06a40ee86d120ca2bcc090834716d214ec5a78627049253243058b6314460f9c2f98e2a862b1b448328af302420c54412860d28962d3c1928e1b254250fc31b83fd1c3e118470b43158a764acc94a8745001a12920eec47b16c504ae1ce92f90fca1e5c0ee854b096e1a6426a805b0dbe1f8c3c587df269a131435b831f066a04ac2e3841f0df50af625982bd038e0ee4950827d158e0c5419489d714a24b2c9548af304be2a6a18ac005062a2462194c1c704fa186456342bd838e12cc2a689810fb62b1c3c68b6284fb1f6c5028004838f071c1e989e0838f0ee436988df06d21a642479443023a2bcc1d984f3096505ce1ce8700823f12f408d40ad820e1a1c19481bf07360e0c2a99485148e05cc3a787510d4a1c1434b811f0e621b7c01582bb057a16ac05641b99f2a52747c640b3865e02cc14a80b70732071a059c295065e06e495486550286102c14a83b322fe03343be814d259602dc007827d165a152ca06907b06c21fac1af8a430eae1d643e980b3165d09f614a83b322fe033405b854f04fa4a84524432f86c60a541d9917f019a003c57b80b7074e42dc3f3872b13ee0cba1b1c295016e) (ReplayFast.packedGroup 6 0xf3424b81f306a212ec0c0818d043e36542b982910cd23e1210fc21f06c512ee072864a86c7182c36c8d9906c606ac72441f3879a01cc25a849d03e6503c36c841b8caa01da03dc41b00f512be20d85f48957106c25744a7883612aa216c41b094d0fae20d83ea87db106c1f644098836102203fc41b00fd101e20d8406880b106c20240b3885a02ca251c4a3016510ae21580b2885310a40594427884e02ca212c4250165108e21180b288431084059441f883e02ca20ec41d016510be21780b2892f17cc05942d385a63d12146d0e90519000621180008747109424b439387463af2127c39d049d08be1c9822e895310a42a142d187220b4224dc02b09ad124e04b86fe890f05742c64113821a044a0dbd2ed036d015602a8534881b1994206445f8b6213aa05bc0b7024d116e2a9873482c7060c0b1430587920c12228c53b22b200e4847444f9e823d1c32e8f44854f0a9c6f5444d90d6141c07193e88863030c00243e78f1e0012131c26313c10e6632b83e70b2508462b8839880e301c404e821101c50f9e32b865b0cba3e3a0acc00d02b10f4e10c90970ce50f2e045808500450186030941723ce054a073c68f08b60294073436986d233121d1ce4302ca34ba005c00b0026026a1d0c5ef016508161028e76872f025c1aa4389814a03b21bed31d21d90dd627881d486cf17a42ee8218852b0a540594361826e048c295435f8032004c07141d583aa1144059435d89b21352192c4a901650b4e1698f40864717c419c8fd08643210415e883a86330d8458a431794360af44ff42eb84ae0bac32c8e7319c20bb60b58dc285d739ec674816b1b910b9e32e8e7285a7196c7a442c38b6e44da146d217241e0a32000c3cb09b61e14000938a857f13ac50383fc856f06fc1cd870485530aa420942ad812a300427f874b01b60ab49868985008652cc33742ad8cd2446c12542a9a23650d486c429f853e0ce419a832312a10a7e1e98cd6852b147494f8cf1084a3e8203ac0750165092e22784310165092628a91ea846b01bc88d413182624aa40938076843311341af80b284130f9c05942059ce6196c73d4129874608d2059c0b3267a04a2059c20501660924004c00f001102ce0598129840a2bf2059c0b3167e0a5429d86cf21a64cdc1d5812881670a54059800f04924a5410481f70caa27249508637043209f49858adf115e02ac266833b056e282c2d58ef9092620aa10cc68d0b7e3b22059c20515ea082432a92a10c6e2bdc059849f1d6102ce32a820501660922104d2a10a650816102839d04960864a22874d20d622cc10492f9052a258c55a8b2c84330a54104827d254208141258a31070642a45214209852a4a848508205073a092c19b83bd0e9a41ac85b8b32840b081414f8209073a27244b2814d15be191c2df8218840b154c10482950496259429d92a121421fcc59b8adf066e02b43d98173156e047434a8745040a0b4a14fc29f05520a548be89c885530824283429f8496082459c873912c90826125829f0552082450594ab019a4b2434c8b3885532ad414a429f852a2ad414a824b02524b2c4e4425d8c8e0d4a125c24904962b7c0a682950aae4b2c29d85070ad5092e14a824b04924aa49508a8904be2922125c24b04fa2ada125c24902ba14ec55b86470a0e45a211ac3250d361b149a687d10a1a132210cc3250d364d342a78b3284132ce414a92a121422e5a059c0b315f506ce091812113f106662b98290827719bc25941298d4e4b8c73f40918122091a080c24b0e8502a636780a8819f4ac4563407780ee12740658403019e04a41e6839f02760404189413b890e0e5c2a892e903d21a6c2c89328825312741a5809302020a7ca768313092a126c28088e30fd9033e03b80cb080604a424a8487019e127409d83130aa611a42438383072e4c22095d085265104a624e8077090e033c065840308d204a418983d70936132c2568537025504a634e82ad02522184066873f18021e6c0d94077893a032c201820908d201dc0cc8494836708d414a419986322c940d940778196100c03b87e5093a1a6c9df93bb062501de0658403093a0824234830903d206641a683cd0e66132c03b4199a77e0c4c0cc820908d20c240f483870aa61d2412591ab096908261a482bf286e12d4189839f111e0a7c24a40cb8432032c18984b304ba082424e82a905860b9c23440dd812e0d6c30180ef0ce619d406e80d908de234a173c8db09290b0e0ae8a0505fe126c25682c3052a140ca64845e8587025c30180ef0ce619d406e854085531274243831d02ba0d5c2828f428413127410c8487063a032c189815d0c8e0aa40a582c3097608241a78f128587191c243849d06a60b0c1ad868d0a150b0e15484b50c8e11a4060825f03d1052e2ac80d90295097610c86d4846b0b0c1cf4219819606ce00783128197032c10c8199093a0e84090825d08d20a6c18b83d10602434c25a83750aa60bac173873b0e7e18b438581e90366030442c86db019a08d407342eb8aa612d424e812107421a6c438873f0e7a1c2c3f281b304f21b3212ecba9079a0e2424e8121256e12d434d83210e7e1c2c2634219808e06fc985849c81971b5425983a9093a154c09083250d360df49dd84690fc61f943f487270e7a1b7c38582ed05d606cc1b3835d019a1af426384b50196)) (q (ReplayFast.packedGroup 6 0x3ac27c84ff1dc2014c772807f1daa083c6a681cd1dbe10d486b80711dba37cc015838708ba21720e6c20f1a9a01fc76a813b199200042058ee100a63b941ff85c700a208644c28ee70b3212bc8d987bb039a3ba2107c07f1daa04ec66480011dc2102c0298ee5004a12a476e84351dbe171c028926b00f63ba437281cd8d020a24781912d0a420be420494a51dd901fe09d8cc91dc2102c0298ee50b92013c03f8d4d004a12fc03d8edd0dd2469c21a87870f7e3b7c25384af24d611942cd871b1dd23b9c7758eed0c22073203fc13b1992013c0298ee50b92102c03f8edf086a3b742ce802b03f312bc37687be80ff04ec0298cc91dca172420583ff043226147738599095e1efc8d383a100fd04ee20580eb09f23b840298ee5088610f40698edd1dbe171c09d81f9097e0bf20fcc13b081603ac27c80d3087a3b7c2218edd1dc2014c7728655020a19747778ee7012e3b8407286811a9a3b5472d86ef058207e209dc0531dca102c07584f901a6110c76e8ee101ca3534017c5f10951000620580eb09f23b840298ee50276110c21e80d31dba3b7c0178213050603943408d4d0de63ba42318000805f014c772840b027610f476f85c708863b7407584f901a63b6c77080e51a9a00bc25f8913020a1ad4779413b9db6014c12380ef00a63b946648227081603ac27c84ff1dc204ec10c8e5702e203c435986b5130a3bb47758ee70cba37d433789248277014c7728227081603ac27c84ff1dc210d41668edd0de63ba41d1802b0b862172075c20f01d63b74205813b1dbe10f4664802b00a63b9477082690f7a1efc86691a7224a11741ed815d0b1d0f6e205843d19920e1c6f984e70a090e1e25d800480e302742e185c91dd23b541669289051201c2134c269041e04ec76f80531dca03ac76e859d1dc2102c1c38eed09ca0b343798ee90b8612ba1c3c0531dca03ac76e859d041e3b8420585c5095e1abc082865d1de509a6205813b298a3b7a107c40b02763b7c21e8cc900a63b943b7821325f6089c76d80ef23e649947708681114e1bcc2598673078e1b5209dc0eb1dba3b8402983ff043204ec069820f04d20bf60728d4c80031224000426980a63b942548053045717c4772420f9dc203ac76e805307fe086409d80d3041e3b942e383db0456353472d84bf0eb6195408286510d023b548e186ef0d3a3bb2115c13b01d6014c1ff821901ca034a107c097081504ee075805307fe0864205809701d6014c1ff82191dca3b74770813b1ae2083c379822c841f03ac02983ff0432133c76e8ee11dca04ec6b88057249a353446c876b0f0e122c205876f045a12ac32a865d08ba0e1c7778ee70a92232c134820f045504ee20584cf00a63b942e380e51a9a396c926875b00ba44b476a84050d02122477440eb8816014c7728443199204ec0758edb048e089c17e840081d7102c22184351dbe014c77284c9085a03ac266824105123c0c290833d1dda1abc3468eea899b014c34092fb079903ae7708d71045a03ac32e89851dcd10b62058443199210d476f805100a63b942e384cf08121dac3c38ee10de63ba4244842c8993141409dc40b0886332421a8edf00a2014c77285c71dc2057427e813b031636e4013807901e203bc37291a7130a44b43df8ee7080e166432e8489095e3ba4109868125f504ee7708ee51db61acc35a8eed1dd637d490886f30275131e3f0830a8817102c0298ee5199210bc77044bb82ca395a205c0531dca3b8421484231dba3b7c8d6830d03f32114775405380a63b7c0fc8cc9088e3b8420e845f1db907e60fc8ee08747117400282fd82e2395a0fcc0531dbe109417e84ff074617ec10981f908823b74015805100e601ec48a86e71dd2433420583ed08ba0e84002440b8b4643ac77342fd9dde014c76f84250746084c2208edd0056245417e8ee887470e8c6a680531dbe10942208edd08c607e420591310c0e3ba42e08489270a127e8a484aa8817014c76f8425074635342208edd03f2165c2d685451dce196485c8ee887470e8c72b43df8f0e10b21d1c0531dbe10941ef84ff03f2110476e840b02ca05c40b58df31db636e4883800d1daa35c42ea83a308ba1184773849391964872205c02b084a014403c80050dce1ba422e90cd0f0e0fb42558597091220821efc1f900a63b7c21284411dba00ac0288073096603bc1d083df00f21b9c37290cd225a101c24f848907da482c77441f980a63b7c212844103f23b721efc5cd0baa3ba43408ed483f3195424d81f91dce173444f41f98caa109424d8ee70cca3ba4244842d22924e12029c43b22323324770842b00a6474476e40538426467c6f9843b22320f7c1188ed503f23bb400d871f232e0b942e98cc90856014c76e8d710e82191447e8db887bf438411e41f98876464a029d19f1be6014c21d821303f21c848d3823b199210ac9af8edd0e8236e21d0ce57199203bc078816b02ca36e40068df2870f1b64777429ba4921f540774149906e052466281691bdd040614d838702010db670e8fad09a63f2a1b1c643103d027e9f0809f09010cfe19e81fd092507362ef81cc843f108c20f8fea83e70f7c13d41cb892e0e844c641818302061e0c3853b03460db48ac818d0162102c0e5418183020d0c19f818d0a3106060c6818106921a342658f80830307cc0988313012a) (ReplayFast.packedGroup 6 0x165c109805d082a0b6c938839500b2020402a8d831b22287c6b240819e4e3cc479691930a29015602a8d231f7a1f0c81c91932049016638e871303b61c848d380811f7e3c9c7de8d831c36183c13c80591f6e464c7e04081856234946c9881b1d6901762d982b91dc207242d885af0426017438e87130a1e3d4a02ec1c90572084c7a08f191ec201743d391c31ede020470482dd1ef213a435445158d623cca280c5011ea5143e01a8f4124da3dda286d3c10da5142e7f28d1d0842402227ec4fd1fd1086e00680ee839308c411d82b90b6616c42d685af0bfe18042cb8213004a3d4c7bb8f6f1e323384280919f1c12086c6e1818b039209960b28e728393467c7048f731ea6072415791931ef219dc2e98265003618742bb421b8986058410d4503996a32840af8c8e8a0333842108f6089fb40342108d2089e332f42108ea089d738f475881651a411356067807089930b6c07742b98b5a17fc3008579064a0ae45a784c908c210743568f6689930c942ff86010b62132426a82af0126136e66e84251ea1135630085b10992135411d80ef01e20f5466e842502d605946e8800d1c4d135630085b10992135411983d519ba10940b88fa089ab0c942ff82b9169e16cc2d884d50b6216b47ac84651a9d135679e8e6f047a02140b681671c0a36fc07b83e289931804226c5790d590f5665c84251d290e9e1d4875e86c71964127432585721804251832516890ae62d885ad2a3d09f611386591eb610ac674424f9eb610747b44227844e10742128d06844f3f742158d1483ff3d5c20e8f64822f14ec9668129040202dc52b811720ca1a9c32a863703fd045e09480b70402195429d92cd0c6e2b0c08b8a1d115e1a9c0ffcb4b03fe2bba08bc21312b2089a05bc117016e27042a983a902520804581853b259a28fc3108661161902de29d824f01761e7405b91810a62492a05bc117025202dc1d38201160603343d78b0c849f04a429d92cd022e28fc05b8557100203341b18b0c8403045c99e8046822f04a432a83b9022e030c35c80f10da6461c19481890e6e061e2218506822f045c094853b259a295c5598b56822f2d04094853b259a292c1278117066e09f455d4129815a2da40c3815d0a76080409480470d9e4eac0aa8e14825304a405682b8840314ec09493c522d602c4088842d023202b45b48187023a0cbc10082b9a0ca011a100c15d057246fc367856f17520b1c28388c501de01a4a158200857327040908ad0825302b45b48187025209d4023815d0a761c3486391bf0d9e4eac1c680b1079e15bc1d5844d06a904a60c38b69015a0ae41ea8a7914c21b3c1c681070d0e0f3c09483ab14d90f560568b6909ea011a15ccb1309ea2a62056c3d50a764b348c78187066e295c5ae8ac3015a2774264813105710f560c383370a764b349e2842d0206295c1c283d504ea0ae615c88f087ab132455082b701b64e42193c673059a08620c3c97b16d209f41ea80bb07aa030c29d92cd09d60c9c56d818701de135426bc4ff10de112a26acac30d1a2d7434384d687ab14ec9668f4d0342136a193c3d50a764b340618327012606840c343278a764b3407784d50431061e29d92cd0126061c8df804714ae0c9c56143d5812a13fc1ea44eb8a764b3415f918509b6030c4c283df07fa19bc33a82ad28fd136e29d92cd252a3d34078804714ae2b0c0c08327864e287226cc44b04960afe2d882be85270dbc1b594150526488449044d781de0f7c03884d580d60b3429e8416899b030c35c835b017a03c40c48506899327740988aa0898f12342448d68897f32e42148cc0897740142328fee895f12ec257842b085233e225dcfa319ea02cc7dc44af99e210bc7d244ab88563a6a22cce3b085638aa216c53b0e89106620c9217060d102e2108e328813102420e84251a19102668d842b1fc501c6038900f1a4a10847f54405885202cc6924401a05a10ac69a43ff885202cc69043e788563fca1cacee1285e00d4680407180e23f7c2128d0880e310ac03842b98e9a41aca5682b882eb0e540ba816b02be32b20bac1751b4501fe03f8cbc83db07b407143dfa4fe0c6c078415981ca056217ec2fd07be3a6c20e8ea487bf10a42118e9487b73ee47d1841f1f550e8e22c899c87430c4c090849c870f3d7c7b6842119dd0bf67508e97083e3aba17ad33d00090b0647a80ee855f12cc1f380050966257c29c86d3057a4cdc4bc42699efa3d5420f8f62845712242458d86844f075c012420f855e376a0fcc47903f108060d9898a83f319ac0ea41cd850e094a09dce7f1d121acc75d4105a17247aa075cd0b083a346203fceaf01663a5a038cd17083a3492029c6a92179012e18684c6804b3b8c000c0531dca00042f8813b1992014c7728ee100021974773804b043226146a680251dde3b7c2e381050caa23dc6b893691dda259c38d8ed480973b8409d8cc901d6014c77280011cae041420584f909fe10d41668edd1ae208ac17a845d000a05946f982012235000609d8cc9081603ac27c8ee100a63b940008d71009608b476f84351dba167401592171992102c0298ee51daa4bec2e481f88003000403f8ede8003014c772813b00e24bec1098681000247348778ee91992102c77080510912101c1ef876a80ff04ec029807125f6102c07584f9242d01c609d8cc90816)))) (q (q (q (ReplayFast.packedGroup 6 0x13f699b801089f745d4008427b84f60042108c21100210fbe1f7801086530ca40084315862a00421d2c3a5002109c6138801089f31e7400844f589ea0042279c8df002113c63ca8010817b02f400844ed8c4e004200ac0150021058e0b1801089b3223400844a189420042241c483002113463bc80108043008400844cda5660042265d521002113169e08010896f4df400844b58fb60042259d293002112b694a80108947461c008449da4960042242d1d7002111f68df801088db4564008446ba2fa004220dc5550021100e2b38010879b13ec00843b989f200421d0c4ff00210e7e2ab801087231b3c008438f8ade00421bfc56d00210d3e2b58010866715a400843258a76004218ec53900210abe0c382ae81cf184c0734313a5420042184c8cf09a200ec979829d003d0b9e23682d3859a03ba08bc11700210b461ee835905a50b2600885e30a7215d426281b485330044456834e849b39e41738e7683d3030c0f442019cae39cc7378cb50b7239a2088cd7b1ec23dc424881111ee9061e00880050a72195499e81870da64cda0c3c011000a4cf432a91870022001435c80c301e200e4502933d2542080429c8655030e547c23e882f075e527c2928457065216242e884cd06b20f74167822183863efa100c2210022001435c80c301e200e4076824d039e08040668a0502124cf495085390caa461c4ba84a3012e110c0d0835907ba547c1ca82d312ce12dc141891f121619b448e424d8022001429c8627094625d2117c01101e203bc12580bd03aa01ac2aa847922360e62110c0050862088400880ed01e2017c0f485390caa1ae48fe8741064a547c23e845710290886008800503d2125413d4215802214e42eb837e83d300440788447088a09ea0f2c4ed0021077e0ef81e51a4e10a469c41e5816610ac81841df9ffe342c2178fec838b034410c41b78022003407b87dd00c106b697e80108283019488d407787ae33da00bd2cf17d9004603b8141096a00442598017062606b42568561073d06b699e8076834f485c10c419f8cb63e620a8c615051d050618080110da1049e01288ab042a0884669410f81e203149ee40dda70e4f7433a40c1954e0902008c41b00ee419403b8011071a22bc0d64011821e0e3c18480dd002e419423586d527420a640608bcf284e12144ce835f03ca067c00883fd02a20b1c331410f80ee0e2c0558309002e03045e7819f045e4fec07140dd877201da064c67501de0b4407840c7818649fa047c48909163d243408d7680ef005c1898047073e031c06e8403037e023c03b83a1034d023e023839f018e005c18980dd080606fc31284b5019209340f486d5070a023a06ec14125d2439c28b80768193005c189831d037e0ccc24e8625079a18e425a408fa6aa032475c4017801e005c04781b70c8e0d4c0e24017811e06dc00b86a7001e1b54826408f836e049c2598009011e003ca5580930daa03741c8408fa956036406a809302620d2c087818f0592023ca1e81de893f12241274495a48e034601e80d088ef1074653446986de20fa22accbd02ce33d220ac125024626e2203c23d048a011456d43d7913a3a240b48dea876b127c2034395818618ec4ce434f897a2c8a1a2c60b068a00d41a7439181e20e44021824887230e1c93483d286e3182428483b4869f0c9c1da8604865f176c35643278c1600d485e42039a36404c204842f203a034492341b7876600240db877d01aa0c9c3a28203028618aa193c00f029a04e434686d50996141482541c588d6071209cc1390012024c1a28808856f13e432a812909fe0014081c4ff099e19549d08a0502124cf406186b9027e0e041ad80f1020645e41ac80730886111c15b8977008e18644a742b78d1a121c15b82591f4e3efc7e784a91ab10ade34682b702462244711419181e202ec07781910b9601ac26c42ff80d60862168c985064d0a060788119930a0752089c4a71df60fb2088d1bd006a3972053c4551d79002600480a70213030c9d083d70d7203c41b5863b00721282053c0a70012155c29d811322b2068c05d80b105920422053c009014e0e9408881190c8e200c197806101dd029e0538005001e0d641408e6c857314ec1bb83710942068a158c0fd19f600340b28e1e844f089c27e4281801e121a0bdc359095d029e004853b014e4a4c0d1828101ca05ec9254281801e0024053879f069e4e84002853b03464a4c077800d03ae09e666d81651c05075e0b881671941029e004800f06d6460427980a7230203541b584f30b76050c05d845101e1029e1a780a7000a075c078819d04b7096c0b8816d191d096e66d816b1b79075e072817b22b1029e06186b902f603c2004c0090722003c0634009814e00240d681e9070a191c1e68b97092906b60d68025079a07a40eb846881971df40db874501aa146c16880bb0b29029e950905b25ce4b3409380c1014e146c00282ff27f6032c14085948467261410c41c98c1600d4302408188ee20e202ec05d0102406420e902c810310a420f900c80bb3fec7ee84231fd1016612d8a4c806b0ae42d88601006a08cc870850080ab13c474b40358b660ae477081c90b6216b42d785ff0c0215e410980591f763fa481a8f2f006a49b4388865100ba105416d8d8f2172015202cc5ff217216cc15c8ee1039216c42d786010af2) (ReplayFast.packedGroup 6 0x4fec08b80f101de043c01f819d07c6073c01083910d1a028c65a8ca119d6075c0918cdb04b213e41a940a3805e0e8443593fb01de03c40ce83e300420e4432a802701461104301835907ba3cf424d812e814700bc1d0886b27f603bc078819d07c60084201803f0772045c08183250caa19bc166889b29d20f0c0128c1524f6306a017c655004e028c6478dc3093636fc21a84411b82371493d8025005e53a2051c655004e0e8405194710cea110407e8113093604bc17a816b1ce504be1ac83dd1e81044e08982f506b20f7479e411382d639ba07ecce119ba11842d180330225028e1d0839101e2043c34680a30a0632d4675825b11220d641a982f9037e09dc12c83e909f1028e08783910caa0e840b5816102de39cc6f28e6d09360d641a982f91cde09dc3dc802fa60e4612013c02f07720e8407e80f101de043c01f81cf014635040138e4e814703f4051802f025e1b4a051c3a110d600bc07883e3033a00fc06180ef27f600841c880a30cde180c09a40a3880619541d0832507720b34334889b07862e1462b8c7b24f6235a010c313004219c427980e301460a2c87940fd821e00bc07884cd01fa00bc3698d411bc605ac76540fd899a00bc1dc83a101de03f40ba835906a60be430182770cde0b3410c94e9018a4612087c3a1021d04d61ac83dd074203c40778e8d0562043a017c447088600bc2218447087a0ee41d08f871ee63d9c6be822d0caa06e42018134805f1a3404b80e51f22070c7ac8f871ee600bc6aa41358b0e0abc28682250072045c09a8258844b033c7ac8f871ee63d9c24c8d7d12122252097c68d07420abc1dc80f119ce003c097825904ae03c401f86ab022e04d60918e0c825f3b240b581651bc2393401f86aa821f0adc157402d846e043a00dc02d00361254113402d803600b468a8d21084634d2016c02d085e109480c402da05a109c806401b805a006c1ff8400805b176c264402782ca3b2a00dc02d1f0e04bc870802d044a3fec79492711c5a0d946ea802702c203d417285970b5e16cc8018eff056a085c38a81db026a1c448c9865100363e4a172c5db24e238b4a8384cf21c23ca430482131fd20f9c8c9851305ca3e4a1b2c02d1ff6176c87a8365044a3fa41f384b7140a21aa1b2c02d044a0efc7fd950724e23fa41f383cd06ca0012112c02d1a0e34d4097c5b107f643d2016c12f1a0e34b420884e7005a44440ba83f8805b104493b8ccf0b3e139c65684e51f26137420d8b850bda475464690e1005a3364406801b0e3a1c4c0ed82ab0d5e34fc844837c825f0fdc0f98411025e10bc27384ea825f10bc811842f0902104426784e509ce49dc7c98e3d1dc250bc870804d0b3e089479782e500361c7438f8713232e076c8ed812f0556376407990fe8823104c20f841089030f3425b8413083f15e41fd43f9800a0f3440343f7885e3fa21b2ce2d1d3a0594683431f82ce39fa18dc0e508d903ae075842b084a3f82182c1f305af141c19284fc84a3107c7b8421f8af20724101c203043e34a42139032843f108c7c641f3843e0c6c0618251043e00f40f942b991f2241c1a942b386b2221c1ab42a787220e3a149c0c309010946078821f01a20a4c128824b0186271a149c31d24fd087e10f8f6f1efa10a47aa421f843e0cbc285427d89fe541a128c34f08360a6a10fd11905710836153852a83ff232c87541e3831211b20d1d44707c505ee189851a82c70f740bd414b84fa140207fc1830a5e137c07f8060828705b464b406180c2200c1b24039a5224e7401c80898766050c1fc40838296001427f829b07ee052c00285191e6a19ac10c81ff043e020c27f84030666022408f851d0d46058c2c5936b10621bf405283048113024c0418189031a13fc333866b0666094404486e303860c4c23681a305064d8407283e305260832044c0890126020c16b9257273e0acc9f9885b0bd60dcc0f1885127a90946189936a83ff100c19985b50d120e2433d414b8a320e441fb8333080619ac79a8535029614e410c8313226a087c448842d0a1e018c04293871402094424b81fe843f087c18f8429083a406a18fcfdf08463ff20a5c539043205740a5851705fb0064058845082970bf40df814b13b214ec104831e8a773d4c7ab84231ea1145e10c81f70712511c28b80228a7307dc1c484e0863f0c7c4e645378536086229ac95707ed14ce6548ca5085232aa202cd37080a3422298c16b02be32c220fcf61083e3d4a10fd02f043e403a1c4c68f07123c32290c65b1eb50fde79a83f70cd609a4356851d86264d821fbcf3511960fdc35682688a330c4c31b43f78cd6232c0e443f58cd642f218dd10907ea0c6c1fb85792286092a285c50b0a32340c20e8d108a370c7c13145198a1610942158fd8841f23bc1074517807200dc2364201840239bc2308e788a2b129c77d926e839b0c7485141818e96027407740158106025400a81810836104c28a41818126025428b851903021ab42f281cc8a33446428bc0bd012a14561ef82b99ec63dbc20e8f5480230ae4008450d8a1a0042056c0ad002104a60948010816f02dc008410982120042216c42d0021143e8b5801089af135c00841038206004215bc2b7002102a60548010855b0ab400845058fba0042228c45100210186030801083e707cc00844ff956a0042074c0e90021)) (q (ReplayFast.packedGroup 6 0x19ba079c57b0af2013400d801d00660e841e683c10a760f7c2db866f0ca6047c0d840b59f4a108c7d0404d803a0f341d0804d0312060c0498100809b0e841e68041aa0e013200dc01d0742006c3058345006a024c09e813305f603c407780411385006e1d0801b07be281c02ec3a1020e0f7a00dc01d00660f341d0801b0097060c025853a80370f341d080f101de08643f0806b1e2a091420b85e5061613bc44088cb0a96006a00ec3cd074206340c280b507be017400e83450a6d007602e83a1016a0f7c0c683cd003a182c29b401d874202d41ef818d079a0d2c29b805d01e60e8405a83df031a0f34a838053039203ac465801d064101761d0818d016a0f7c1e680f5096a017207ac0ef0432032484b80830cdd01761d080b507be06341e69507020a0172079c3a1016a0f7c0c680ef079a0d341a48343018a0e4408183d2818b0e841ef80ef079a182c10c806b082e232c2f2801d136a077a05ac18b0d7100ce1f280332a3e0e841e6829b085210747b280b5074210741e6829b07ca009c0c18e0707420634049848503120f3407985af28ba031407a83a1031a024c0c18189079a04068ef81c1035903d655488c115c20cac3438fb2818b0b742b986a9018903ce1d0818d0126060c304850906e2177457180c5818a0b8c16f8f2a818b2e7c79240b587420f34019829b083a1184231820900363a9c6af818301ca38dc24e8d8d03562762019c3a1079a0a6c08980f1020211741d0842b083a0f940ae80c500e2048c64a803307e2130c3b086f9016a061465380f502160aac15a846f199502d664a80ef01e211740ae818f19e6019c0d780f30169048e1d0811307ca0314038842b083a062c67983e5043216b409183f50d6203aa091c3e50811031608983a107ca086408080f1018a46c420441138202041e0c486b8820b020c20441018742020c214842b07ca0f340808d3b0207541c20441018742020c1e68101053610a420e901c82030e8404985ad0a3a1822051c0a3083a10ac67940a399e210947d0405d801e03bc934800f009b1254013c4db083a10ac66f401d801e0074013839901de425c10c800f004e0e6432a80d10209009e007801d0caa41d40e485db092a052a00ec655001e009c02680a300ba10cc19381c91f763e4c98e801c81470134013800f0146017602e914f0731028e02680270caa003c0e485db013f3d9c20e8f58804f009c026c45f0732003c01e91eb0caa42e2013c00f0d1a009c1cc804d0cba3d5c20e914f1ec90136007868d004e0132027c03708a101361cc914f04a1009e32a8433064e41d40e483410bb60d8ca778f40801f0e841dc80270042025c223804d0d1a003c7c5865d1eed003e0c381c3009e0cb404f800f04b20cb42f88687074e2d72027c1c3030e013c0dc409f86b2113a027c3390caa1b4c007855f04b101360108443088e025c01383b90742043c026867506660e440278ac1158611ec00489ac809f0f741ac868d009e1a1c7d38fbf08c2145418981a11ded013e346804f11222d7423a800913b1013e7d38fbf0b4611842538efb07d501360878ac706620e841dc8021012e043c02380cf0d1a110c043808d004e01341aa804f06260eac8698b630806027c131847b022d027e04484ca809f02ac1d5831d08fe4964a63856511d602d4268809f0a5a0a8c3ba404d9f4e3efc05184611dee2d3c92c855c808f0f7418c8009008e2b1c083804d1046045a026c2bd13b500861d08021055e009c1dc80f101de01340278101007e073c19281170626030c00481a1020600942a58263042e048c6fe8e090d021964707410380121a34067826302463842080c04d07420084157810106b20f7412d8e6c8203013c07880ef013a0e8401082af0772003c097815501564e52027c04d0742013c266835907ba336a027c04d01de03c41d08021055e009c1dc803f039e0c9408b831301860024080868d019e098c0918cb0809b03bc0788021004e0ee41d0804d009e00fc0e783250186040406781128203338432c8b7119de04b4674404f87420ee40138021009a013c10982af0206338407780cd0772196432e8cb5004a323c2818b6f05d6339412d85a50062441c166844119a6337c66e846124de1d6c3b286510dba470c94681d90202076a081c3a1055e0ee4081413599ea050c65e407b86262b6a026c3b9009a013e1f480ef01e20c4c0618adb03de064ca74404d84260e8401082af004e0ee4012804d0206169401480ef07720bac166804f00a201ec37390cd0e26076431083ed026a05ac12684411cdd04d66e18dbf08821262097c12f1b3a05ac6f2412f82c205946d4404d809a03bc07883a100420abc1dc803f039e030c089812f02ca05a47398e6d1cfa0934a8183d9040104be1d083b9039e156a096c40311360f0a089c3a10772045c0ce82af038e1a340239325090605144da86a71ca5040e08b84cd038e011a026c21301de03c41d08021004e0ee402683a100420abc0138025019e00a407783b905d60b34027805100f61b9c86687130b52370c24c826d088236fa027ce7102d63702026c213007e073c18980c30bf2033c012802902061c5c8d3807b009a013c0288e07242e37f2081c5a103b2188409640fd81fa372c0b88dae81fb05ac0b78e868147118428a402f912209640df92c680430ee41d0802f10d6) (ReplayFast.packedGroup 6 0xd5416c91c125f503f68709249199a03a600a85068197084c06290e1063a01740f98767019611c407840cb89c2141a062c0650189031e266837b06b1031621c803d0137017404d409380de04cc049409f89ce055204ac6a71726050a049c6a7136a32ca037cf7b033e3e3202ec015071e01bc00d86d2802b01bc00d86d3018e00541d08203092a0e1a00ac01b002a025404983cd0c160a6c02e804080df01bc00d8325096a1334256838d259a043499e818903160f8c72c80c501de01a4203406f802a13ec04f824b00de01ac077406f81d201bc45a80fd164e0d348f9834909fe4364209911b0af24c7407480fd06920d340248b2709fe1a9c04f801b019501be59380fd069a47cc0748349009213fc353839f013e006c482806f1bfe08d486c8579263a032e1fe874b045e11e406540fd873e2c9c04f84ff032e065407b815b00de092a065c9b5019503a60ea809f81d20d0c04f40e981d20d3404f40e9823e0e3c27f801b0c16044c094913126da03a4856811d06ea01243a5847901fa032a08ec11d0036182c094837501a2228a074c3c501d104a600d811d0c1616c4225411f89fe1a9c2ec84ff00360d0c72c8197032a0e2c1818129023e181a08ec27d086e0472094d065080d047627f84d701dd032e1a080cf117e288a056c6990a55027e07481f280eb06948f4404b80ea012c00d8325013e13f415b8506813f012c279801b013e032c1c683cf07560554353819b022e069472a409f813e012c279832509fa045c99687e90e164eb44ea409f809613cc19289bd09fa045c23d8b0a80eb0e3c025c04b0722006c32a897516220cdc0df89d50212035418980ad0176293c27c8385295a3d0412e81288097006c0c0804b12ea2d5c39c809e8097106c00d8b5300ea0c94276834f023a27540a68ae70d3639fc30684e9232606ec24e836b096606b4072803f0422012a08ec1a9072a2d141ef82091cdd01d60c0839d003625d419284ed066e04c44ea930b0aa62b9c08e8147077a42940b9874d0ea618f434a906f08b61c949bd8a15019a01d424b829703e208a20a3c383070a2afc1508a4e823b0c9408e8147029e1ecc44489e283030e445884175883613ea0b7c4bd0a0d02f622380bc82d7006c0b085fd03d6111c16086691c29001e003801b02c2180c002820b02aa0c4c919817d28560ba20b0c50703e5020610d83a480db0cf4122404381020ee4007806d0086030c1fe406d8af207849e38241067a01b40aa813121c9020628384e70432020493f40c987220fbc064415d88de003c0ea82e1230905161dc800f054a0984a4f4091808a006c1ee8443088e19540544045808a024400d835b07ba057404c412b839e11b204cc68d091e3d2a048c01b06b603c404680450a0a057400282b7028a09ec47494a70a7e10e400d800511d20c741ee897b2742462448d83811dea0db41d480990d2a04aa022c15d00360e7c00484b308da180c1b5886b27f606ec25080450121057600d835b06b1051600d8005056e02f20a1d36126d61a8a09cc68d03863f4a097c48d1b01041e24484911b0502a66a38e8b1d0e12a4741409992861c1c495401b896a026400d80a901d20d4409c83a10e9630041c784ff020e030c1564107874200540c088c705e2064204cc01b0e960e8400a8c0109fe180c04c81d5059a1ec204cc01b0742026443140f5828639fa02ac3910ce5006e00d81f28097012c02a401b8742041c1ef80f5031a024c0c4801b079a051407284b50d1a058410e815d01a604bc2524161853601020aed1df1ef105160f180f4820f041c07aca0707420f7c1e680f52a0e009a056c65508d604c400d8005066e035405d84f915ce2a5c527825f070a2afca5686470159035600480f101da11b4259808b01aa0dac25040cb864a0e4427e409f93aa2e743fd8abf01962b9a03fc07f013e12fa0a1c8c31bc904f620e8c92826b12bc0b48167097e1152099c14515da04844ed404581ee0114011412f841e5462044c3b3011206ea051c0a31c52102c65440a3814610942158e26825b374c64b84211bad048e0fb84e082270a1c882410b9c62118471f4105995e05ac6d2410382be3272080c3910ce103f667182e881d703f409a404f809e487c078804323d615f48a8927f01d607dc8ea840302010206238841b01de07dc03380808203010c124821e81d7139ca7a857901e5013e07581830016013c8d140ebaa9a0862059c53308b202cc2178e28816b049c17440a388ee329204fc07f085e12aa00ec01d07b5016602c8d78804f009c28040719ce639c420e8e6e80b31234127404180820942029c0ef01da019433f404da21e19ba025c3d5083a10ac65d40418a7610742148f64806700cc04f846500b100ce6a7841d1aa1007605a841d08523eba00dc3a1079a00cc00e801b00961254026847d0082024c52f805310820ba419a8f3c80a712547ae404187420f34020804a809b0e841e6804b2a0e125400d801d0c16014c0e48093014603ac358828700e1012e1d0804b0312013435c83de818f0e841e6829a809b0e841e68033053614ea025c3a1079a14dc1d080c701e1006e00e83a1009a006c049824724ee040200dc04d003a00cc1e683a1003603cc0258101879a0e8429b40f381a247aa00dc04d003600741e683a101e603c4077811f0a6e0f7c2db84ef2632))) (q (q (ReplayFast.packedGroup 6 0x1ab42c1887d000243840f9954d0016007404290f500320ccc186802f00ba0c4c3a2933d2a3e0ae49d0401d800202f40f9805d064a07dc07880ef0186027405d806b004605bc1214001800201040e48027119641d4005802f003a08ec0a5809b0da608ec0e48585068e519426a401d803a00bc038401d807612b4005803b003a021404583d103e60ccc0fb8027000201040e48583017a0174019401d80ba0004157802f003a03c201dc001005e1b4c02740338e8a02c42b180de804f00040058041006a07242c1802f0186205423f401d80fe03ba00dc0a101d9000600d80c3005e000410c801b003207dc0f983330016021400e80bd0346000401782190036007400c800b010a01340fb81f3066602f404184731071006e013802f0002086400c80830cce0e44005805d140a4e84084805908d2006a013c02f000208640f9801901da07dc199801d017a0174337847f1136511c228400180a619ac005802f004e08e40008033007611fc13788a92982293201dc033004e014c2f680e50222012a019c02700a619a4017803301ca00ec0254033804e0004005823900a619ac017847f04de00ca000c00b047200040f9407f852a05c40b3816d0146003464a813d0259014e017804f80320e1a005c04f0c16014c03f800b01ca006402585ed0222013c305805300fe002c0728019009619a4017803a801701fc02e800b08a101fe0298027805e009a032c42d091d014e197804f809e07cc02e804100a6019407291fd08d901060178040809f07cc027802f00ba02cc03f80b9055e059467281f3009e031c265802f00fe02cc02e82af02be04d40b2821901de425c0e5812119c200bc214852119262bcc165833b019e1012063c02f03e6013c059805d055e04d4074821901e203bc04e816306ae053408940b9805e0864077909701e207cc07483d30cde0ccc0418473024500be1ef802f01a24c3c0618528805f032c0f981f7140e125405e82ef0cde18f402584d1072202e406881cd00ba141c07980c70a2249dc8d6831d018628144be91890a5e26c4066808f09ee114c11f86950622038412c8891005e15441cd892d0d921e0456c87e508464baa070cf8b1eee108c7b540cb817a134499e86d2818f02f40a681d311b902f602e841b02c102e622680f280df012c0378fab020e3ef2037c22b025e3ec200cc38f1ef602e42218f5f01c202e422380cb01ca3e342e3801900ae35fa00cc0b9012e023422380e1017a032c072810f00ba06dc1dc806100323e34043845d08c201bc6b78d631b3605b49c38d89062644d4063406f891608b4025806f03fe3e52065c0b9017a0ee4046805d025603b205ec0e10172110c22380971c2a03f4072810f1ef6355c7c68329114a02f47af85c700b612a472d80cb249a19543ad8681024a232c8c186511e4609d40fd40bd8cea06e45a7810d08c602f4800410d9aba11846b040fd9c2a038405c83b9088e025c087849d01fa3dec0868d7f09163a044e88f9e821b04346bf848b009601d417b8e81035626244e98309037103f605c8097088e0ee40708e15021e1274086922301f9043608e811f091604340d58e80823f3ae40b38fc2823b36240b38d6e821b012c4c4832313a503f670a811709a63e7a070c0b9087a3db2065c06f095102f623f8b4f097612a423390368173017416b409b80ba0c1202bc0570135017e02f82fe8137122c1da4091846603c200ec0e904d1006e00d867906a60072047c28926e5018e7a08f3f024e084c0474015940e024400a405981860bf44ce40499b0a3f147d6822d1f6d011e1688046807b0e8c452403b893e016200ac01500ba0e5201bc6991f69005600a8213017a017406240158076084c00a817923ea00f401b828300c6026c22183f303d619bc34481d10bce094a00ac03b0426017400a803d018626c200ac03b088602f425140038172231401d8443007a005400184bd053242d40f2400380760fcc00180c30591000e109803b0172231402e8131019605541d88003088600dc46840038006012407091f4819703f401d8443002a032a07ec03b07e60c742ef81b521d6115c14940bd807600f410984f501fa47ac05e809a81fb00ec02e80ab02620054221850502aa1a9c065c4b1022d02f685c93b48123084c004403b802a084c02e80370076112405e80c32742281499e951f062603b49158091058a0ebc9ed40bd842600ec05c88c5011a0ec415180bd003e547a05ec0ab0426017401b80bd050603165028358817b030c10380ab063a11fc45281d10a4a1b4c1bf403b84260054020803788be00dc01d80bd052215cc2ee83b102fd02f618e80e508fe229429280bd06fe19ac3054037863a16b4475847f01ca00dc0318291018a46f41bf40c58bfa085201bc037017a026a01dc1eb0429005600a8213018a281a00ac0150186229418a843d01e1005610990e1065e005401d8f1d0426005401d928720b6084c00a80cb03ce0b1c26640cb8426005401d8003065e032c870805d03e6013c074841b09ba073478e816306ae053408e403b80ca00ec04d4015865e03f40f9810d09ba55348c98213002a106c870828306ae0d64159814d06ee073408ec05302270b6c03581ec821b0cbc07e81f309ba553410980150836438426584d105060f141e386ad03ee014c2078287039a038c17980ab06f2) (ReplayFast.packedGroup 6 0x6401e866b012e16b48f2805d010e4d6400a8023001200bc948815502a60a8c183836b035900be02e8013000200ac00c803d0cd60abc21f80970b5a4794223802f002a008c10680a6807b0004015803d088639d201ec03d009e006a01ec013005600bc1028001012e005404380190046002402e804301ca23d4054803d00a2485c90790db0616232c1c8829e80a30174004802b008603941af8001011a00642248333211d010e0218013005600bc1028001012e005407693870446013c263804b1425013e000802b012e00540438023087a436c09d4043802600ac73d802f8086006200ac013000200bc0278391078a00ac0468051002a1bc4a88912b24ae099c9794051805e013c1c8864f00ba008c17a83110042002473d835d026e05dc295404f8042006466340438cce193a019c009251603ba017c00100ba0d64019802b804232d200ac585002a232a011c505000100860008505008601cc077886f005e004c0108313027e050c07a81168043010c03980130046008401580ef001203c404e80e3007e03c44c285ad0d1e1844029403f876216b4a44828f04aa030c31a402b80e603bc00480f1013a038c1d880130046010c028802f000201743018665051e002c25c4021802601cc077802300860024078809d01c60144437801b005e000402e8021021e2614027803f0c0619949c3829f1cde05240938e850056245201fc01300e603bc021886f003616b4017805f0b06184401f860680bf010c03980130b5a03c434780538c6209c4319404f8026010c03980ef00460024078809d01c6013c028c5ad060213d418983ad0f8e05442e8404f80ba01362168352804301cc01080f0808701cc07880130232008c017807301e203bc04e8013001200041dc898500be086407190db00860ec418783791419010e03980ef01e2004c4c2805f00020ee410c90db1cfe008ca7082e9085a0302020c3b11091008e03980f1002600040118041077226140d3404181e2000412581d50b7a485c2db8210804700bc009805d0bba008c1578041071e4e3c1eb404180ba008c15780130b5a01cc07880ef013a0024047802f0002261421d931b26da006c01fce6f0292084c01589151bd205a474240238bba004c2d683c900e603c4077809d00124dcc142827f011e01a40178001009619ac1c7810f0876006c020803f00460674879404180e60da424482ba805f01cc07880ef013a004c004800100ba00349ca802f0772043c4c2815500820d9c17c921703fa086490e866b03790106039801301e2030c078802f130a00041dc80ef013a00249ca800d00820b9c20682188083002402e8155076200ee147836f035900be000850501de03c403380218002261498640139cea00040178013049a008465a8e77088610f47378e71095208b401ccd4501ca359a010c001003610f465e4013805e0934039801300020ee435383e11cfd004e01780ef01e202740048041011e538401c92430002008400783b9007619d420183330086004c06d84e324421304a7e88868087000414e8009011e0334071833f0516263c363830e808303c4000810f005e00e401080ef001e0ee41cc866f008201a421640418012538401d81331bc900ee832806d062d00e607780f1013a00bc000800f0772002410c805f05ce0aa490b90db01c60e64a708e7f136a41942d38316805f0004223843b0882006c0178cb51cde39e4291849a805f00042238cb50002111c017843b0036110473c8e6f01de03c404e8009011e126c2d182011cd2195440585b3042644c2017c0010876110473c801b08c239ba016c6a7169e04cc4da810b1f2500a631b800e804f000404680be802303bc0ac80f080130e7c000832508d6042406a8009016202ec04b801101de036440187450afe039c007401b80363dba00ec0c30089006e00e8ce10036000404b8029005a00bc01380010772017435382e91f8238fc1ab81b3099610544c5402f80520004043842d0002111c04b805d001e0d5401d402d8002009c04b83b90d4e00b419c82e8805b0c7c71f4029800200640138087012e006c0148311005e41941d583910156473c858800f075e5442014c0290002111c04b805d005a00e40078359007751a41674039800200ce043842c805b00a40008087085a000404b805d06b21a341104029800200648328391001e0c4c99e86368037000400d80290032025c0468403005a3a1c0198089268a000400c8333004e021c3a28098806700041dc805d00120552016c001003600a41dc8019080600e418d805d0002006c01483b9004e021c04b802d268a00be2168486805b0a7c26281548053009c06b80ea8037007400d8001088e338200dc00100ba00a400083b900ba00b4043808d00c203dc266801a805b086401080f08053025c10c80f1130a010a00ec029003a01cc07880ef001a0bb4739401d803a3822010c001130a0204010401d803a00a40b281691d0d00a60138f6e803b01cc0008265003a0094087805d000a00b4125401d80ba3d840288265000a1174000818700e600a493d80791ee21b9c866926f1ea6110400e4027821e000200ec05d00020abc002824b054e180c062401b80ba002e21683588003007400c81f703e60ccc0058001017a0a6c26e852f004e0f2c052801a804f07cc00e8019066607dc000829b017a)) (q (ReplayFast.packedGroup 6 0x38c035801b272a4dcc02583910c0604041f780dd027e434c08b80950756105401184891c0d008e6fc8caf1c02394410b82e8804304140b28102802f000402e82af021e0a9a008c01d01de03c404e80090016038c02e8011027e0012008c0010022180c00e80f1001a0c4c02e835706b217dc02580ef013a002400580e300d64e549b98013064a13b405b801705ee00840118e0f02ca134c6a14023803e38e2010c01d01de03c404e80090016038c035801b272a004c2448e07003f059466f4017a7a61a8c44340118012002c009805d022a0c4c1ca801d01de03c404e800900164e54009817b0c6e34f40b28e4a801b007407780f1013a002400593950026000402e800d0c060abc0a48115003a03bc078809d0012002c9ca805d0002003430182af26e6004c8e781d70045003600e80ef01e20274004800b272a4dcc000805d001a0f441c891cf0626506415793dd0a0a02d40be400d803a03bc078809d0012002c9ca801300ba281c0028149022a007407780f1013a0024005939500ba4dcc5038005029200341b9836b00225344071806b0036000402583b709120c2c28f83b9238a0c4c9f3400d803a03bc078809d0012002c071806b00364e549b9801300ba00348618a0700220014a168149002e012c14f84890055005e00e80ef01e20274004800b272a0174006937321860044a16829f0045004600e80ef01e20274004800b272a038c02e8a07000a21ac1dd400d803a03bc078809d0012002c4639373000208f4301807b003a03bc078809d0012002c9ca805d055e052400990670229002e00e80f101de0024000805d01b6005c1d8800b00220ee4010800d054a054c15184190062007c01a85fb03fa522c41f823d06de09cc56d815705a9007e00880170762002c00083b90042017400e80ef01b600240a982a3083200c4216805d002e0ec4010800100220ee400e80ef01b600240a982a3028a043c00f8487001e002c21d85ad004a049c031804b26d90096012866b027100860008011021e0ee400580170762007c00e80ef01b6004c25c802d029220fc147801b0062081c010804b091200a4243802b9c3205946794021800248740174011803a03bc06d8011085a0082008c00b002e0074077805d0972004450380048043002c00b801f003a03c402e883f07ba0084218400b802e007c00e80ef01b603c4000805d001600a41ac81fd291620fc12a803708de030413b85ad0c6a00ac23c930c806f007c02e802906b2002c00093cb094500a600e80ef01b610b2005c029002e007c00e80ef01b603c4000805d077200b40188037001600043018231007d00de00e80ef01b600bc0004031803a03bc06d8001012200be216800e805b0ec486c90db051a0de440b4029803a03c4077800d002e0ec417c803a802f017400b801f003a03bc06d8029009a008a015c01f005500a602e842d0cf1008e02e82af003a004c004800100420ee40aa82788043004403b4017802e007c00e80ef0012000402e804b0c060d5c14f8a07000a0c9427680b702aa21bc35381490036122401b4017803e007407780db01e2000402e80210cde19cc00b8005021e07e200bc09101e21a3c07780130012000402e828100ca0ee42018333013e02dc9078585050e005c298852f082a130407d8da680430004282800900ba0554157801d0026008404981651c290086369801f803a008405583010722000407780db01e20174192874501764cf48d584ed003e0d540ae88a310da483a010c3010722007407780db01e2000419280bb057e13b400f930c803b007401184ad01ca008405581988043000400e844709f6149c004832509da008c2669291010e12b41f1838d0e8a111418a8313012e008400c9451298e0174157843f00364d6401491cf014e1a9c0168659015a3e4a014c0f9078a0d544348953061d009600081e90925008e01086d300310086000801d087e00640438013072210b4010401d8002021c00c8013004600a486c802507220c941898745003a14f2012c0250046000421e84a2804b00a4012402b89e20002014c001004610f40ba4023800214140118025800201540438097002600241928313095a1d144ac933d099a007c34680e50c6e4a4406983990a8e033c13540218002025c02e80208047017401182af0002021c04b83250e8a011a011c001010e025c009805d064a1d14010c04507ba0d64072806e803f00041898745267a00a200ac14105a5004e00a8023004200047398cb5010e004c03e9217087e446c7378e77040a0a4425480e51a89004e73a8e71003e379402d8021196a39cc01180130012000408782c3088e39bc73b802505ba049403a924d091600e2012ce71004a00040108cb5088e39dc2e380190666100c00f8de500b62f54739801504ea008c00981fb1cd200ac0768d670d1e08b402b852f0caa081422e8efd239244ca015c001004232d42238e7700260b0c7378e73002a03941448d45040a12a2012c001004232d42238e7700260b0c7378e730e3a1c84866876d1cb6236401c401f9ce200040108cb5011a021c04b801917aa39cc00a82750046004c004805d252205540a98da905ba0ec4151801f004a00c473a840306660b0c22380ff1cde39dc1c4868f0b8e11740768515224a1954102875b12ce1944734912b03e9005600980010056) (q (ReplayFast.packedGroup 4 0x128a001c0070016000419284ed0626002402e8027267a030c35c8a0501e203b41ad81cf023600643408059001a4da441786910082000c1ab829f03863d2a006c001001e1362003c0130002001c00680c3140a0112006c0070002195419284ed00160054009805d001a199c3348011012e021c3a2804506b2121c00780e5009100460058001064a13b400a80ef049608640e2800f07fa10b42bc857b01b6194a006c00b00020c94276801500320034005801901de00241c78001064a13b400a811700261994007842d01b6019c271922102d6007c269817c800f000419284ed0016002427a933d0722138c00c80c921a6488401980af0756001a006c0910ce9002e008801d01de03c404e80090016038c035800d04960004048800f021e0e6433780130186077409b4011803a03bc078809d0012002c071806b001a092c0008091001e043c1cc866f272a4dcc009883700420b1c18980c3048207744c682631019003600e80ef0012002c078809d272a4dcc0718013000201740068011002e006c1c98021077249d408b886b068e419435384150045006e008801d01de002400588c706be0174266811b0012002c00880170036000419284ed06c2007407780f1013a4e5483286a7015a384a00dc011002e00241898001003a03bc078809d0016) (ReplayFast.packedGroup 2 0x402e800b00060abc002810f071e199c06184d88007002c000800700060024216808701de036c32740038006001c28c4009801202ec00180070016000419284ed002a0174007864f001a46ac055839711450036000800f000e128a004c003000e00042568519001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29795 : (runProg 6 (evenMask 217) (s29795,get4 s29795 0) p29795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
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
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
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
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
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
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h62 h63 h64 h72 h78 h80 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s29795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R Z7758 u64 64),(R u1 Z3 1)⟩,⟨Z969,(R (R Z5371 u62 62) u126 126),Z969,Z969⟩,⟨Z1770,Z6412,Z1770,Z1770⟩,⟨Z2670,Z7328,Z2670,Z2670⟩⟩,⟨⟨(R Z167 u8 8),Z4431,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1187,(R Z5543 u103 103),Z1187,Z1187⟩,⟨(R Z1974 u104 104),Z6668,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4703 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1404,(R Z5718 u106 106),Z1404,Z1404⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6840 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3432,(R Z7532 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z599,(R (R Z5052 u62 62) u126 126),Z599,Z599⟩,⟨Z1500,(R Z6004 u44 44),Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z7119,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,(R (R (R Z7670 u24 24) u44 44) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,(R (R Z7797 u44 44) u104 104),(R u65 Z32 65)⟩,⟨Z1003,(R (R Z5410 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1822,(R (R Z6484 u24 24) u88 88),Z1822,Z1822⟩,⟨Z2750,Z7349,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4506 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,(R (R Z6767 u24 24) u88 88),Z2035,Z2035⟩,⟨Z3045,(R (R Z7453 u80 80) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z518,Z4941,Z518,Z518⟩,⟨Z1421,(R (R Z5748 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u109 Z2316 109),(R Z6858 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,(R (R Z7576 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z5233 u62 62) u126 126),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1565 29),(R Z6100 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z7179,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3737,Z7688,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4247 u62 62) u126 126),(R Z7821 u44 44),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R (R Z5462 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1858,(R Z6544 u44 44),Z1858,Z1858⟩,⟨(R u63 Z2796 63),(R Z7377 u44 44),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4558 u103 103),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1337,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1337,Z1337⟩,⟨(R Z2133 u106 106),(R Z6787 u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7473 u44 44) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z548,Z4979,Z548,Z548⟩,⟨Z1444,(R Z5790 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2383 45),(R Z6877 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z784,Z5262,Z784,Z784⟩,⟨(R (R Z1631 u24 24) u64 64),Z6244,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2575,(R (R Z7229 u24 24) u88 88),Z2575,Z2575⟩,⟨Z3800,(R Z7710 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4348,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5515,Z1128,Z1128⟩,⟨Z1936,(R (R Z6604 u44 44) u104 104),Z1936,Z1936⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7405 u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z343,(R (R Z4624 u103 103) u106 106),Z343,Z343⟩,⟨Z1369,(R Z5673 u106 106),Z1369,Z1369⟩,⟨Z2220,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2220,Z2220⟩,⟨Z3335,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z567,(R (R Z5010 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1471 29),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2459 u64 64),(R Z7030 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3637,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z924,(R (R Z5308 u62 62) u126 126),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6320 u80 80) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z7284,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3881,Z7739,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4099,(R (R Z7769 u44 44) u104 104),(R u65 Z20 65)⟩,⟨Z983,Z5378,Z983,Z983⟩,⟨Z1789,Z6436,Z1789,Z1789⟩,⟨(R Z2678 u124 124),(R (R (R Z7335 u24 24) u88 88) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4443 u106 106),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1193,(R (R Z5549 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1983,(R Z6708 u64 64),Z1983,Z1983⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7437 u44 44) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z479,(R (R Z4716 u62 62) u126 126),Z479,Z479⟩,⟨Z1409,(R (R Z5723 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2293 u124 124),Z6845,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3463,(R Z7549 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z606,(R Z5200 u103 103),Z606,Z606⟩,⟨(R u93 Z1527 93),Z6020,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),(R Z7127 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3707,(R (R Z7674 u24 24) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R (R Z7801 u44 44) u104 104),(R u1 Z38 1)⟩,⟨(R Z1014 u24 24),(R Z5424 u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1830,Z6500,Z1830,Z1830⟩,⟨Z2764,(R Z7354 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z247,Z4520,Z247,Z247⟩,⟨Z1304,Z5589,Z1304,Z1304⟩,⟨Z2042,(R Z6771 u104 104),Z2042,Z2042⟩,⟨(R Z3049 u124 124),(R Z7457 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z531,Z4954,Z531,Z531⟩,⟨Z1425,Z5757,Z1425,Z1425⟩,⟨(R u109 Z2322 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3533,Z7592,Z3533,Z3533⟩⟩,⟨⟨Z724,(R Z5240 u106 106),Z724,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6156,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2531 49),(R (R (R Z7190 u24 24) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3758,(R Z7696 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4272,(R Z7830 u44 44),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z5471 u62 62) u126 126),Z1042,Z1042⟩,⟨(R Z1865 u104 104),Z6560,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7387 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4582 u62 62) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1348,Z5653,Z1348,Z1348⟩,⟨(R Z2159 u44 44),(R (R Z6794 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7480 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,Z4985,Z555,Z555⟩,⟨Z1451,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2393 45),(R Z6941 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3596,(R (R Z7639 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5275 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6272,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R Z7234 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3829,(R Z7715 u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4372,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R Z5524 u103 103),Z1141,Z1141⟩,⟨Z1945,(R Z6616 u104 104),Z1945,Z1945⟩,⟨Z2871,(R (R (R Z7411 u24 24) u80 80) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R Z4644 u62 62) u103 103) u126 126),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1382,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1382,Z1382⟩,⟨Z2225,(R (R Z6825 u24 24) u88 88),Z2225,Z2225⟩,⟨Z3353,(R (R Z7508 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z573,(R Z5022 u106 106),Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5858 u62 62) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2473,(R Z7073 u80 80),Z2473,Z2473⟩,⟨Z3644,(R (R Z7656 u24 24) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z931,(R Z5332 u103 103),Z931,Z931⟩,⟨Z1729,(R Z6333 u80 80),Z1729,Z1729⟩,⟨(R u113 Z2617 113),(R Z7298 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3885,(R Z7743 u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4114 u62 62) u126 126),(R Z7774 u104 104),(R u65 Z24 65)⟩,⟨Z988,(R (R Z5388 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1812 u103 103),(R (R Z6452 u24 24) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7340 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,(R (R Z4463 u62 62) u126 126),Z183,Z183⟩,⟨(R Z1197 u88 88),(R (R Z5557 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1996,Z6753,Z1996,Z1996⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7441 u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z491 78),Z4926,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1413,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R Z6849 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3488,(R Z7565 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z613 u80 80),Z5218,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6044 u80 80),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2518 113),(R Z7148 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3713,(R (R Z7679 u24 24) u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4227 u106 106),(R Z7806 u104 104),(R u1 Z43 1)⟩,⟨Z1024,Z5433,Z1024,Z1024⟩,⟨(R Z1842 u44 44),Z6520,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2781 u126 126),Z7360,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4530,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1322,(R Z5609 u103 103),Z1322,Z1322⟩,⟨(R Z2053 u8 8),Z6776,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u60 Z3056 60),(R (R Z7463 u80 80) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z539,Z4967,Z539,Z539⟩,⟨(R u60 Z1429 60),(R Z5764 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,(R Z6866 u44 44),Z2329,Z2329⟩,⟨Z3564,(R Z7609 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z748,Z5249,Z748,Z748⟩,⟨(R u93 Z1590 93),Z6192,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R (R Z7195 u44 44) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3762,Z7701,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4292,(R Z7841 u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R Z5490 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),(R Z6573 u44 44),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7393,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4592 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1354,Z5657,Z1354,Z1354⟩,⟨Z2203,Z6803,Z2203,Z2203⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7487 u64 64) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z559,Z4991,Z559,Z559⟩,⟨(R Z1461 u124 124),(R (R Z5819 u103 103) u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2397 45),(R (R Z6973 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3616,(R (R Z7643 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6296 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z7248,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3859,(R Z7722 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4400,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z5532,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1957,(R Z6632 u44 44),Z1957,Z1957⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7425 u24 24) u80 80) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4659 u106 106),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1388,(R (R Z5700 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2238,Z6829,Z2238,Z2238⟩,⟨Z3373,Z7512,Z3373,Z3373⟩⟩,⟨⟨Z582,(R Z5030 u103 103),Z582,Z582⟩,⟨(R u93 Z1488 93),(R (R Z5984 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7083 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3652,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3652,Z3652⟩⟩,⟨⟨Z936,Z5342,Z936,Z936⟩,⟨Z1737,(R (R Z6345 u64 64) u80 80),Z1737,Z1737⟩,⟨(R u60 Z2646 60),(R (R Z7306 u64 64) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z4058,(R Z7748 u44 44),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4198,Z7782,(R u65 Z28 65)⟩,⟨Z993,Z5403,Z993,Z993⟩,⟨(R Z1817 u103 103),(R (R (R Z6468 u24 24) u44 44) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z7344,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z187,Z4490,Z187,Z187⟩,⟨Z1254,(R Z5566 u106 106),Z1254,Z1254⟩,⟨Z2003,(R Z6757 u44 44),Z2003,Z2003⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7446 u44 44) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u78 Z502 78),Z4933,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1417 60),Z5739,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6854,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3496,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5227 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),Z6080,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R Z7162 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3721,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R Z7813 u104 104),(R u65 Z63 65)⟩,⟨Z1031,(R Z5446 u103 103),Z1031,Z1031⟩,⟨Z1848,Z6533,Z1848,Z1848⟩,⟨(R Z2785 u126 126),Z7366,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4546 u62 62) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1331,(R Z5618 u106 106),Z1331,Z1331⟩,⟨(R u45 Z2089 45),(R Z6783 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7467 u64 64) u80 80) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z544,(R Z4971 u103 103),Z544,Z544⟩,⟨(R u60 Z1433 60),(R (R Z5777 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),Z6872,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3572,(R (R Z7617 u44 44) u64 64),Z3572,Z3572⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5256 u62 62) u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1606,Z6216,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3774,(R Z7706 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4322,(R Z7852 u64 64),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z5501 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z6588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2843,(R Z7400 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z331 72),Z4608,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6813,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7496,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z563,Z5003,Z563,Z563⟩,⟨(R Z1465 u124 124),(R (R (R Z5830 u62 62) u103 103) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2421 109),Z6989,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3620,(R (R Z7647 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z906,(R (R (R Z5296 u62 62) u106 106) u126 126),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6309 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7267 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3866,(R Z7734 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4424,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1167,Z5536,Z1167,Z1167⟩,⟨Z1969,(R Z6648 u44 44),Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4686 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5712,Z1394,Z1394⟩,⟨Z2273,Z6833,Z2273,Z2273⟩,⟨Z3417,Z7522,Z3417,Z3417⟩⟩,⟨⟨(R Z591 u44 44),Z5043,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1493 93),Z5993,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3674,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3674,Z3674⟩⟩,⟨⟨Z960,Z5357,Z960,Z960⟩,⟨Z1761,Z6388,Z1761,Z1761⟩,⟨Z2661,Z7316,Z2661,Z2661⟩,⟨Z4070,(R (R Z7753 u44 44) u64 64),Z4070,Z4070⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4092 u103 103),Z7760,(R u1 Z8 1)⟩,⟨Z970,Z5373,Z970,Z970⟩,⟨Z1772,Z6416,Z1772,Z1772⟩,⟨Z2673,(R (R Z7332 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u72 Z172 72),Z4434,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1190,(R Z5544 u106 106),Z1190,Z1190⟩,⟨Z1975,Z6680,Z1975,Z1975⟩,⟨Z2942,(R Z7434 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4704 u62 62) u126 126),Z459,Z459⟩,⟨Z1406,Z5719,Z1406,Z1406⟩,⟨(R Z2290 u106 106),(R Z6841 u44 44),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3434,Z7533,Z3434,Z3434⟩⟩,⟨⟨Z600,Z5196,Z600,Z600⟩,⟨(R u29 Z1501 29),Z6008,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z7120 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3689,(R (R (R Z7671 u24 24) u44 44) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,(R (R Z7798 u44 44) u104 104),(R u65 Z34 65)⟩,⟨Z1004,(R (R Z5413 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1824,(R (R Z6488 u24 24) u88 88),Z1824,Z1824⟩,⟨Z2753,Z7350,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4507 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2036,Z6768,Z2036,Z2036⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7454 u44 44) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4947,Z519,Z519⟩,⟨(R u60 Z1422 60),(R Z5753 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2318 109),(R Z6859 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3506,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5236,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6124 u24 24) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2528 49),Z7183,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3739,(R Z7689 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4248 u62 62) u126 126),(R Z7824 u44 44),(R u65 Z68 65)⟩,⟨Z1039,(R Z5465 u103 103),Z1039,Z1039⟩,⟨Z1859,Z6548,Z1859,Z1859⟩,⟨(R u63 Z2807 63),(R Z7379 u44 44),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4560 u103 103),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1341,(R (R Z5641 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2156,(R Z6788 u80 80),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7474 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z550,Z4980,Z550,Z550⟩,⟨Z1445,(R Z5792 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2384 45),Z6879,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3591,(R (R (R Z7636 u24 24) u44 44) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z787,Z5264,Z787,Z787⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z6248 u24 24) u88 88),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3813,(R (R Z7711 u64 64) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4362 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z5519 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1937,(R Z6608 u104 104),Z1937,Z1937⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7408 u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4628 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,(R (R Z5678 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2222,(R (R (R Z6822 u24 24) u44 44) u88 88),Z2222,Z2222⟩,⟨Z3339,(R (R (R Z7505 u24 24) u44 44) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z568,(R Z5013 u103 103),Z568,Z568⟩,⟨(R u29 Z1473 29),(R (R (R Z5848 u62 62) u106 106) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7052 u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3639,(R (R (R Z7653 u24 24) u44 44) u88 88),Z3639,Z3639⟩⟩,⟨⟨Z926,Z5317,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6321 u44 44) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7286 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3882,(R Z7740 u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R Z7770 u104 104),(R u65 Z21 65)⟩,⟨Z984,(R (R Z5380 u62 62) u126 126),Z984,Z984⟩,⟨Z1791,Z6440,Z1791,Z1791⟩,⟨(R Z2679 u124 124),(R (R (R Z7336 u24 24) u44 44) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4444 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1194,(R Z5551 u103 103),Z1194,Z1194⟩,⟨Z1984,(R Z6712 u64 64),Z1984,Z1984⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7438 u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z483,Z4921,Z483,Z483⟩,⟨Z1410,(R (R Z5725 u103 103) u106 106),Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),Z6846,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3465,(R (R Z7551 u44 44) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z607,Z5202,Z607,Z607⟩,⟨(R u93 Z1528 93),Z6024,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),(R Z7129 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R (R Z7675 u24 24) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u1 Z39 1)⟩,⟨Z1017,Z5425,Z1017,Z1017⟩,⟨Z1831,(R Z6504 u104 104),Z1831,Z1831⟩,⟨Z2772,Z7356,Z2772,Z2772⟩⟩,⟨⟨Z257,(R Z4524 u103 103),Z257,Z257⟩,⟨Z1307,(R (R Z5596 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2044,Z6773,Z2044,Z2044⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7460 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z533,Z4955,Z533,Z533⟩,⟨(R u60 Z1426 60),(R (R Z5759 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),(R Z6863 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3540,Z7603,Z3540,Z3540⟩⟩,⟨⟨Z729,Z5241,Z729,Z729⟩,⟨(R u93 Z1580 93),Z6180,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z7191 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3759,(R Z7697 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4274,(R (R Z7831 u44 44) u64 64),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5475,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u104 104),Z6564,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2835 u127 127),Z7388,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4583 u62 62) u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1349,Z5654,Z1349,Z1349⟩,⟨(R Z2160 u44 44),Z6797,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7482 u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,Z4986,Z556,Z556⟩,⟨Z1453,(R (R Z5805 u62 62) u126 126),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6945 u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3613,(R (R Z7640 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z6280,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),(R Z7240 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3830,(R Z7716 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4374,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R Z5525 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,(R Z6620 u104 104),Z1946,Z1946⟩,⟨Z2877,(R (R Z7422 u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4651 u106 106),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1383,Z5693,Z1383,Z1383⟩,⟨Z2235,(R (R Z6826 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3355,(R (R Z7509 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z576,Z5025,Z576,Z576⟩,⟨(R u93 Z1484 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7074 u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3645,(R (R Z7657 u24 24) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z932,Z5336,Z932,Z932⟩,⟨Z1733,(R Z6336 u80 80),Z1733,Z1733⟩,⟨Z2626,(R (R Z7300 u44 44) u80 80),Z2626,Z2626⟩,⟨Z3886,(R Z7745 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4115 u62 62) u126 126),(R (R Z7775 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z989,(R Z5393 u103 103),Z989,Z989⟩,⟨(R Z1813 u103 103),(R (R Z6456 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z4464 u62 62) u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1198 u88 88),(R (R Z5559 u103 103) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1998,Z6754,Z1998,Z1998⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7443 u64 64) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4928,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1414,(R Z5732 u106 106),Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6850,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3489,(R (R Z7567 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5220 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6052,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2519 113),(R Z7149 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3716,(R (R Z7680 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4228 u106 106),(R (R Z7807 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z1025,Z5434,Z1025,Z1025⟩,⟨(R Z1844 u44 44),Z6524,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2782 u126 126),(R Z7362 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z276 72),Z4532,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1323,Z5612,Z1323,Z1323⟩,⟨(R Z2055 u8 8),Z6777,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z3061 60),(R (R Z7464 u80 80) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z541,Z4968,Z541,Z541⟩,⟨Z1430,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1430,Z1430⟩,⟨(R u45 Z2330 45),(R (R Z6868 u44 44) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3566,(R Z7610 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z750,(R Z5250 u103 103),Z750,Z750⟩,⟨(R u93 Z1591 93),Z6196,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R Z7197 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3763,Z7702,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4306 u62 62) u126 126),(R Z7842 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z6576 u44 44),Z1871,Z1871⟩,⟨(R (R Z2839 u103 103) u127 127),Z7395,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4595 u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1355,(R (R Z5661 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2209,(R (R Z6806 u24 24) u88 88),Z2209,Z2209⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7488 u64 64) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z560,Z4992,Z560,Z560⟩,⟨(R Z1462 u124 124),(R (R (R (R Z5821 u62 62) u103 103) u106 106) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3617,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5288 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6300 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R Z7249 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3860,(R Z7731 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4414 u62 62) u126 126),Z141,Z141⟩,⟨(R Z1147 u88 88),Z5533,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R Z6636 u44 44),Z1960,Z1960⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R (R Z7426 u24 24) u80 80) u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R (R (R Z4666 u62 62) u106 106) u126 126),Z406,Z406⟩,⟨Z1390,(R (R Z5703 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2239,Z6830,Z2239,Z2239⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩,⟨⟨(R Z588 u44 44),(R Z5032 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1489 93),Z5988,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),Z7085,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3656,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3656,Z3656⟩⟩,⟨⟨Z941,(R (R Z5350 u62 62) u126 126),Z941,Z941⟩,⟨Z1750,(R (R Z6356 u24 24) u88 88),Z1750,Z1750⟩,⟨(R u60 Z2648 60),(R (R Z7308 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z4060,(R Z7749 u44 44),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4200,Z7784,(R u65 Z29 65)⟩,⟨Z997,Z5404,Z997,Z997⟩,⟨Z1818,(R (R Z6472 u24 24) u88 88),Z1818,Z1818⟩,⟨Z2734,(R Z7345 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z191,Z4491,Z191,Z191⟩,⟨(R u29 Z1255 29),(R Z5568 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2031,Z6759,Z2031,Z2031⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7447 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4935 u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1418,(R (R Z5741 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R Z6855 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3498,(R (R (R Z7571 u24 24) u44 44) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5228 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),Z6084,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),(R Z7166 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3722,(R (R Z7685 u24 24) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4234,(R (R Z7814 u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z1035,(R (R Z5452 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1852,Z6536,Z1852,Z1852⟩,⟨(R Z2786 u126 126),(R Z7371 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4547 u62 62) u126 126),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1333,Z5619,Z1333,Z1333⟩,⟨(R u109 Z2121 109),(R Z6784 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7468 u44 44) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z545,(R Z4972 u106 106),Z545,Z545⟩,⟨Z1440,Z5779,Z1440,Z1440⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6873 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3574,Z7618,Z3574,Z3574⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5259,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6220,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z7206,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3793,(R Z7707 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4324,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R (R Z5504 u62 62) u126 126),Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z6592,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2846,(R Z7401 u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4614 u62 62) u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1359,Z5667,Z1359,Z1359⟩,⟨(R Z2214 u44 44),(R (R Z6818 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3325,(R (R Z7501 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z564,(R Z5004 u103 103),Z564,Z564⟩,⟨(R u29 Z1468 29),(R Z5839 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R Z6991 u64 64),Z2435,Z2435⟩,⟨Z3632,(R (R Z7648 u24 24) u88 88),Z3632,Z3632⟩⟩,⟨⟨Z907,Z5299,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6312 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7269 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3868,Z7735,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4426,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1170 u24 24),Z5538,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1971 u104 104),Z6656,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2927 113),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4687 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5713,Z1395,Z1395⟩,⟨Z2275,Z6834,Z2275,Z2275⟩,⟨Z3422,(R Z7524 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z593,(R (R Z5045 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1495 93),Z5996,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3675,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z962,(R (R Z5361 u62 62) u126 126),Z962,Z962⟩,⟨(R Z1762 u106 106),Z6392,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,Z7317,Z2664,Z2664⟩,⟨Z4074,Z7754,Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4095 u106 106),(R Z7762 u64 64),(R u1 Z18 1)⟩,⟨Z979,(R Z5374 u103 103),Z979,Z979⟩,⟨Z1786,(R Z6424 u44 44),Z1786,Z1786⟩,⟨(R Z2675 u124 124),(R (R Z7333 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4438 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1191,Z5546,Z1191,Z1191⟩,⟨(R Z1976 u104 104),Z6696,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,(R Z7435 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z469,(R (R Z4714 u62 62) u126 126),Z469,Z469⟩,⟨Z1407,Z5720,Z1407,Z1407⟩,⟨(R (R Z2291 u106 106) u124 124),Z6842,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3437,Z7536,Z3437,Z3437⟩⟩,⟨⟨Z601,Z5197,Z601,Z601⟩,⟨(R u29 Z1502 29),Z6012,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R Z7121 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3690,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4210,(R (R Z7799 u44 44) u104 104),(R u1 Z36 1)⟩,⟨Z1005,Z5419,Z1005,Z1005⟩,⟨Z1825,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1825,Z1825⟩,⟨(R Z2755 u62 62),Z7351,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4508 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5587,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2038,Z6769,Z2038,Z2038⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7455 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z522,Z4948,Z522,Z522⟩,⟨(R u60 Z1423 60),(R Z5754 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),(R Z6860 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3512,Z7579,Z3512,Z3512⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5238,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1567 29),Z6136,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z7184,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3741,Z7691,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4266,(R (R Z7826 u44 44) u64 64),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),Z5468,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1860,Z6552,Z1860,Z1860⟩,⟨Z2817,(R Z7380 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z289 72),(R Z4563 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1344,(R (R Z5645 u62 62) u126 126),Z1344,Z1344⟩,⟨(R Z2157 u44 44),(R Z6789 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7476 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R Z4983 u103 103),Z551,Z551⟩,⟨Z1447,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1447,Z1447⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3593,(R (R Z7637 u24 24) u88 88),Z3593,Z3593⟩⟩,⟨⟨Z796,(R (R Z5266 u62 62) u126 126),Z796,Z796⟩,⟨Z1639,Z6252,Z1639,Z1639⟩,⟨(R u49 Z2577 49),(R (R Z7232 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3823,(R Z7712 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4363 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z5521,Z1139,Z1139⟩,⟨Z1940,(R Z6612 u104 104),Z1940,Z1940⟩,⟨Z2867,(R Z7409 u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z380 72),(R Z4636 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1380,(R Z5681 u103 103),Z1380,Z1380⟩,⟨Z2223,(R (R Z6823 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3351,(R (R Z7506 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z570,(R (R Z5019 u62 62) u126 126),Z570,Z570⟩,⟨(R u29 Z1475 29),Z5853,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7060 u104 104),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3641,(R (R Z7654 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z927,(R (R Z5325 u62 62) u126 126),Z927,Z927⟩,⟨Z1712,(R Z6328 u80 80),Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3883,(R (R Z7741 u44 44) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R Z7771 u104 104),(R u65 Z22 65)⟩,⟨Z985,(R Z5383 u106 106),Z985,Z985⟩,⟨Z1800,Z6444,Z1800,Z1800⟩,⟨(R Z2680 u124 124),(R (R Z7338 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u72 Z180 72),Z4448,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1195 u88 88),(R Z5552 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1987,Z6726,Z1987,Z1987⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7439 u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4923,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1411,(R Z5726 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R Z6847 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3467,Z7552,Z3467,Z3467⟩⟩,⟨⟨Z611,Z5204,Z611,Z611⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z6028 u64 64),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2516 113),Z7140,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4224 u103 103),(R Z7803 u104 104),(R u1 Z41 1)⟩,⟨Z1019,(R (R Z5429 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1834,Z6512,Z1834,Z1834⟩,⟨Z2773,Z7357,Z2773,Z2773⟩⟩,⟨⟨Z266,(R Z4527 u106 106),Z266,Z266⟩,⟨Z1316,Z5598,Z1316,Z1316⟩,⟨Z2051,Z6774,Z2051,Z2051⟩,⟨(R Z3051 u127 127),(R (R (R Z7461 u44 44) u80 80) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z534,(R (R Z4964 u62 62) u126 126),Z534,Z534⟩,⟨Z1427,(R Z5762 u103 103),Z1427,Z1427⟩,⟨(R u109 Z2325 109),(R Z6864 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3542,(R (R Z7605 u44 44) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z746,(R (R Z5245 u62 62) u126 126),Z746,Z746⟩,⟨(R u93 Z1581 93),Z6184,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z7193 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3760,(R Z7698 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4280,(R (R Z7832 u44 44) u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),(R Z6568 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2836 u103 103),Z7389,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z300,(R (R Z4584 u62 62) u126 126),Z300,Z300⟩,⟨Z1350,(R Z5655 u103 103),Z1350,Z1350⟩,⟨(R Z2162 u44 44),(R Z6799 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7484 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z557,Z4987,Z557,Z557⟩,⟨Z1456,(R (R Z5809 u62 62) u126 126),Z1456,Z1456⟩,⟨(R u45 Z2395 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,(R (R Z7641 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5283 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z6284,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R Z7241 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3854,Z7719,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z5526,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,(R Z6624 u104 104),Z1948,Z1948⟩,⟨(R Z2888 u88 88),(R (R (R Z7423 u24 24) u80 80) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z4652 u106 106),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1384,Z5694,Z1384,Z1384⟩,⟨Z2236,(R (R Z6827 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3357,(R (R Z7510 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z577,(R (R Z5027 u62 62) u126 126),Z577,Z577⟩,⟨(R u93 Z1485 93),Z5980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7078 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3649,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3649,Z3649⟩⟩,⟨⟨Z933,(R (R Z5338 u62 62) u126 126),Z933,Z933⟩,⟨Z1735,(R Z6340 u80 80),Z1735,Z1735⟩,⟨Z2628,(R Z7302 u80 80),Z2628,Z2628⟩,⟨Z4054,(R Z7746 u104 104),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4116 u62 62) u126 126),(R Z7776 u44 44),(R u65 Z26 65)⟩,⟨Z991,(R (R (R Z5395 u62 62) u103 103) u126 126),Z991,Z991⟩,⟨(R Z1814 u103 103),(R (R Z6460 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4476,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1199 u88 88),(R Z5560 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1999,Z6755,Z1999,Z1999⟩,⟨Z2999,(R Z7444 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z497 78),(R Z4929 u103 103),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1415,(R Z5734 u106 106),Z1415,Z1415⟩,⟨(R u45 Z2305 45),Z6851,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3493,(R (R Z7568 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z616 u80 80),Z5223,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,(R (R Z6056 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z7152 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3718,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4230,(R Z7809 u104 104),(R u1 Z45 1)⟩,⟨Z1029,Z5437,Z1029,Z1029⟩,⟨Z1846,Z6528,Z1846,Z1846⟩,⟨Z2783,(R Z7363 u44 44),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z277 72),Z4534,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1327,Z5613,Z1327,Z1327⟩,⟨(R Z2056 u8 8),(R (R (R Z6781 u24 24) u80 80) u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z3067 60),(R (R Z7465 u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z542,Z4969,Z542,Z542⟩,⟨(R u60 Z1431 60),(R Z5770 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2331 45),Z6869,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3569,(R Z7612 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z767,Z5252,Z767,Z767⟩,⟨(R u93 Z1593 93),(R Z6204 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R Z7198 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3764,Z7703,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4308 u62 62) u126 126),(R Z7845 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5495,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),Z6580,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2840,(R Z7397 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z328 72),(R Z4596 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1356,Z5663,Z1356,Z1356⟩,⟨(R Z2210 u44 44),Z6809,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7489 u24 24) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z561,(R (R Z5000 u62 62) u126 126),Z561,Z561⟩,⟨(R Z1463 u124 124),(R Z5824 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2409 109),(R (R Z6977 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3618,(R (R (R Z7645 u24 24) u44 44) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z883,(R (R (R Z5290 u62 62) u103 103) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z7252,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3861,(R Z7732 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4415 u62 62) u126 126),Z161,Z161⟩,⟨Z1148,(R Z5534 u103 103),Z1148,Z1148⟩,⟨Z1967,(R Z6640 u44 44),Z1967,Z1967⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,Z5708,Z1391,Z1391⟩,⟨Z2240,(R Z6831 u104 104),Z2240,Z2240⟩,⟨Z3386,(R Z7515 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5034 u62 62) u103 103) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1490 93),Z5989,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2495 49),Z7086,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3671,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3671,Z3671⟩⟩,⟨⟨Z958,Z5352,Z958,Z958⟩,⟨(R Z1759 u106 106),Z6360,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2651,Z7310,Z2651,Z2651⟩,⟨Z4066,(R Z7751 u44 44),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4202,(R Z7786 u64 64),(R u65 Z30 65)⟩,⟨Z998,(R (R Z5406 u62 62) u126 126),Z998,Z998⟩,⟨Z1819,(R (R Z6476 u24 24) u88 88),Z1819,Z1819⟩,⟨Z2738,(R Z7346 u44 44),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z221 65),Z4492,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z6760,Z2032,Z2032⟩,⟨(R u60 Z3009 60),(R Z7448 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,Z4939,Z512,Z512⟩,⟨Z1419,Z5743,Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R (R Z6856 u44 44) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,(R (R Z7572 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z714 78),Z5229,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6092,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2525 49),(R (R Z7176 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3733,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4245 u62 62) u126 126),(R (R Z7817 u64 64) u104 104),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),Z5454,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1853,(R Z6540 u104 104),Z1853,Z1853⟩,⟨Z2787,(R Z7372 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4548 u62 62) u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1335,(R (R Z5623 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z6785 u80 80) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7470 u44 44) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z546,Z4973,Z546,Z546⟩,⟨Z1441,(R (R Z5781 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6874,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3575,(R (R Z7633 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5260 u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1629 u64 64),Z6224,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3794,(R Z7708 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u24 24),Z5509,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1924,Z6596,Z1924,Z1924⟩,⟨Z2852,(R Z7402 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4615 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1360,Z5668,Z1360,Z1360⟩,⟨Z2217,(R (R Z6819 u24 24) u88 88),Z2217,Z2217⟩,⟨Z3328,(R (R Z7502 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u29 Z1469 29),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7000 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3633,(R (R Z7650 u24 24) u88 88),Z3633,Z3633⟩⟩,⟨⟨Z920,(R (R Z5301 u62 62) u126 126),Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6313 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7273 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3875,Z7736,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z165,Z4428,Z165,Z165⟩,⟨(R Z1172 u24 24),(R (R Z5540 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1972 u104 104),Z6660,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2928 113),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4688 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R (R Z5715 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2277,Z6835,Z2277,Z2277⟩,⟨Z3424,Z7525,Z3424,Z3424⟩⟩,⟨⟨Z594,Z5047,Z594,Z594⟩,⟨(R u93 Z1497 93),(R Z6000 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3677,(R (R (R Z7667 u24 24) u44 44) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z967,Z5367,Z967,Z967⟩,⟨(R Z1763 u106 106),(R (R Z6404 u24 24) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R (R Z7320 u24 24) u88 88),Z2666,Z2666⟩,⟨Z4078,Z7756,Z4078,Z4078⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R Z7767 u64 64),(R u65 Z19 65)⟩,⟨Z980,Z5377,Z980,Z980⟩,⟨Z1788,Z6432,Z1788,Z1788⟩,⟨(R Z2676 u124 124),(R (R Z7334 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4440 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1192,Z5547,Z1192,Z1192⟩,⟨Z1978,Z6704,Z1978,Z1978⟩,⟨(R u60 Z2962 60),(R (R Z7436 u80 80) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z475,(R (R Z4715 u62 62) u126 126),Z475,Z475⟩,⟨Z1408,Z5721,Z1408,Z1408⟩,⟨(R (R Z2292 u106 106) u124 124),Z6843,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3460,(R Z7546 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z605,Z5198,Z605,Z605⟩,⟨(R u29 Z1505 29),Z6016,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),Z7124,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3691,(R (R Z7673 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4212,(R (R Z7800 u44 44) u104 104),(R u1 Z37 1)⟩,⟨Z1009,(R Z5423 u103 103),Z1009,Z1009⟩,⟨Z1828,Z6496,Z1828,Z1828⟩,⟨Z2763,Z7353,Z2763,Z2763⟩⟩,⟨⟨(R Z244 u77 77),Z4516,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1299 93),Z5588,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z6770,Z2041,Z2041⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7456 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z530,(R (R Z4950 u62 62) u126 126),Z530,Z530⟩,⟨Z1424,Z5756,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z6861 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3528,(R Z7580 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5239 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6140 u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),Z7185,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3756,Z7694,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4268,(R Z7828 u44 44),(R u65 Z70 65)⟩,⟨(R Z1041 u88 88),Z5469,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1864,Z6556,Z1864,Z1864⟩,⟨Z2820,(R Z7381 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R u78 Z290 78),Z4568,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1347,(R (R Z5648 u62 62) u126 126),Z1347,Z1347⟩,⟨(R Z2158 u44 44),(R (R Z6792 u64 64) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7478 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z554,(R Z4984 u106 106),Z554,Z554⟩,⟨Z1450,(R Z5796 u106 106),Z1450,Z1450⟩,⟨(R u45 Z2386 45),(R Z6935 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3594,(R (R Z7638 u24 24) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5269 u103 103),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1645,Z6256,Z1645,Z1645⟩,⟨(R u49 Z2578 49),(R (R Z7233 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3826,(R Z7714 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4364 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5523,Z1140,Z1140⟩,⟨Z1943,(R Z6613 u104 104),Z1943,Z1943⟩,⟨Z2868,(R (R Z7410 u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R Z4643 u62 62) u103 103) u126 126),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1381,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1381,Z1381⟩,⟨Z2224,(R (R Z6824 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3352,(R (R Z7507 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z571,(R Z5021 u103 103),Z571,Z571⟩,⟨(R u29 Z1477 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,(R (R (R Z7070 u24 24) u80 80) u88 88),Z2467,Z2467⟩,⟨Z3642,(R (R Z7655 u24 24) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z930,Z5330,Z930,Z930⟩,⟨Z1723,(R Z6332 u80 80),Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R Z7296 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3884,(R Z7742 u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R Z7773 u104 104),(R u65 Z23 65)⟩,⟨Z986,Z5386,Z986,Z986⟩,⟨Z1811,(R Z6448 u64 64),Z1811,Z1811⟩,⟨(R u49 Z2682 49),(R (R Z7339 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z181,(R (R Z4462 u62 62) u126 126),Z181,Z181⟩,⟨(R Z1196 u88 88),Z5553,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1989,(R (R Z6752 u24 24) u88 88),Z1989,Z1989⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7440 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z488,Z4924,Z488,Z488⟩,⟨Z1412,(R Z5728 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z6848 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3472,(R Z7556 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5206 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6036,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z7147 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3712,(R (R Z7678 u24 24) u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4226 u106 106),(R Z7805 u104 104),(R u1 Z42 1)⟩,⟨Z1023,Z5431,Z1023,Z1023⟩,⟨Z1837,Z6516,Z1837,Z1837⟩,⟨Z2776,Z7359,Z2776,Z2776⟩⟩,⟨⟨(R Z270 u8 8),(R Z4528 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,(R (R Z5606 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2052 u8 8),Z6775,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u60 Z3054 60),(R (R Z7462 u80 80) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z536,Z4966,Z536,Z536⟩,⟨(R u60 Z1428 60),(R Z5763 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6865 u44 44),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3563,(R Z7607 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z747,Z5247,Z747,Z747⟩,⟨(R u93 Z1582 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R (R Z7194 u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3761,Z7699,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4284 u103 103),(R Z7839 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),(R Z6572 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7391 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z320,(R Z4590 u103 103),Z320,Z320⟩,⟨Z1353,(R Z5656 u106 106),Z1353,Z1353⟩,⟨Z2189,Z6801,Z2189,Z2189⟩,⟨Z3310,(R (R Z7485 u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z558,(R (R Z4989 u62 62) u126 126),Z558,Z558⟩,⟨Z1460,(R (R Z5812 u62 62) u126 126),Z1460,Z1460⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6972 u24 24) u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3615,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5285 u103 103) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6288,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7243,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3858,Z7720,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4382,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R (R Z5530 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1956,(R (R Z6628 u64 64) u104 104),Z1956,Z1956⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7424 u24 24) u80 80) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z4655 u106 106),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1385,(R (R Z5696 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2237,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2237,Z2237⟩,⟨Z3359,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z579,(R (R Z5029 u103 103) u106 106),Z579,Z579⟩,⟨(R u93 Z1486 93),(R (R Z5981 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7081 u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3651,(R (R (R (R Z7660 u24 24) u44 44) u88 88) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z934,Z5341,Z934,Z934⟩,⟨Z1736,(R Z6344 u80 80),Z1736,Z1736⟩,⟨(R u60 Z2645 60),(R Z7303 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z4056,(R (R Z7747 u64 64) u104 104),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4190,(R Z7780 u44 44),(R u65 Z27 65)⟩,⟨Z992,(R (R (R Z5401 u62 62) u106 106) u126 126),Z992,Z992⟩,⟨Z1815,(R (R (R Z6464 u24 24) u88 88) u104 104),Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z7343,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4488 u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1200,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1200,Z1200⟩,⟨Z2001,(R Z6756 u104 104),Z2001,Z2001⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7445 u80 80) u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z499,(R Z4930 u106 106),Z499,Z499⟩,⟨Z1416,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2306 45),Z6853,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3495,(R (R Z7569 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z617 u80 80),Z5224,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),Z6060,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z7155 u44 44),Z2522,Z2522⟩,⟨Z3719,(R (R Z7683 u24 24) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,(R (R Z7811 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z5441 u62 62) u126 126),Z1030,Z1030⟩,⟨Z1847,(R Z6532 u64 64),Z1847,Z1847⟩,⟨(R Z2784 u126 126),Z7365,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z281 78),Z4540,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1329,(R (R Z5615 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R Z6782 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7466 u80 80) u104 104),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z543,Z4970,Z543,Z543⟩,⟨(R u60 Z1432 60),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z6871,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3570,(R Z7616 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5254,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1604 u127 127),Z6212,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2554 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3773,(R (R Z7705 u44 44) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4320,(R Z7851 u64 64),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z5497 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z6584,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2841,(R (R (R Z7399 u24 24) u80 80) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z329 72),Z4600,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1357,(R Z5664 u103 103),Z1357,Z1357⟩,⟨(R Z2211 u44 44),(R Z6811 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7494 u44 44),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z562,Z5002,Z562,Z562⟩,⟨(R Z1464 u124 124),(R (R (R Z5826 u62 62) u103 103) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2412 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3619,(R (R Z7646 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z894,(R Z5294 u106 106),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6308 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7257 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3864,(R Z7733 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4422,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1161,(R Z5535 u106 106),Z1161,Z1161⟩,⟨Z1968,(R Z6644 u44 44),Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z5709 u103 103),Z1393,Z1393⟩,⟨Z2241,(R Z6832 u44 44),Z2241,Z2241⟩,⟨Z3413,Z7519,Z3413,Z3413⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5040 u62 62) u106 106) u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1492 93),Z5992,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R (R Z7107 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z959,Z5353,Z959,Z959⟩,⟨(R Z1760 u106 106),Z6384,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,Z7311,Z2660,Z2660⟩,⟨Z4068,(R Z7752 u44 44),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4204,(R Z7796 u64 64),(R u65 Z31 65)⟩,⟨Z999,Z5408,Z999,Z999⟩,⟨Z1821,(R (R Z6480 u24 24) u88 88),Z1821,Z1821⟩,⟨Z2744,Z7348,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z226 65),Z4494,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5573,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z6766,Z2033,Z2033⟩,⟨(R u63 Z3018 63),(R (R Z7452 u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z517,Z4940,Z517,Z517⟩,⟨(R u60 Z1420 60),(R (R Z5745 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R Z6857 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3503,(R (R Z7575 u24 24) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5231,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1564 29),Z6096,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z7177,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3735,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4246 u62 62) u126 126),(R Z7820 u44 44),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),Z5458,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1854,(R Z6541 u44 44),Z1854,Z1854⟩,⟨(R u63 Z2795 63),(R Z7375 u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u72 Z286 72),Z4556,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1336,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R (R Z6786 u44 44) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7471 u44 44) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4977 u62 62) u126 126),Z547,Z547⟩,⟨Z1442,(R (R Z5784 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2382,Z6875,Z2382,Z2382⟩,⟨Z3578,(R (R Z7634 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z783,(R Z5261 u106 106),Z783,Z783⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6236 u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7228 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3799,(R Z7709 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4346,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),Z5510,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1925,(R Z6600 u64 64),Z1925,Z1925⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7404 u44 44) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z340,(R (R Z4616 u62 62) u126 126),Z340,Z340⟩,⟨Z1368,(R (R Z5670 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2219,(R (R Z6820 u24 24) u88 88),Z2219,Z2219⟩,⟨Z3333,(R (R Z7503 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z566,Z5008,Z566,Z566⟩,⟨(R u29 Z1470 29),(R Z5843 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z7004,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3635,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z923,(R (R Z5305 u62 62) u126 126),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6316 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z7280,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3880,Z7738,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4430,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1186,Z5542,Z1186,Z1186⟩,⟨(R Z1973 u104 104),Z6664,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2933 113),(R (R (R Z7432 u24 24) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4702 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5717 u103 103),Z1401,Z1401⟩,⟨Z2286,Z6839,Z2286,Z2286⟩,⟨Z3427,Z7526,Z3427,Z3427⟩⟩,⟨⟨Z595,(R (R Z5049 u62 62) u126 126),Z595,Z595⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6001 u44 44),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3680,(R (R (R Z7668 u24 24) u44 44) u88 88),Z3680,Z3680⟩⟩,⟨⟨Z968,Z5369,Z968,Z968⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨Z2667,Z7323,Z2667,Z2667⟩,⟨Z4080,Z7757,Z4080,Z4080⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29795 ok29795)
