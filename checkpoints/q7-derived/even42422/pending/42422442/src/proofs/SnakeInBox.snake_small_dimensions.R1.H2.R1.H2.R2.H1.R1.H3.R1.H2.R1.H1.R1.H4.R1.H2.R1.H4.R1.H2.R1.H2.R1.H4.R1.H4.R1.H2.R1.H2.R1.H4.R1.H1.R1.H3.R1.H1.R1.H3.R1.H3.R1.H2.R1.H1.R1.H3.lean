import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s21586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017068535447624) (lf 57349) (lf 57349)) (node (lf 11068532865973856059404) (lf 8707908120375079010326) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 123159866687688) (lf 210014640652382)) (node (node (lf 9740205138888510980100) (lf 138552827412566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1107989974220161190) (lf 1843417) (lf 3227973)) (node (node (lf 14161207443) (lf 138004279984232) (lf 14161207443) (lf 14161207443)) (lf 1026932878448541828) (lf 132506789388457) (lf 3383707)) (node (node (lf 1835164) (lf 118759068073992) (lf 1835164) (lf 1835164)) (lf 990904631520952460) (lf 62129856913489) (lf 1376272))) (node (node (node (lf 1335443) (lf 138550008840236) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1062946280223637542) (lf 1433647) (lf 1433647)) (lf 1827019) (lf 3449251)) (node (node (lf 7453250302387237781643) (lf 1130533257969762312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1548443) (lf 1876069) (lf 3391829)) (node (node (lf 5838725143) (lf 138001997496390) (lf 5838725143) (lf 5838725143)) (lf 44535120453701) (lf 15772246187) (lf 85767544659996)) (node (node (lf 99517413499013) (lf 1071975467697684488) (lf 99517413499013) (lf 99517413499013)) (lf 53331750395977) (lf 1085498367919587504) (lf 15033171984))) (node (node (node (lf 10000375941) (lf 1474644) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715618958) (lf 135254427172982) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8389369933) (lf 3375389)) (node (node (lf 774704907278172292) (lf 1130485979774369812) (lf 774704907278172292) (lf 774704907278172292)) (lf 12685058205) (lf 15906676901) (lf 3514795)) (node (node (lf 172041) (lf 138004280311912) (lf 172041) (lf 172041)) (lf 119310502125705) (lf 130307900154029) (lf 11543273516)) (node (node (lf 8486322024707362447522) (lf 972886380558991372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 16309182611) (lf 138554908754100) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 13422461000) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1062968272603676742) (lf 16308953267) (lf 16308953267)) (lf 1843423) (lf 3326245)) (node (node (lf 11745222791) (lf 137999715794980) (lf 11745222791) (lf 11745222791)) (lf 1614019) (lf 15638257863) (lf 3482023)) (node (node (lf 14832345229) (lf 630578719991365640) (lf 14832345229) (lf 14832345229)) (lf 1663115) (lf 9298240007367613317292) (lf 14362001443)) (node (node (lf 8560081976655523119240) (lf 738671708118220820) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122610110881991) (lf 7986913385) (lf 900815594260594734)))) (node (node (node (node (lf 1106053) (lf 1135019267558703180) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 118759068303396) (lf 95119232770189) (lf 95119232770189)) (lf 15034163400) (lf 1720439936224313406)) (node (node (lf 109960357789828) (lf 1130480481410842632) (lf 109960357789828) (lf 109960357789828)) (lf 9076653868811560468630) (lf 1990885) (lf 3211591)) (node (node (lf 5704425477) (lf 138005219508342) (lf 5704425477) (lf 5704425477)) (lf 98531217821732469624815622) (lf 1080992019110461608) (lf 3506559)) (node (node (lf 1368227) (lf 882780299124572168) (lf 1368227) (lf 1368227)) (lf 16040681671) (lf 1657386792662138960) (lf 100067101212688))) (node (node (node (lf 1409359877) (lf 963870387493060654) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 891820490170613828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 2056403) (lf 3211529)) (node (node (lf 24740957921293) (lf 1130484879725854732) (lf 24740957921293) (lf 24740957921293)) (lf 2056383) (lf 7047258149) (lf 3408215)) (node (node (lf 100615985488007) (lf 1130533262130511942) (lf 100615985488007) (lf 100615985488007)) (lf 44535120453641) (lf 62129722712141) (lf 10603749406)) (node (node (lf 1368103) (lf 792711609138135052) (lf 1368103) (lf 1368103)) (lf 53331750395921) (lf 16443662547) (lf 86871887822876))) (node (node (node (lf 13221666949) (lf 16912908412) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849705) (lf 8560181070686570725444) (lf 132503030849705) (lf 132503030849705)) (lf 16980386013) (lf 3490077)) (node (node (lf 918828892453707908) (lf 1130533258775068692) (lf 918828892453707908) (lf 918828892453707908)) (lf 16980091037) (lf 1892455) (lf 3228003)) (node (node (lf 221195) (lf 1130533264412213352) (lf 221195) (lf 221195)) (lf 128106595131529) (lf 139104396091597) (lf 123158390014048)) (node (node (lf 97318121824421) (lf 9076861010750892507148) (lf 97318121824421) (lf 97318121824421)) (lf 12544200348022960848916) (lf 2023543) (lf 95668115193886))) (node (node (node (lf 11208302727) (lf 138551887888456) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 130856380121168) (lf 134702322573477) (lf 134702322573477)) (lf 1826975) (lf 3309863)) (node (node (lf 44531361898509) (lf 1130511269750145062) (lf 44531361898509) (lf 44531361898509)) (lf 1613893) (lf 16040911015) (lf 3424633)) (node (node (lf 10551960982613777399822) (lf 972858892499451912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 59928551710733) (lf 7449927727) (lf 15033172035)) (node (node (lf 1400875) (lf 1044916484390387732) (lf 1400875) (lf 1400875)) (lf 135804116164807) (lf 206716105818216) (lf 1491112)))) (node (node (node (node (lf 1597573) (lf 12081004588) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 1044925280483409956) (lf 130304007577741) (lf 130304007577741)) (lf 778315) (lf 2064608)) (node (node (lf 109962438189188) (lf 882780298318929928) (lf 109962438189188) (lf 109962438189188)) (lf 516139) (lf 1892547) (lf 3424585)) (node (node (lf 810733704834072708) (lf 138001863278660) (lf 810733704834072708) (lf 810733704834072708)) (lf 13490512007) (lf 1080992018976014504) (lf 548880)) (node (node (lf 10773348923200854310916) (lf 891787498379329544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16040648847) (lf 132507192107185) (lf 1474576))) (node (node (node (lf 4630618117) (lf 117659421818926) (lf 4630618117) (lf 4630618117)) (node (lf 131404458762415) (lf 118760544796742) (lf 131404458762415) (lf 131404458762415)) (lf 9224371956932425629850) (lf 3195149)) (node (node (lf 81000833945388945089052676) (lf 1130511268005314572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 2056363) (lf 7852564517) (lf 3391835)) (node (node (lf 819742003734659206) (lf 14496170011) (lf 819742003734659206) (lf 819742003734659206)) (lf 57729259970569) (lf 68726792429645) (lf 109964250382408)) (node (node (lf 96218610196615) (lf 738667310071709708) (lf 96218610196615) (lf 96218610196615)) (lf 62128917192721) (lf 16309182643) (lf 95667980976156))) (node (node (node (lf 1006706695) (lf 1491028) (lf 1006706695) (lf 1006706695)) (node (lf 131953275027628) (lf 1044953873959944260) (lf 131953275027628) (lf 131953275027628)) (lf 16980353181) (lf 3440927)) (node (node (lf 25839664226311) (lf 138000521674774) (lf 25839664226311) (lf 25839664226311)) (lf 516127) (lf 7986864231) (lf 3211625)) (node (node (lf 1269899) (lf 1130534364192292972) (lf 1269899) (lf 1269899)) (lf 1044945627757707400) (lf 139104127590573) (lf 13423108168)) (node (node (lf 128104984289447) (lf 96766553358350) (lf 128104984289447) (lf 128104984289447)) (lf 12544308438262509764628) (lf 135805995245751) (lf 112160789856286))) (node (node (node (lf 13355835527) (lf 131955086458956) (lf 13355835527) (lf 13355835527)) (node (lf 846776247694688404) (lf 1062977069904658536) (lf 846776247694688404) (lf 846776247694688404)) (lf 193520556818524) (lf 3359023)) (node (node (lf 10035389073414974177288) (lf 1130533259983028262) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 97926681115943859833552900) (lf 9076870068535266164902) (lf 3375485)) (node (node (lf 14966579343) (lf 972859992011096072) (lf 14966579343) (lf 14966579343)) (lf 59928551661581) (lf 132507192058031) (lf 16912769148)) (node (node (lf 11611234443) (lf 9076861015148939018260) (lf 11611234443) (lf 11611234443)) (lf 9076798002144061571270) (lf 2072701) (lf 13691584588)))) (node (node (node (node (lf 1597575) (lf 11543412780) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1107975676206120996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1810635) (lf 3162371)) (node (node (lf 11476770955) (lf 137997836746760) (lf 11476770955) (lf 11476770955)) (lf 11584834534455200006170) (lf 1925283) (lf 3457357)) (node (node (lf 98966516703364) (lf 1130533261996294212) (lf 98966516703364) (lf 98966516703364)) (lf 14430036103) (lf 15906726091) (lf 10469531676)) (node (node (lf 95119098552453) (lf 1044909887320621064) (lf 95119098552453) (lf 95119098552453)) (lf 130855441318030) (lf 16175177961) (lf 13422362640))) (node (node (node (lf 9463472261) (lf 1491124) (lf 9463472261) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 135251742343248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510321693) (lf 3457297)) (node (node (lf 95118293049477) (lf 1130533258238197772) (lf 95118293049477) (lf 95118293049477)) (lf 4094009373) (lf 15638241477) (lf 3375457)) (node (node (lf 963870386419851398) (lf 138004547862608) (lf 963870386419851398) (lf 963870386419851398)) (lf 119310502125765) (lf 132507057873101) (lf 13087604820)) (node (node (lf 127004935774343) (lf 118759068106764) (lf 127004935774343) (lf 127004935774343)) (lf 5839167571) (lf 139104664576181) (lf 112160655638556))) (node (node (node (lf 1543626759) (lf 16912924796) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 118760544010310) (lf 12282405043) (lf 12282405043)) (lf 778327) (lf 3195173)) (node (node (lf 10671480971) (lf 1130533258909286422) (lf 10671480971) (lf 10671480971)) (lf 565315) (lf 7986798631) (lf 3285391)) (node (node (lf 10478164998020038606860) (lf 1130537662861443182) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1663051) (lf 9298240007368016167084) (lf 13690830915)) (node (node (lf 128104447385737) (lf 1044953870336065550) (lf 128104447385737) (lf 128104447385737)) (lf 12617996332616565440534) (lf 135805928128694) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 16107044948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857884217955877012) (lf 1108019663248212084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843423) (lf 3350935)) (node (node (lf 1543675923) (lf 138001998282822) (lf 1543675923) (lf 1543675923)) (lf 1026932878649893058) (lf 132506789404873) (lf 3473789)) (node (node (lf 1294492) (lf 972868788104249352) (lf 1294492) (lf 1294492)) (lf 130306960629957) (lf 1080995317913796782) (lf 100066027339792)) (node (node (lf 8633859947400709554314) (lf 972885281718435862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9076798002144061472918) (lf 16980549869) (lf 16107503728))))) (node (node (node (node (node (lf 90117) (lf 112161461010508) (lf 90117) (lf 90117)) (node (lf 11068532865973856010252) (lf 9076861016248450646038) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 15034163414) (lf 210014640652350)) (node (node (lf 110512261111943) (lf 138554572243056) (lf 110512261111943) (lf 110512261111943)) (lf 1107989974220161174) (lf 106994141370981130044981282) (lf 3293509)) (node (node (lf 7748434236364146507923) (lf 138004548419692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1630279) (lf 128108474212521) (lf 3408255)) (node (node (lf 303139) (lf 1098975075229401096) (lf 303139) (lf 303139)) (lf 1062962225558880396) (lf 62129722695761) (lf 109962437656592))) (node (node (node (lf 7158066364012550996100) (lf 7527172396562072010796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 1107982276497424422) (lf 61026049777679) (lf 61026049777679)) (lf 2056415) (lf 3482023)) (node (node (lf 1155085) (lf 1130534357481406472) (lf 1155085) (lf 1155085)) (lf 2056381) (lf 7315726437) (lf 3424597)) (node (node (lf 100615985488019) (lf 118760543928347) (lf 100615985488019) (lf 100615985488019)) (lf 57729259987013) (lf 9224444023324234301610) (lf 963856087936163868)) (node (node (lf 125906229502117) (lf 1108004264716713992) (lf 125906229502117) (lf 125906229502117)) (lf 62127843418185) (lf 1990771) (lf 16107044880))) (node (node (node (lf 11074117765) (lf 14362771542) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 1108015262517346412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6241755165) (lf 3391773)) (node (node (lf 918820095354028164) (lf 137998642053140) (lf 918820095354028164) (lf 918820095354028164)) (lf 16980091061) (lf 16443547845) (lf 3539297)) (node (node (lf 153933104447496) (lf 138004548747372) (lf 153933104447496) (lf 153933104447496)) (lf 128106595147913) (lf 139104396091621) (lf 11678277678)) (node (node (lf 8486285992611741450374) (lf 118756651696140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1089988771729391762) (lf 134706416615604) (lf 7527172387765978988572))) (node (node (node (lf 4765048839) (lf 117661166649416) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 9076861042636729712710) (lf 16308920467) (lf 16308920467)) (lf 15101321375) (lf 3162407)) (node (node (lf 11745353871) (lf 1130531060825522212) (lf 11745353871) (lf 11745353871)) (lf 1630403) (lf 15638257831) (lf 3506545)) (node (node (lf 8117414155484147122316) (lf 972854494452875272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1679437) (lf 1957999) (lf 14362001475)) (node (node (lf 1044928033423917192) (lf 118759068172308) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 135804250415303) (lf 974965) (lf 1474728)))) (node (node (node (node (lf 1138821) (lf 131952670539860) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 882795692287361060) (lf 97318390243469) (lf 97318390243469)) (lf 778333) (lf 16980517089)) (node (node (lf 900812293645844612) (lf 1130484879457419272) (lf 900812293645844612) (lf 900812293645844612)) (lf 516157) (lf 1876131) (lf 3227975)) (node (node (lf 10182981046450943836164) (lf 891820483057057819) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12027736550504384708614) (lf 8855486620552901755048) (lf 85766403489808)) (node (node (lf 1400995) (lf 972885280778911752) (lf 1400995) (lf 1400995)) (lf 13624729743) (lf 1657386792527921232) (lf 11543085072))) (node (node (node (lf 2483101701) (lf 109962840309806) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221931) (lf 107763951337540) (lf 131403519221931) (lf 131403519221931)) (lf 1728667) (lf 3293449)) (node (node (lf 42333143965709) (lf 1130493675819008012) (lf 42333143965709) (lf 42333143965709)) (lf 1466539) (lf 7852630117) (lf 3424599)) (node (node (lf 118208171532423) (lf 1130534361642156102) (lf 118208171532423) (lf 118208171532423)) (lf 57729259986953) (lf 68727060930637) (lf 13087522846)) (node (node (lf 10847144907794593103878) (lf 972855594232954892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62127843418129) (lf 16443662515) (lf 11275567132))) (node (node (node (lf 13221798021) (lf 112162266316876) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833321) (lf 118760409792580) (lf 132503030833321) (lf 132503030833321)) (lf 15101304989) (lf 3522845)) (node (node (lf 1171471) (lf 1130534358286712852) (lf 1171471) (lf 1171471)) (lf 1564735) (lf 7449944167) (lf 3309923)) (node (node (lf 1286299) (lf 1130534363923857512) (lf 1286299) (lf 1286299)) (lf 128107668906121) (lf 139104396091565) (lf 1491107)) (node (node (lf 92919941079177) (lf 972858892902105102) (lf 92919941079177) (lf 92919941079177)) (lf 12544308438262509879316) (lf 974963) (lf 12080889886))) (node (node (node (lf 13355786375) (lf 13690896460) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573461) (lf 134154915053648) (lf 134702322573461) (lf 134702322573461)) (lf 1843297) (lf 3326247)) (node (node (lf 44531361898505) (lf 1130512369261789222) (lf 44531361898505) (lf 44531361898505)) (lf 46734412161093) (lf 16577781959) (lf 3449251)) (node (node (lf 10671546511) (lf 6124994647185017716744) (lf 10671546511) (lf 10671546511)) (lf 59928820162629) (lf 16175194347) (lf 15033983072)) (node (node (lf 3154485291) (lf 1062930883168305172) (lf 3154485291) (lf 3154485291)) (lf 118211661586583) (lf 2072827) (lf 109963377967176)))) (node (node (node (node (lf 1138823) (lf 12215222316) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1062939679261327396) (lf 130303739076749) (lf 130303739076749)) (lf 12765570287955020955674) (lf 16913400032)) (node (node (lf 1006739467) (lf 1130511267736879112) (lf 1006739467) (lf 1006739467)) (lf 516123) (lf 1892515) (lf 3457353)) (node (node (lf 85771907383428) (lf 118760409694235) (lf 85771907383428) (lf 85771907383428)) (lf 127008023060679) (lf 1925227) (lf 123158389325840)) (node (node (lf 1315106069256880132) (lf 972886380290555912) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 16040845455) (lf 16175194345) (lf 1490960))) (node (node (node (lf 2483200005) (lf 123156980039726) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 1062958375522631750) (lf 131403519221903) (lf 131403519221903)) (lf 6510321749) (lf 3244303)) (node (node (lf 95118293049483) (lf 1130512367516958732) (lf 95118293049483) (lf 95118293049483)) (lf 2056347) (lf 6778560549) (lf 3440987)) (node (node (lf 963857191810515078) (lf 14496784464) (lf 963857191810515078) (lf 963857191810515078)) (lf 57729796874249) (lf 68726792233005) (lf 112161460944931)) (node (node (lf 127005338443943) (lf 792724803277864972) (lf 127005338443943) (lf 127005338443943)) (lf 12396644407632368042000) (lf 9224480056519836713138) (lf 12080873500))) (node (node (node (lf 1543577607) (lf 14362787926) (lf 1543577607) (lf 1543577607)) (node (lf 131953275027624) (lf 1062968272469459012) (lf 131953275027624) (lf 131953275027624)) (lf 6510338135) (lf 3473695)) (node (node (lf 25840603766799) (lf 1130512368188047382) (lf 25840603766799) (lf 25840603766799)) (lf 12819292335) (lf 7449927751) (lf 3309929)) (node (node (lf 1286173) (lf 1130537662727225452) (lf 1286173) (lf 1286173)) (lf 8560262138234951729288) (lf 130307497500845) (lf 13422362691)) (node (node (lf 128104447402121) (lf 118759068123150) (lf 128104447402121) (lf 128104447402121)) (lf 1761367) (lf 135805189939383) (lf 10603888670))) (node (node (node (lf 11208417415) (lf 138552156323916) (lf 11208417415) (lf 11208417415)) (node (lf 1098981675319574692) (lf 1099005866923688040) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1585320401457348688) (lf 3457327)) (node (node (lf 1225023080250851340) (lf 1130534359494672422) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 125907840344261) (lf 1908841) (lf 3391869)) (node (node (lf 14966841503) (lf 738665111048454152) (lf 14966841503) (lf 14966841503)) (lf 100344237589254090412032012) (lf 16175194287) (lf 16912449603)) (node (node (lf 15772000427) (lf 738672807629848598) (lf 15772000427) (lf 15772000427)) (lf 8191327264458147414166) (lf 1711436585663037532) (lf 1376340)))) (node (node (node (node (lf 1204363) (lf 117659287601196) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 9076861023945032040484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2056413) (lf 3187075)) (node (node (lf 13624254603) (lf 118756382826504) (lf 13624254603) (lf 13624254603)) (lf 1564861) (lf 1990851) (lf 3178833)) (node (node (lf 1237015) (lf 1130537660042870852) (lf 1237015) (lf 1237015)) (lf 15503777927) (lf 15906726059) (lf 13087506460)) (node (node (lf 125905692598437) (lf 1062924286098538504) (lf 125905692598437) (lf 125905692598437)) (lf 130856783528078) (lf 132507057856689) (lf 13690830864))) (node (node (node (lf 10000343173) (lf 109963378065480) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 127557845778536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241820749) (lf 3522833)) (node (node (lf 112710479093893) (lf 1130537656284774412) (lf 112710479093893) (lf 112710479093893)) (lf 8389107757) (lf 15638241445) (lf 3408225)) (node (node (lf 1543675913) (lf 138004682096720) (lf 1543675913) (lf 1543675913)) (lf 128106595147973) (lf 132507057873069) (lf 131954482937968)) (node (node (lf 100617059360903) (lf 1098975075497836556) (lf 100617059360903) (lf 100617059360903)) (lf 5704933395) (lf 139104664461493) (lf 10469670940))) (node (node (node (lf 2617368583) (lf 918844287360794696) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 1044943972181082182) (lf 12148170899) (lf 12148170899)) (lf 6376054815) (lf 3227941)) (node (node (lf 11745222795) (lf 1130537656955863062) (lf 11745222795) (lf 11745222795)) (lf 581699) (lf 6912794663) (lf 3375473)) (node (node (lf 10537312397) (lf 1130538762373087342) (lf 10537312397) (lf 10537312397)) (lf 1679563) (lf 8855504637150434525356) (lf 13691805772)) (node (node (lf 128104984289417) (lf 9076861011850404134926) (lf 128104984289417) (lf 128104984289417)) (lf 12618104422856248672278) (lf 1112522164304265398) (lf 11544100908))) (node (node (node (lf 1122313) (lf 16912449620) (lf 1122313) (lf 1122313)) (node (lf 1098981675319459988) (lf 9076861061328427384936) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15101305049) (lf 3547567)) (node (node (lf 10134659219) (lf 16845766736) (lf 10134659219) (lf 10134659219)) (lf 918844288368394372) (lf 132506789404841) (lf 3506557)) (node (node (lf 15033680028) (lf 882802293115224072) (lf 15033680028) (lf 15033680028)) (lf 121509793800333) (lf 1974385) (lf 10469212176)) (node (node (lf 1417261) (lf 118757322784790) (lf 1417261) (lf 1417261)) (lf 9076798001593970114710) (lf 16980549853) (lf 16912810108))))) (node (node (node (node (node (lf 286727) (lf 963882481718313036) (lf 286727) (lf 286727)) (node (lf 97318390292645) (lf 747687703466000420) (lf 97318390292645) (lf 97318390292645)) (lf 14564376776) (lf 210014640521278)) (node (node (lf 110512261111941) (lf 9298077857433082495048) (lf 110512261111941) (lf 110512261111941)) (lf 1107986125593821334) (lf 1892581) (lf 3342661)) (node (node (lf 1220629) (lf 138004682637422) (lf 1220629) (lf 1220629)) (lf 12027736550504451858498) (lf 132506789159081) (lf 3441023)) (node (node (lf 319523) (lf 1107982274484158472) (lf 319523) (lf 319523)) (lf 1062970472097464460) (lf 1657386792662171752) (lf 112161460944912))) (node (node (node (lf 1089541) (lf 12081020974) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 118758396526630) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1826971) (lf 3514795)) (node (node (lf 42333143932939) (lf 1130537656016338952) (lf 42333143932939) (lf 42333143932939)) (lf 1564851) (lf 7852597349) (lf 3539285)) (node (node (lf 118208171532435) (lf 138003206422598) (lf 118208171532435) (lf 118208171532435)) (lf 40136939708425) (lf 1941613) (lf 1008892084880957468)) (node (node (lf 8412490009117514285188) (lf 8707908112678497615880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535388905489) (lf 7986896979) (lf 16912449552))) (node (node (node (lf 13221601413) (lf 15033860192) (lf 13221601413) (lf 13221601413)) (node (lf 97318524526761) (lf 891820483728162884) (lf 97318524526761) (lf 97318524526761)) (lf 8389369885) (lf 3440925)) (node (node (lf 918828891447050372) (lf 138003206012948) (lf 918828891447050372) (lf 918828891447050372)) (lf 12684992669) (lf 16443547813) (lf 3162467)) (node (node (lf 237595) (lf 138005085618292) (lf 237595) (lf 237595)) (lf 128107668906181) (lf 132507057823949) (lf 1474723)) (node (node (lf 8486322021408760414342) (lf 1044953870201847820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 64327135043605) (lf 1135041812513980596) (lf 11275583518))) (node (node (node (lf 9597689991) (lf 123158724870216) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 127557845188688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827031) (lf 3211559)) (node (node (lf 783713206178758790) (lf 1130533259848810532) (lf 783713206178758790) (lf 783713206178758790)) (lf 1663171) (lf 16577847527) (lf 3539313)) (node (node (lf 1302559) (lf 792711608869699592) (lf 1302559) (lf 1302559)) (lf 59928820162635) (lf 7584210991) (lf 14362894422)) (node (node (lf 1044931881915957384) (lf 972885281584218132) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 119311441649815) (lf 974953) (lf 109963243749448)))) (node (node (node (node (lf 1204357) (lf 138549740404820) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 891802891542118436) (lf 130304007577765) (lf 130304007577765)) (lf 761939) (lf 16913400032)) (node (node (lf 900812293645844612) (lf 1130494775062216712) (lf 900812293645844612) (lf 900812293645844612)) (lf 499755) (lf 1925351) (lf 3293511)) (node (node (lf 99516339626131) (lf 1130512371275055172) (lf 99516339626131) (lf 99516339626131)) (lf 14430052551) (lf 1049465172316979368) (lf 11275624464)) (node (node (lf 1466531) (lf 8560172030501967134728) (lf 1466531) (lf 1466531)) (lf 16040681615) (lf 132507192107241) (lf 900814488306286608))) (node (node (node (lf 4630585349) (lf 112161863598126) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 118760410579012) (lf 97318524477583) (lf 97318524477583)) (lf 2056395) (lf 3326217)) (node (node (lf 42334217707533) (lf 1130494775330652172) (lf 42334217707533) (lf 42334217707533)) (lf 2056371) (lf 7315693637) (lf 3490135)) (node (node (lf 118209782210711) (lf 1130537660177088582) (lf 118209782210711) (lf 118209782210711)) (lf 57729796874309) (lf 68727060930605) (lf 12215189667)) (node (node (lf 1324114368157466630) (lf 7231790286609372577804) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 53331750363153) (lf 16577880275) (lf 918826693429919772))) (node (node (node (lf 7231862348606289805445) (lf 13423263816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318457409704) (lf 1044942872669454404) (lf 97318457409704) (lf 97318457409704)) (lf 16980353229) (lf 3359007)) (node (node (lf 17043571204107) (lf 1130538756333289492) (lf 17043571204107) (lf 17043571204107)) (lf 4228243487) (lf 7047274567) (lf 3342691)) (node (node (lf 1302683) (lf 1130537662458789992) (lf 1302683) (lf 1302683)) (lf 1044953874296258756) (lf 132507057627309) (lf 109964250497096)) (node (node (lf 128104447402149) (lf 972859992413749262) (lf 128104447402149) (lf 128104447402149)) (lf 12544308434414017740820) (lf 974951) (lf 12215107614))) (node (node (node (lf 10134610055) (lf 117661435084876) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 135254426697808) (lf 103915996881045) (lf 103915996881045)) (lf 1585320401457348688) (lf 3375405)) (node (node (lf 44531361882121) (lf 138003206160422) (lf 44531361882121) (lf 44531361882121)) (lf 97926681079912863791333380) (lf 16577781927) (lf 3187075)) (node (node (lf 12819095703) (lf 7305586267904576503816) (lf 12819095703) (lf 12819095703)) (lf 44535388872717) (lf 132507192090799) (lf 16107462768)) (node (node (lf 7181017131) (lf 1108004265522020372) (lf 7181017131) (lf 7181017131)) (lf 135804116164759) (lf 2056435) (lf 112162401222732)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 1071946878650286116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1827037) (lf 1966304)) (node (node (lf 80396297311661228071944203) (lf 891787497707888648) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 417835) (lf 1990891) (lf 3490121)) (node (node (lf 98966516703378) (lf 138003206406212) (lf 98966516703378) (lf 98966516703378)) (lf 118210990497927) (lf 7449976939) (lf 711654507528044572)) (node (node (lf 10773348923200854310916) (lf 8560181037701221892104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 130856783528134) (lf 132507192074417) (lf 109963377180688))) (node (node (node (lf 4630683653) (lf 131953073193006) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 14496956496) (lf 131403384971407) (lf 131403384971407)) (lf 6510321741) (lf 3408145)) (node (node (lf 112710479093899) (lf 137998105182220) (lf 112710479093899) (lf 112710479093899)) (lf 9224227824150015983770) (lf 15906709733) (lf 3490139)) (node (node (lf 963870386419851410) (lf 16846094416) (lf 963870386419851410) (lf 963870386419851410)) (lf 12101424440460528091144) (lf 110016382146554406048989228) (lf 112161461657676)) (node (node (lf 100616656707719) (lf 891809492638416908) (lf 100616656707719) (lf 100616656707719)) (lf 12396716465226405969936) (lf 2007157) (lf 12215091228))) (node (node (node (lf 2617319431) (lf 15033876576) (lf 2617319431) (lf 2617319431)) (node (lf 131953275011240) (lf 1098997069488488516) (lf 131953275011240) (lf 131953275011240)) (lf 794719) (lf 3490079)) (node (node (lf 9961448974183116652550) (lf 138003206029334) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12819292319) (lf 7449927719) (lf 3342697)) (node (node (lf 10478164980977407000588) (lf 1108015261108060268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1044953874296258696) (lf 139104127393965) (lf 13423370312)) (node (node (lf 97318121808009) (lf 972886380693209102) (lf 97318121808009) (lf 97318121808009)) (lf 65426780905495) (lf 135805928259798) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 14362001492) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675319574676) (lf 1108013066178445416) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 193520556818512) (lf 3506479)) (node (node (lf 1225023080250851336) (lf 1130537658029604902) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 112713432342661) (lf 7584161865) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 972867688592605192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 100344827939109294114947084) (lf 16040943791) (lf 1080976073842098252)) (node (node (lf 11745452171) (lf 7305658333195195957270) (lf 11745452171) (lf 11745452171)) (lf 9076798002144061571222) (lf 1711436585662906428) (lf 14362673238)))) (node (node (node (node (lf 1335435) (lf 123156845821996) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 96768163971110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810587) (lf 3293443)) (node (node (lf 11476787339) (lf 138003205914632) (lf 11476787339) (lf 11476787339)) (lf 1548467) (lf 1990819) (lf 3244369)) (node (node (lf 2080563219) (lf 1130538759554515012) (lf 2080563219) (lf 2080563219)) (lf 8486466154191170060422) (lf 16040943819) (lf 900805692213452828)) (node (node (lf 99517145063557) (lf 1044953869933412360) (lf 99517145063557) (lf 99517145063557)) (lf 130856783495310) (lf 16175177905) (lf 688144))) (node (node (node (lf 11074084997) (lf 13423247432) (lf 11074084997) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 129756869034092) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 8389369941) (lf 3277077)) (node (node (lf 112711552835717) (lf 1130531059349127182) (lf 112711552835717) (lf 112711552835717)) (lf 8389107741) (lf 16443613413) (lf 3473761)) (node (node (lf 188437) (lf 138005084799056) (lf 188437) (lf 188437)) (lf 110514274869385) (lf 139104127639757) (lf 138551552704636)) (node (node (lf 127005875364007) (lf 882782498147827724) (lf 127005875364007) (lf 127005875364007)) (lf 16309215443) (lf 138554908754148) (lf 117658213859356))) (node (node (node (lf 4764852231) (lf 1080981570527821910) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 1062958370958999622) (lf 16308936883) (lf 16308936883)) (lf 778271) (lf 3260709)) (node (node (lf 96217938911367) (lf 1130538756467507222) (lf 96217938911367) (lf 96217938911367)) (lf 614467) (lf 16040927463) (lf 3408241)) (node (node (lf 14832345237) (lf 1130538762775740532) (lf 14832345237) (lf 14832345237)) (lf 13758980235) (lf 9298240007368015970476) (lf 688163)) (node (node (lf 792726454291169416) (lf 675621313334919188) (lf 792726454291169416) (lf 792726454291169416)) (lf 12618104422856248573974) (lf 135805122822326) (lf 900814494748966956))) (node (node (node (lf 1140924423) (lf 123159664394326) (lf 1140924423) (lf 1140924423)) (node (lf 135801968320663) (lf 9076870070726705397868) (lf 135801968320663) (lf 135801968320663)) (lf 15101305049) (lf 3178821)) (node (node (lf 12013707411) (lf 14496956571) (lf 12013707411) (lf 12013707411)) (lf 8412634141899923931268) (lf 128108608430249) (lf 3539325)) (node (node (lf 15033680028) (lf 891809492369981448) (lf 15033680028) (lf 15033680028)) (lf 130305886822541) (lf 62129856946281) (lf 900805692213133328)) (node (node (lf 59926403915789) (lf 1062931982679932950) (lf 59926403915789) (lf 59926403915789)) (lf 123709622509769) (lf 16980484285) (lf 918844286421270600))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080976072030158924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 96768029753380) (lf 97318390292621) (lf 97318390292621)) (lf 123159866687688) (lf 210014103650366)) (node (node (lf 92368171745412) (lf 1135019264605585484) (lf 92368171745412) (lf 92368171745412)) (lf 1107989974220062870) (lf 1925349) (lf 3162439)) (node (node (lf 5704491029) (lf 138005085290612) (lf 5704491029) (lf 5704491029)) (lf 12027736542807803314182) (lf 1080992019110461640) (lf 3473791)) (node (node (lf 1351843) (lf 7305793433487435923464) (lf 1351843) (lf 1351843)) (lf 1062970472097415308) (lf 1657386792662171728) (lf 11274977296))) (node (node (node (lf 872488965) (lf 12215238702) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 9076861025044543668262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1728715) (lf 3178761)) (node (node (lf 42332338626565) (lf 1130538755527983112) (lf 42332338626565) (lf 42332338626565)) (lf 1564843) (lf 7047258181) (lf 3359063)) (node (node (lf 118209782145171) (lf 1130531063107223622) (lf 118209782145171) (lf 118209782145171)) (lf 57729796874311) (lf 68727060930667) (lf 10940039198)) (node (node (lf 8412526037914533249156) (lf 9076861008551869251592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 62128917192781) (lf 16577896691) (lf 918844280247222288))) (node (node (node (lf 11074183301) (lf 16107602032) (lf 11074183301) (lf 11074183301)) (node (lf 132503030849709) (lf 972886384317087812) (lf 132503030849709) (lf 132503030849709)) (lf 15101305037) (lf 3473693)) (node (node (lf 918828892453707914) (lf 1130531059751780372) (lf 918828892453707914) (lf 918828892453707914)) (lf 16980091053) (lf 15369543845) (lf 3195235)) (node (node (lf 253979) (lf 138005219836022) (lf 253979) (lf 253979)) (lf 119310502109321) (lf 132507057823917) (lf 123157383241824)) (node (node (lf 8486322024707295297670) (lf 1062968268711362572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12544308438262509879364) (lf 138554908639412) (lf 94568603549726))) (node (node (node (lf 10134560903) (lf 131954818023496) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 129756868477008) (lf 99517816152213) (lf 99517816152213)) (lf 14967038111) (lf 3227943)) (node (node (lf 9346855575561) (lf 138000521805862) (lf 9346855575561) (lf 9346855575561)) (lf 1728707) (lf 16040911047) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 666607517010395144) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 59928551710789) (lf 7449960495) (lf 15033720928)) (node (node (lf 1044931881915941000) (lf 118757188567060) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 135804250415255) (lf 958569) (lf 112162267005004)))) (node (node (node (node (lf 1335429) (lf 95669054717996) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 118758262308900) (lf 103915728511117) (lf 103915728511117)) (lf 778323) (lf 2064624)) (node (node (lf 109962438189190) (lf 138000521560072) (lf 109962438189190) (lf 109962438189190)) (lf 516147) (lf 1990887) (lf 3342663)) (node (node (lf 99516339626117) (lf 107757508788251) (lf 99516339626117) (lf 99516339626117)) (lf 15503794375) (lf 1080992019110232232) (lf 1335312)) (node (node (lf 1315106069726666786) (lf 8707745983091911983112) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 14966907023) (lf 16175194349) (lf 11677319184))) (node (node (node (lf 2483134469) (lf 11677630510) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 108863462965318) (lf 131403519221927) (lf 131403519221927)) (lf 1663131) (lf 3457291)) (node (node (lf 42334217805837) (lf 138000521592844) (lf 42334217805837) (lf 42334217805837)) (lf 1400987) (lf 7315693605) (lf 3359067)) (node (node (lf 118209782145159) (lf 1130538759688732742) (lf 118209782145159) (lf 118209782145159)) (lf 44535120437257) (lf 62129722466349) (lf 1376419)) (node (node (lf 100617059377319) (lf 972858892767887372) (lf 100617059377319) (lf 100617059377319)) (lf 62127843385361) (lf 16577880243) (lf 94568469331996))) (node (node (node (lf 1105927) (lf 13691699276) (lf 1105927) (lf 1105927)) (node (lf 1080961229026328744) (lf 1062957271447371844) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14832738461) (lf 3408159)) (node (node (lf 25839664226315) (lf 1130494776001740822) (lf 25839664226315) (lf 25839664226315)) (lf 516143) (lf 7047274535) (lf 3178857)) (node (node (lf 1269907) (lf 1130538761970434152) (lf 1269907) (lf 1269907)) (lf 972888033719779464) (lf 139104127590605) (lf 117660831891542)) (node (node (lf 97318121824393) (lf 738668409583337486) (lf 97318121824393) (lf 97318121824393)) (lf 102762974726246480931749908) (lf 974935) (lf 109961766567966))) (node (node (node (lf 11208351879) (lf 123158993305676) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 1108015258624950352) (lf 134702322458773) (lf 134702322458773)) (lf 1585320401457348688) (lf 3457325)) (node (node (lf 1224988445433233416) (lf 1130531060959739942) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97926681115941660810297348) (lf 15503777959) (lf 3219847)) (node (node (lf 12819095695) (lf 675614716265152520) (lf 12819095695) (lf 12819095695)) (lf 59928820162573) (lf 16175194343) (lf 16107044931)) (node (node (lf 11745468587) (lf 8707908119275567382548) (lf 11745468587) (lf 11745468587)) (lf 135804116066455) (lf 2056427) (lf 13423149128)))) (node (node (node (node (lf 1335431) (lf 112161729380396) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1098968476817162276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1810643) (lf 16913400032)) (node (node (lf 9597722763) (lf 1130512367248523272) (lf 9597722763) (lf 9597722763)) (lf 352283) (lf 1925315) (lf 3391821)) (node (node (lf 98966046916740) (lf 1130531062973005892) (lf 98966046916740) (lf 98966046916740)) (lf 15503909063) (lf 16040960235) (lf 10940022812)) (node (node (lf 99517413531813) (lf 118756383260680) (lf 99517413531813) (lf 99517413531813)) (lf 122059348295822) (lf 16175194289) (lf 112162400469008))) (node (node (node (lf 4630814725) (lf 138550143057966) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 134152230699088) (lf 131403384938639) (lf 131403384938639)) (lf 8389402717) (lf 3440913)) (node (node (lf 112711552835723) (lf 1130531059214909452) (lf 112711552835723) (lf 112711552835723)) (lf 1548349) (lf 16443580645) (lf 3318163)) (node (node (lf 963870385950048390) (lf 138004279394384) (lf 963870385950048390) (lf 963870385950048390)) (lf 12101532530700077006856) (lf 139104396091627) (lf 112163273637964)) (node (node (lf 127005875314855) (lf 96766419140620) (lf 127005875314855) (lf 127005875314855)) (lf 1728595) (lf 8389566549) (lf 109961632350236))) (node (node (node (lf 4764803079) (lf 16107618416) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 9076861041537218084932) (lf 1466419) (lf 1466419)) (lf 6510338079) (lf 3178789)) (node (node (lf 96217938911371) (lf 1130531059885998102) (lf 96217938911371) (lf 96217938911371)) (lf 12819226783) (lf 7986798663) (lf 3244397)) (node (node (lf 10478164998020038606868) (lf 1130538762238869612) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1044953874296242312) (lf 9298240007368016167116) (lf 13691543628)) (node (node (lf 128104984289445) (lf 118756785913870) (lf 128104984289445) (lf 128104984289445)) (lf 12618104422856248672326) (lf 135805928259766) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 15033172052) (lf 13356032135) (lf 13356032135)) (node (lf 1098977826827436180) (lf 1108015265201700972) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 193520556802128) (lf 3506491)) (node (node (lf 1225023080250834952) (lf 138001864065092) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 125907571875973) (lf 13282160193960349040712) (lf 3441021)) (node (node (lf 15100797085) (lf 7305658325498614562824) (lf 15100797085) (lf 15100797085)) (lf 100344827939107644646129676) (lf 16040911023) (lf 98966515712016)) (node (node (lf 15772016811) (lf 118759068188694) (lf 15772016811) (lf 15772016811)) (lf 9076770979996205891734) (lf 1711436585126035516) (lf 15033761888)))) (node (node (node (node (lf 1597579) (lf 131952938975276) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 118759068319782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1827027) (lf 3350935)) (node (node (lf 13624270987) (lf 1130531058946473992) (lf 13624270987) (lf 13624270987)) (lf 1548459) (lf 8929278100447367282850) (lf 3375445)) (node (node (lf 2080563207) (lf 108857020432411) (lf 2080563207) (lf 2080563207)) (lf 1646665) (lf 16040943787) (lf 918820090991370268)) (node (node (lf 125906229469349) (lf 1062968268442927112) (lf 125906229469349) (lf 125906229469349)) (lf 1071978770662473870) (lf 16175145137) (lf 14362001424))) (node (node (node (lf 13221568645) (lf 13691682892) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651726) (lf 134154915545204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6241820701) (lf 3424537)) (node (node (lf 112711552966797) (lf 1130533258372415502) (lf 112711552966797) (lf 112711552966797)) (lf 12685058221) (lf 15906676933) (lf 3490145)) (node (node (lf 188425) (lf 138005219033168) (lf 188425) (lf 188425)) (lf 128107668906183) (lf 139104127639725) (lf 11544059948)) (node (node (lf 6715398561535624495238) (lf 972885281047347212) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14430134419) (lf 1135041812513980596) (lf 131951865233436))) (node (node (node (lf 2617434119) (lf 112163608428616) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 1044953874094161990) (lf 12282388627) (lf 12282388627)) (lf 15101321431) (lf 3309861)) (node (node (lf 10671480967) (lf 90170356006948) (lf 10671480967) (lf 10671480967)) (lf 680003) (lf 16577798375) (lf 3457393)) (node (node (lf 12684861581) (lf 792710509358055432) (lf 12684861581) (lf 12684861581)) (lf 1925323) (lf 9298226494919463764140) (lf 688195)) (node (node (lf 1044931881915957412) (lf 972859992816402452) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 119311441748167) (lf 1112522164304265398) (lf 11678318638))) (node (node (node (lf 4899086345) (lf 131955757547606) (lf 4899086345) (lf 4899086345)) (node (lf 855784546461073558) (lf 9076897092324469669996) (lf 855784546461073558) (lf 855784546461073558)) (lf 1843421) (lf 3195205)) (node (node (lf 14161191059) (lf 16846094512) (lf 14161191059) (lf 14161191059)) (lf 1026930679425286276) (lf 132506789388489) (lf 3359103)) (node (node (lf 1835166) (lf 96766150705160) (lf 1835166) (lf 1835166)) (lf 1062970472097464516) (lf 62129856946257) (lf 10603446288)) (node (node (lf 11068532857727317475340) (lf 1108004265656238102) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 123159866687688) (lf 9335178535360133824700) (lf 109962437754952))))))
set_option maxRecDepth 524288 in
private def p21586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c5084b199632282a5e6c5a70ba92e5e5e68a0d12e6283c0278b7d00e601b450289cf028227845cb80e7172626c25eac2c304e12f4e01d8088972b018c5ca8ba2838b07144b98bcd14212f4617082fe979b2f34047834b141d2f3e01d8086979b076c5034bcb884e10841f84baf8cfe1bbc0318bae978300e40434ba1807202220e2ca11038a2e845e04bbf85c201145df4bc1978228325e1ca05162f2c5c5cd4bc1827e05044f989e1172626c45e18bc114092f261ad839a978301545e08b9a978f145429a4bc18cd619e43478bc0978b056c0bc4b5d89c20b8c19f8b5c9787039c50389cf15df08b45774bc180ae2caa5bdcb7b0d192efe1be82fc975712e45d54bbd88ca10c25cacb950cd52bc617184df067e2bc25ddc4d3060d2ee60ad804101852c5e58b866a976f167c2874bb58bf2183a5d9c4e106762ec625c850c975f1a245954bad8082056c04c820701812e6625c8b9889b3061402a84d897570cec2834ba9896a16642834b9985c22e625d3cb710aad2e962d385f90b79071650881c517432e845074b1d963a19fa5d1c18509b313640d64ba189c20b8c19f831d173f0f945be41c5941a283c0e28a10973301245cc4b9d89c607442cf85089737061426d81ac838b2e6c0e28a1909ae1a1a0e2cb9d140a2df4271818904fa07140e88a06973b015c5cbcb9b172e02025cdc025005a282c17084b917330d1417f4b978c5a2e5633c868f16552e4e0ad804101912e461178aee971f0f9c5be4b8d80122e2e00a8112971312042014b87941e2e16240840897070f9c203c481080d176e2ed8a169703056c0c04b7f86a210225bec13f13e52dee35b866896f312542bc4b77860e2dd658586ce96e705b415a4b71892a16f258bc6790d1e0c1a1fcc2e3067a2c5a1fbc3f7083e0fe25b7c5a70986127a5b6c409061a100a5b5c4c316312a561708a9496d300ac01389b08c571adc315428789d601ac18e4285850a0a941434b6780722cf2581c18316052d962de825d0ac12d8e01e806b01192d8609b800d01112d7e33386338dce18ca5aec3e506392d6e0068009026109ee004813284ef09ec14e82768b8f119418683f0827300e40438013018904d609c8015026917061ad83968ac3171c24485c08abb1584243855c96b311040568a8d0a66080437c866f8dc219ba5abc39d072a027c0724b5583d608a25a9c5170af12d4604b80c0969f169c2df41c785aa0b5c0e34b4d85a609fa5a1cb4314c92d2e07d8132969312145a3c4870af12d165348a650afa299a548ca91045106460c1802f03fa06425a1c5e714d52d062d38ab6967f025c0724b3d812e03122eec5eb0c2117662ec848f0bb92cee27681c696730b842448300966f0b842638300966b085c10f81f101852cce2eb85d504fa0fca598c09701852bde57b8a3a965f062c0f880228d0f015c3434b2d802e127a595c4db060f0b6c1834231846215e253cc5e714f12ca616d806306112c9e12c82b4964b01240894b23831213a424f4b218cc6189a58fc461072d2c7637786288d372c2c34d468785b60c1c04086870dda189a37fc6ff0e021a7a58dc333064e225a351c6eb0d452c661708347162f00fc17f4b15893e17b42d684308dd3137428441958306197c0ca46218c421ba2589c4370be52c4616c82ec961f00bc01b89ac961b0b6c1824b0b8dda1a1a584c18303212c1e03380888b5317b42d44b0585b2129c19682ec8b5316a42184b03895200cc0c940c981f6044a063c0c700160322580c5cf0c012a3615d85330bed0466220852b151904561ed86830ca1024608a800d0231023e0488009011d2bfe02482fa95fb11cc57dc60715f32a1c35c463f8dd618fa57bc5e514812bd625c82f895e712a40c84af187c60c72577c18909c607440e14aed84fa176a575c17f089605e2574c26105692b9e12c828095c705ac57180e495cb012408b4ae3803604ca56bc14b15ad2b8617081870096008a1bcc4bf06f20c0256fc3eb08612b76263804b05f92b6e0b581310036039232cc6ef0cb1176e2d385da95b303f415a4661808e09bc08b461f8c3e1982050c15101412b5e21882a302c52b562238acb86b60e02326cacb0c992b4e27681c495a306240e34acf81f604c2566c0e3047d2b2e38086b88db3062427781c68c7b1b6431e46d78dce1b5a564c5a70b792b1e377867e8d4f1c043534ac58c861aea561c6f30d752b0635387010de11ab636086ac8d071884355465f8d061adc32f4abf8cfe1bbc3684abd859e20aa36fc6df0b0d2aee0f7823a9573137c2834511890a175a287c50f090a1442312c6250df52ade27285d68dbf1bfc38086da8c47188c36f4aa185722a8255aca870de12ace0c5818d05692ac60f7821a955f0d742184aad8bd60b1c2aa85fe9557188c31c80f28c871bd43214aa9832e0afc10a4aa785ca0b9c2184aa587720f2a551c3b907b52a86222852d0bed2a7e12c8a9d83de0afc15a4a9b828a11140ab4a99878610c254bc4450be92a5626182fe8d8b195c331c6ed0cc5186e30d86c509052a465488606952708a4548c7070ce71b8433946718e0219c2547c19d03c52a362c385f70dba1bce37a86f295171c043264a898e1219563608654950f1c0437f4a85857e085a312c6250c912a0e0a280a902b203cc23bc6430dea18d223ac477081611d2540c35f0729) (ReplayFast.packedGroup 6 0x133c0c24383870610641c346f58a9a168211bc2370de92ff6011812301c92a0e5418a0497f70b541414bf9878216bc0814aed89da2bb25fbc51b16d12fd623886190d752fce1be830097e307dc24f4bef883e109c1cd41c7838e2faa5f6c425085e0e5a5f5c46902e92da604c81f88d1f11ac0bf466b89ba12d42c6850880bb0c7c2ff868f0cd601745b44be980d6021a5f3c36b16091a6e2ff869b07652f7e1ad837e86f70dec1804bdb80ce021a5e6c15303012f0e2d685a291c30c1c2c088e0977f2ebc5024bbb961617fa5d2c5ad07852e6e10882509713198c0d64a05806228125c3c5a70b452e0e0d68b7b03552dbe23482d502e92dae0e9808e96c300fc5acc4b905f92ce62b98398966f09641394b3383be023a595c1db011d2c3e01f8b0180d6022257fc39b06b62bf604d80c295eb096c0814af38b26141a577c4df17992b8e0e780690e012b7603586ea95b70d740504aad85560a2254bc36d16212a0e55f8a149433285425380350da22b1c1774a1786c20e6a50ac4a709ed283e273831c941b17fc505cb7b0cf128161b68b0492e725cc2ff49f3897e0bf24f0c41f084e0e5a4e7c2d3050126c625c8bd092e71a3c33581848e0308bc37ac4e903851b9e20a86e68ddf11842e046ed89de0c72375c4e106391b9e20c83968dc32a9c5c446d989da2cca366c06d16c11b2e15c8a828223010408846c985762d62363c00d16711b060258b368d7f01b456d46b785c22dba118c597046119ee0c18af2861311645804157828a055a0b4c14702d1063e0c1818e8327060c0c94159828a05620aac14502a90bc616c82f082cf051c0b341ab85b60c220c2c18503550c2e16d830a8c9719ec325463b8cf618ea317c6c10c5d1ad636086be8d2b1b0434a461d8d6e1872346c6b70d19025637080948d331b8434c46938dc21a4a31cc6e10c711a4637586908c331bd430c46978dea1a5a209c70108251a76373869c8c631bbc31840078dda001a241c6cd09051ac636584828d5f1b2424144138d5e104a317c6b5082518663588412812b18bc04a40078c32001a30ec61d000d19fe02e8bba8cf3018c5cd428785c60a1a0e3c189038d064625781908bff018c595403380662c3a2edc2e115fd0de617083788b670b8457a4103829e040a291c5ed0b6507e60c581f8838706240e141c1831207020b1c14b02c5069e0c381a6834b061c0d241bf831206fa17dc2e105f50c0617083008a2717bc291431d85c60c72132c18d04c90f0e17383c282eb05340ba44078bd617fa182c2bd152d0bf617082fc85f30b8417c42ff89d62bf2176c06f15dd09f603b86d8843f0b8456e41c5889a2ab2002c2ff043e019c33c8087038a2e1c18f8407141a0b6c26685db07a60c1434686b70da609f40318a0505fe087c033867912e628642f08a170d121bbc33f86c70002001401f8039141626c425382ed06e2144a33cc407141a09f40318a050cf20bfa2edc407141a09f402e89cf05fe087c03389e102d6176c04349e1880e283413e8063140a01744e782ff043e019c0b58ae3035e04d22edc00d0265101e17f821f141e0d04203421f85fe27cc50a8069027a27845e989f3141e0bfc1a085db00c2283210cc219053e087a58cc41907352a7e2b985a0942b27cc502805f0bb6283a088c15b0222006c06045db85fe09f41a08b8484fb0bfc0e28a0d0bb609f418f8323141e282c5b58a170bc22e0a509c5170aad09f62ed81c5141a13345e181c504fa283a2edc9f30bb604f44f045db941a0bfc0e28a0f0bb60c8c5058b6b0bce285a2edca0d17be176c5024a0780d22f6a36ac4bf177d19de1298a9d04a919261698a9e8533192414c86c10ced19e60e78a068cd719e433545db9632071426682db0bce179450b8a190b4e2e945098b690cd619e434786d5061213dc1e9857d0b46285213ec5e5143213b41f3827d0bb52f9616b817e97bf0bfc034803b17bd2f8e01d8b0697bf281c5edc1cf010d2c6617f81c50942129c58c4bd786b60e125bac03f15a7019404445a389ca1752289ca130a2612f42fc85a30b7925ce0c4827d15a523865ba84f691bf109c1fd46b388d214a61ad839485ff25cc0e285290662282c1708a0f0656283418f88e111be2f5c0248aff05fe122424284c3142e1acc1f185e114311ace359840097af25cc0e28529141e0cac506831f17ae101e1f2840697af2f5c4b94b9f878e2e3e35d86a18dea1a82294c529141d2e262d4843102020f0a316c46902f914a64b98b89173e18b2289c1c505b2129c176848309ee0d8c289857b0a52284c25e8bda85df0b6417741ad830a06b25b4c185099e06b2316c62d1419284616182b48c5b18b4502897300ae07142668b168c5b07145088973171e18b2508c5e5143118b64b98057142201cc5ef86790c5a05044f08b4b02d6273c5c989b116d22f860738080967701cc0c4827d1675176e0e285e70bb52e9625e8ba497bf1a3c0e28bdd899a0c1a54cc0db00451ace223831d002a0d6c2308a988d57104c35586eb0d652dde2668b7697072e0c50c4bdb8bf2155a5aec07516b92f661c7843095fb0b8c03a83ef06390e7622a8afc87330e64210839c97af278409d89f2838b07145074bab863e02225bec16b026507160e2831f170928464f9813f12e507160e28a1100d625cc03a8b7c972f13845d54a11838a)) (q (ReplayFast.packedGroup 6 0x29bc075869b08d62e02369cb5d14f618cc02486d3152a29fc252805d134e276c073802700a22f442638a1b12ae18a4136c26d0101255e02e89a7004e0352369c04f144e01744d389db063e255c3138b0b14ee0ce43694b5d8c662e6453b463380ba18cc4d34a7d808606924aacbaf16211b4e2ff8a628b5716ac132462b808e131413781a68a17011417d438786722f42027c04f1485099e2618300849f2db41ab422f83f20ad20c2c51f03f1013e001822f09d2276c0278a7b172207442ca807714c6099c0c286290cb21ba4001859500ba269c25084bb143600ac58481fb049d099e02e89a7063e0c9460c850a809f276c02e89a7009e09b40c2c05d134e01440c28a1b0056099a0c2c003045e13a402e89a70392070c039813f1405013e001822f09d201744d389db00a2189c585818514360724027418580ba269c014c4a9005600a2027c1c300ee298c1958bdc800729f40c28a7b070e255450d80030952132c5db40039822280c1c38003139229f40c28a7b099601744d386d30c56013a4abc02700a22f824aaca7d030a29ec5ae8a7712ae18ac36983870006272453e818514f6132c02e89a7142a13dc52b84a114de012c60f895514c5255e6088a03070e000c4e48a7d030a29ec265805d134e013e4ab804f00aa015c5138a6314de16045418a5714ee0f9419c86ec92af0e1c02e89a700062724013808101da29ba4aacbff17a10f86263804b17a10e1e0c28a7b00ba09b44d3437b87c20f7c2184003830a29ec02e89a7000609b61998a6e805303543144003830a29ec0148a1b0952000c53e84cb14de160427b86d101ab19640c94029800601744d380d513b601440148267810204460758a6e805303544ed8029148503560218c0b14c60b8c0c38071012e008c06a89f100ba269c4ab89551486082c59e8b51089e13540808c1481ab290c4ab89550416056c5d6811104da099c60882b5140605b40bc402980ba269c0288043030a29ec53e86270cc6305c5138223070d000e6058a63030a29ec53e805d134e255c4aa8001004a000c015802d0052286c52b89f1098e29bc5ec837b13b6290c1058c1b0392289c11180d516be0e1a1bdc4c7012e01c457080ff06f613525ecc05d134e03ac5ec89da9817199c6054c17830a29ec10581c9034a13142f38a7e98170c0c1cc4bd982b62d441058a4291c3132c4704bb789ee2d762c08a6e830b0614521467f80922a5226ac38b17b10cee0ad8b50830b061402e89a70676298c537832f14ae29dc5cc8b5d18150cee02e89a7064a305a0c2ca6f14fa0cec0e88a2709aa01744d381851392009c33f80ed01022e2431344b18962064a54bc4b3152d0cee537833b14ae01744d38185139203b41b683830f090cee5db8185139229f402e89a714de03b43c1833b14c630862698c1f804e03b43434bb7863e2eda4b9c259050519fe02e89a700aa014451382ed13b5061602e89a714de308453e818503a2289c02e89a703ae286c0158a6f1642276c333c05d134e04fc0a08a0313e205ac5e2418594de01744d38185144e0bb44ed80eb183e29dc02e89a705da276c0288a7d0cce295c01680810c4e2c2c33f8a63067e2eda333c05d134e2e64319c14113e1061653e805d134e015426a897313b603ac11181850cce18cc06a8003164230861978c178282295c53b8b9913e125ce53e84d5183e25cc5068a63067e29da4b9c09700ba269c02a8c2102d6305c03680e514c608844b94c2183520a143f54c1f80ba269c18f832f14ae307602289b0983701744d380250056069450d4c198972295a590c4d500aa03ac11180811642061260bcb5d14ed305609d8a02981b30345314c13865e29ba608c05d027e269a607c4ef038530361948a6e9817280c09e89f0981300d40c94c07898a069a602c2bf1561300e25d81a480bb01745214af380ca2e82503c4dd15e5197e01e821885df12cc584865f05dd1a160e7808e80bb0174513868515c6281c1cc4b03898e0692503c05d144e073c047834114ed281610581a48cf70d0c047405d94ee281c02e89f116060d1c1a0834b14ae298c5378a7b006a129c2ff8689158e19645828a0506c6272433d813903aa064c50d467b83f6082c33d8a1a9607023c34289db00b601744f881db03aa29ec50d84cf16062e2432b4a07940e29ba600c4651791281e18f808f063e076c53d8327065a298c5878a5680bb0174531806b14ee0d045e9405d8076281c513805d17a6023c03381db050a29ec426832714dd017653b834b14f61a1402e89da962f133418f8b16977f11941f84b75807a021a342cc0103b629ec5ba8a570d0a0cb4537468596ea295c60081db14f61a145df4b75980a2dd2600c06514ee300452b803f068e022a600ca771802023c1a58a7b0d0b1a145374c0180ca022c18f8bbf80ca021c04481db039e29ec5138c01139229dc1a08a6f177e298a600c03914de300c60081cf03aa289c50d84cf180e295c1968c08980f01945d584a9099e019427b86cf1776298c19e8088980300e4032808b180e01946008a6e981300dc25484f70da22b1c32c8b1116120d8c0fd8b66980f295c602c34714ed300e521858114fa2b8c513839114c60c9c537858114fa0e445068a629803021c342c03d007600e450d89f113922814342861f16052ffe18f833914ae29bc2c08a14870f) (q (ReplayFast.packedGroup 6 0x434087802299330f0c2184c9781b2008a5f8c2ab053e0abc5f84c9585560a7c1394c9381ae008a5d6c2e51759324612e8522991f011c0d24c8d819603d2645c35f0a25322612d8022990f097424f4c3f80d230fa37ec2bb088a1bf46334c85889e058a641c21304f130560d880dd047910be2138394883b10742178c1507093206022835697e32acc5f882b498ff097415a4c7d81a605a263dc25d04f1319663282788cb71b5c32d4c79856a2acc0f9849e8f1b0b943c64c77808a0c0263ac01b026d31ce2d6849e98e302740fc4c6f858a02fc10d4c6d85aa0ad2635c1f30a2528160218a0488db14ac2364c6981462f5a0cfc19f03cd319e2228a4c95432a84222862514993196155821c98c7086410e81ef04a531862b5856f093d2fee12c8bfa98bf065c0f34c5d88ca0e6a62dc2bf048e068c62cc1ef042d315e18683f6984315b42b8849e8d0f0b3c3434111875e0442608c32718412df62678c10952f10cc1e548e1864e2382541c32d150529be2618a6e92ab0b3c4aa46ad857e1ab2177c06d16f900be0178a96829300dc17740958292025262ac2b91721313622e8c4c98a711845e44c33857a30ca628c44717ad306e2728c1a9697019c5a54aed87ce2bb253cc5e514f131162348c449847130c6114b0380962c0a028c1d900a12d861a48b608ddb01dc3764c4f85a22a2c543845d189a059c2e4811b07e92e462218b90989b0b443024c4b887a041c15e8156989306bc5a64a6f85f2113c5374c47887e2932613c443184d311616b80e302e9310e27583e90639310622a8470987f019411e4c3d825a2dba08ac11502cd01760b4805d01e930ee22d812102cd30e61ad844d0aaa0e1261bc47115f32be4302409385a6024a61ac2ab053a065c10b4621857e18841394c33888a0562618c7b70156217a617cc25070930b60ac86fd8c961bf42fb4c2b817e05e2612cc25073530a602486de984f02ac0ac4c25967e01c41ca408b80d2073c0454c2380920c025d3c4bd174d308603188e0983f01941cb4b2d80322cb2604c4b318111dde083877697e712fc0228bf29837145c2c7857898332b0c2fb42138086084a60bc04b1391084e26082130349272610689c88d8b1b145844c15885e052c20e8151018e0304022837e982711740b44c11894613da607c445057a17da606c077181d302e1948c208f1b0b8c1ca477d8f4e1df4057878c82f7052c0a6817a8c6311743184bff892a157a5f0c05703552f7628b8b22976f052c0a6817891fb2edc47e4bd981da1c325dbc14b029a12040bd461f891a157a241c61f09052ebe334868d06152eb6171839e973305440a680e4972302bc0ac4b838a72151424f4b39861a038c59c451d8bde14742184b81824a04ac0114b7988120fda5afc1f5047d2d7617082e506fd2b762a18537093d2b162dc85bb093d2a3624784850b8529fe1ad8a6f06fd29ee21c8a4d158a11c253bc47501e61b0e31d86c294df130c33f8bd10c9b02ec0b14421884e10841fa42038c9a11c20ffc203051a07fa52dc24914dd237e23288df073d293615c80a902b126665268999064a296a537c1af0479298e242848d0abe1682120c37b072d08f612082a70479295e2a4837e948716a41e14a278b9e2a8a50dc7050c09070627681c0942307ac3644a03877e040a4fac56513e30b4422e860693b70d8405049c98982069233ac48f16f111b622085f6845308a432a867488230dd4208846c934f07ac100497788822a3218dc31b073125b62b18606881f103c1e546dd8c3a1ac229dc5470a76127a369c4590da50bb637e82ec8c67199c2c384110c661b724b5c3b90b9e0f2c37f860492af065c13849558aca181a36fc4bf17a106d60da827e8d4b192c35246d38b9e1812356c19704e51a2618b849e8d0f1594333c6df0c0d18ce34b8374844f19cc113463185a21814317ca8902d118a62d485c28c430aac10b4387887a16dc2fa42ed8b6e0c12136c6210e0908de317870881631ab43844093835e08e202ec6390ca5014e029805d00c601844b5405d80a625dc02f896c80a7014c02a805713e9014625d803d034900a61a18adc800702c4028805d134e000c012802b005a286c52b84bb17a1000e00180290722298c02e89a714de0ca404940b180a208dc05840d58b8616f412c8a1081630c7c02e89a714ae00b4049ca4300a200a41768a27000601744d3839114de298c26d868701da199c4e440518052000c058805d134e29ec19580d51436290c028802900ba269c0e48a27027e050450189f100da024a06ac05d134e29ec1368a630656133402b84a900560c1c06a868884db00a41c88002846f0d1453b411187562552028c029000601744d3805107223032028c00300520144058c39114c5024e07d84db00ba269c02a802916fa0f4c5c14051800600a40278a0d144d013e0378236805309b4027805d134e276c028802914ae00b408880810c5218c4319815302b6272404980b106da29ba136c04f00ba269c4ed80510052295c0168111010218a432c863304da011c50d84b3032509b602e89a70c6604fc0648a02822304444ed404f8052295c02e8c13134d00a6319805d134e276c0288a77173229ec0278a1b005600a4136811180ba04444d3404f809e289c319804914ee1b4c4e4805d134e276c26386c1070e2f441b18a63063e) (ReplayFast.packedGroup 6 0x9246904d75874a03da6b9c54d18dd34b61688d2c9ae302e40b14cb185a606bc168845d189232c41404d6f858e0ad26b6c4c30b8533e62808cf89a87085428b82958982155a12bc01d002e0392112c29504ae350c1124d6b8a4a0862236c2bd08d935a62d883bf04c9359e13082809acb09140d782d319bd2c6620a8b189ac709140d782d31575358600d800d0185357e18683549abb061c0c481de9ab7066405e82189ab300e40614d29890a15e268ec25f050533c638186d299bb169c2eb4229859a08a2650c4e1093d2e46226854917ad2b36226854906b634a24afc3b907911fde54389548c4b269c6508b90846b169c54685d6830b08d40c2446d9a0e18942364537801a0054043449b803a003c06143db80860104138417182e218520d9cd5319ba03120b8c7f70302052c30882c30bd60f6c0bf82d71566114468e8249159a34c420385430a6e163c60a817112be058c087810d19e2126c0d9495f8296056c6ac417185ae052c155825b047e257c00881709ab30ad413c81f5033a0312566c61107b61fdc0c0814b0bd605fc22885b90b7606ce2348aa704920b5c5668d2103662fc26abc9d71386039c4cb4d5584ea011c139417182e22a9c6494a7d82b629f26a9c013001203126a8c45d05a2059a6a7c0cb1a01304e1688c129a9b13e418783509a9715cc5e44d49818a058a69dc30d037f11940df4d2181c63482692c563019608f2690c573047933c60118c9303ea33c263fc1f513b52fde0c58189047526de31185848c5f27c4168845d0c5d25961388d410349257e160814b10aa08ec0d9849e8ab313042ac486f836608f2094c5750aee127a091c1290246008a42ac5ed18fd20ce020804304ed061604e8184903b257c4b280e701d626da326c44f058219323b5cbcf1782058a288c5a70a2216f21edc6151a3a05fc0c0861108a217ac160814b103a215412c82d5056a0f6c2038d310b3a14dc5fb81f9013a3494201886f015a26e21edc1810c2217ac0bf88551066114468e85b90b76052c16082d5156618543b582cf18c20f6a654c0b107ad0f6e43b876b05aa0964160814b0fee32d4690887d08b2173c36983b90e0a1a0c69d83db0baa32a269dc48d1a75348623482d5156634946908c971a8f0efc2184cb58582043c65a481d9a3a20726a2c0ad0a5e10ec3194d43835209fa552c5b5020a2a92344c39b07320d7c3444a7d9a8229f41384d4184e2131413a4d3f85aa0a0269ec46907320e540b78d209a7711a43fb885504b20b540db80d5050233f40fc84eb02d60d841cf4d3980ea04da69bc4c50b7906d616a81b498db0964636422981a608a268fc35b1a3d08a61148c7c9a6b0aec1c34d3381fe044a698c44d0a92101a697c01b022534b636987090caa30ea100cca10401120e0968cfc831f120c0c7413180da04c2695c065010d34a65eb837f1a4f01145a84a938aca0b3c5498954881f19043228a870d46103c30342ed820e0bb2692c467025a05d2691c4eb0bad11de05484769a4310b404f835f045d347e261837e9a3b184415f818108a2347468c84069a3b185430885bb0b720604228814b0fee065c2f582bf0a96092c10b818b03e605fc689849f09f615bc2d041158772116c08a4d1b83de091410b46e58dca1622319c3ab059e15943194157887e055a66bcbc10072335a68cc54b0c29345e06580f28b1718ec372858a82af041c0ab4d1580ca01a411c4d1388d22a9a134c2ab04d2085a688c2bf043209bc0b14d0f820e2a92686c11b1889342e15f81a11995338615f81a119c12e2e5e7803b171532c62e4811b1961342605581549a0f0af46134d058ac627c2681c5cf0c6134061878398991714ec645849e995f0b4422e8caf13e133fe12e85d693230c8c4c84cdf85a2337a67ec25904fd30b61d5837493a30af42228c2c9353325c5f5496592ca26a407689d099f7164c1cc495f92ca257c074897e99f313ec24f4cf7861a33d6232839499e70aac10a4cb988ca32e2678c2b5085a0282677c4451896041c6754a9b80ca33bc043464b89be175a176c2bd1536192c1764cef8016039223bcc3308ee03ba676c2cd19a933ae3528aa499d30b3c3694ce7992e096c15a4ce5857e0684087827099b702e466d4ce380ce04da670c0390429337e0f782391576032c2b18a8918253376006813699b70afc0ad80b3191209c266cc9b91302039c4e94cd78026030a66ac56518fa2a2654489f0836b04a40da411189660442669c5c90ac6180a668c45912a9333e5ad8bda999b091c0f78acc98b7151c62d4acd85ae2b32665c0b90429332605f8cc0838302fc2278bd6837f27841f94073838209f40df807307ed331e16981ef057e065c0d78217157616340ef4cc5855609e2114c56504512b362b98acc998717242b186089983065c1258218997f0c3c1a7431b8aee008c54c831a997b101c5628cbb83ee322a65cc42f07e532de186834e8bf717ec5538ac4996b06741384cb3861a0e62658cc4d195f2a240b34cad88d215cc0718bc8995706346444ca982360a0a653c5ef03e60ad263ec45d18f9321605f8c8495572aac3294c9781be325a652c4450bed2a660708a98953b053c12d8a9c9947111415e8ca302ad324e06e8c928c9b043c3264ca38c4a0c12650c66f0c8d327e04281e283470afc2a381a3043932762de82749937)))) (q (q (ReplayFast.packedGroup 6 0xe4c2b5856f071a163c0a6816f02d60ad4559815d089a2b343268bd716ba35dc64c415d88d606042ee8611058605340b78ab302d6037c6df82af08a205741738cbd1aed29f6211842d0729290e15e882092cb0cc4525485b829a31b23d3c04517a10e3e22a8472841311ac0bf8209071e11ac30885dd057e053423480df02de1e346738ab30302336c0ae4795932e27ec09d89e68f0b062c10b442f886a10cc43544038582326c6558d9a86f3265c09f89fa843710bc1fd4209841211ac1bc859d043618442ee82c30f0a11ac0c082c308d61024065814b02fe11a406c80df02de1e345598c9b02ba028c59e8cb504b2100c6e04785889a2b3453f8d3084370de4235821a8f071e146ce878282bb0b0c2f5818102fe114406c815d02c513fe09f89f687b7087c17c85db098609da0aec15d154e326a1bcc46b030211ac10483db0c9a0d6c22783790b42152430843db87b636cc160846b1b8a11440bf846901c6036406f878d1936058c59e819d196a079c0ee825909f62b421edc20907b60b04326835b089e0de42d085490a8a1b7c5b2815b15950f6e160846b02f6082420480cb07b617ac228817f08d2036406f816f0f1a2acc51a8c9b02c6028c53e825908050f6e16083db0f2a31dc27f4797897a2dc42af47958b4216cc27f43db87b62cf2316c4b7097609ca27fca35145a36844c089b906da03b43d34403880610963ca83a10f2d100e6b583ad10b50e3e235861105861774104840902f606040bf816b08a211a406c80df02de2a9c5598c9b1b250de62cc89b106fd0abe30882c308a2290c006810d17b108262358209055e1844161859d06f2105420385bb0a0a0d541a8840319ee0d6c27f830086f311ac5b68209055e14141ab82e9061a01c41c7838b05c609242ce846b0c220b0c0c0817f148636fc22880d902de003412d810d076e101c2da82711b5a0de4219885086f3115423886bb0d420f1c42842af8412141415783510b4211ac30884ff0a850abe23582090a0a168415786110a86093a157c19d03cd09a60258c6484373614126420992ca0afc6d18379082a11ac308854b080e16ec104835106020d6c0e0862d072908262358611057e152c20a84070b7216ec2ee859f09f209a410484250436025c5ef80c284370afc10d8c05054e0abc0f98c791a26007a212c2bf05c20c041ad8395084a31e41538217030e322a104c2bf082a101c2dd81c11a220c041a7846b041109a615f82688413100c0bf846501be05bc3c6820892cb32246d1837908d6370c1a882e10582105430885430b42101c1268d3d01c2036c4b24dc38b32368c1bc82c1082a11ac30884071a7a058c59e835b072a11a40bf4d3d8582052c135817f01c634f26d1c46b06f213fe27f8180997b003c0088c8785862a06562840689ff003c008841502960b040878163017201146a683510b3213fc5408cbd0c212a0600780111b6e11a469e8a81190d105620a8da286f30de46444c3788aa30da4b2ccab12c90de616083790b3a0c34187838f07160b8c2358dc508a2290c2038021158a32f428981f304992d960d28b649b1f11341bf4c9984b632625ffc48917fd150e2a1854906010de61bc8c8899330ab412e8c9897b32cf40b1437988d62db41bc4457858232ac13a8273030e326a1bcc4570582052c186846b1b1e16841ab8379097e0c041be8163021a0bbc171817f02de26a455988af111e2f6447d4d8f88ae0c34187838f07160b8c23585991766363a5b2c96516ca09da6c7c2c10c22290c2288407004204340b18ac518d6363a22bc46b16da043c160864d1b8616841ab845702c611446e2c46b0c21370e235838b071e0c34160800d0b32290e0a586111b7e114452184069b83265c0a089e69b7f052c30885dd08a210c26decb3b07e136ee0c3818903c536ce0c38db29b730674026461f890a187a6dbc00b001203926dac4bf0b4131e615f8c789b6706240ee4db194b22994195899698ef12fc17c4457897e31da101c2a5053609e20b3c4570406059a229c45308e1040e0b581028f0b0eb41d0878499cf053415f8ab3040a06846734daf898616f2632c2bf008a01246324dad830e07245fe8cfc9b57132c27b4da988060d5a662c31d091e0f0a59acb350432085c0208cc487d30fa426a4c8988d60602419c0ab0f5d082605982c102962acc419820919b520ce160814b1566322415a43db87b620cc5b284bd096e16826d3c48f090a16f26d2c54d0381368e20c83949b4328d44c0832f1459367e51e89b903fa28226cec3a90ff9221e21b84350866221a6cdc1630046105c0814d99884e0e7a6cbc9810282278a6cac2750b4e32726c9c9f7130204ec4f14d9180fe0eb419a4c9d9a8232726b5c3a914ed31d640782bb106d26de0098c748cdb19b44d34625815e14bc31247f7936e1c1a336c7f70cd92d1e37484dd168d329615e86430de630cc65280a31ad516fe26285be803f095c00f849e9b1f05841bf8b3c8263362c0984ccb8332332a506c31f1419363601c8b309b17006c00a80e498e72a9c6398430803f2cb400f80e49b130e441a642658b5e0992642c2c51909361e18b83f698fb0b3c63e4d8581c605fa6c1c12d188936060958d7f863201e26bec045167935ee1de84309af3354c5d04d7788ce052c4d4815b077e040c1568430962b13ac58a4d21835e) (q (ReplayFast.packedGroup 6 0x79446e8c8b11a224a2645c8dd17fa13cc0f284c705c217bc21682b30846106c0c38b1511a22e262f2800291bb2e2446e8423098e061c170841b0bde10b41598b1518db17944a34b8997fa13cc0f28c8b12361324475805518da2e243674c6d98da2df2645c91b0af608ec64589290afa24ac27285e5125d322e48d84c705c217bc21682b30846106c0c38b1509ce17944ad857d0005237619c83e091a7009c076808091a3167411d45df89d61752030c3711621014e03081d700a6177c3a785e500a521762cb88f2847717bc2f5823a8bbf075c5fe85e5113d15662f785eb0af615f4450823b841a1562029c06103ae0ab4154827f17fa17b4029823b1a46229a11dc5df09d608ea2efc2e30bde17b40c3849f098a1d3c46785df07c62172467c5e712b921762f684230852175c1fa474f827e235a029c2ad055209fc5fe80530e9d20a6195833112191d3e2f6874f0bae229a3a7c13f0bda175c46e405397fa014c446813f119d014e5fe805309ca229c11dc13f11b9014e5fe805300c2075c15682a904fe13c426481d717fa06b4334868d0bb20f4c11d88d3027e225a11dcbfd03560c7c11d832b07c20c2a11dc31f17fa227c19183e11125018615682a904fe2ff4211842903ca192c3a784c909f6137427083fb00c232ac4a3406180a60aa4156827f11f20ac4154823b00c2233c47983d51052159442e4061974619a4346806111a120a62e788288e9f061c15682a904fe2ff40f284bb0c9617bc2f6891b093e079464c842308520b8c1fd82ad055209fc65d8c8b0e9e229c4978325123932ee2828caa8e9f173c3a74cab8bd612043064c99855a0aa413f82e3084610a41fd874f0b9e251a645c2ad055209fc3a64c7f913a249419289148c9717b43254c7b922a0cb449a4c6d863e0f82366c34107ca1b32632c5e512112ff60ea81d90bd624042f38907098a17945648908920b139c482491b8bde17b40c382e1098e127a185c927122e0c9444f4307894e129448d406180c20f54185400186420dac256830700022c4228ac57f0a2a07f429a419589660652594c6630cf12c0e1058b02959b136c59442f188aa2b320cac19505e12f662258162975b0b4436943dd8b9e0f720c2c18507312dfe1678c3696e3110c6844b65848e331a5aec0db18fd15d62ba8cba84831194120496b88b225aa59dc06d17f92bee5b68b7e95f3115457d847095030f941ed4a439a5a1f123f0c98b065a26723c2c2730cfe09c20acc2b902b11e0e15c8a428e1b3154409415d88d605740bf45fb88460e5a2a1c9770f1514366d9850c89df108c20fc42d0735106623283f287ff107c6cc43db80ea0c72134c01300120302104c4ef093d067e02282fc830b317418e415d8412067c235815d030a165c15f858f055e15ac2b78469029a1774308870d04af2db43734185830a08242cb819f057e163c157856b0ade11a40a6846b0bba1844540870d0bf6114412b81970f09061610485930b2e11ac0cf858f0ade15ac1ab8469029a0afc15785dd0c221c342fd844d0309093e13482fa8447127c0f98c8a841311ac104840902ba0e640ae8469179208241ed819f08d618442ee814d049e0ffc12582470e5a1e0c5348a6513ae265c5128a4b04460cc43f043ff9912067c235861108a2152c59a8d11016605742348bc91772365a127c54b057e167c270839b055e10641af870c841311ac0ae819f08d22f24680839907361064216835f057e11a40a686110a962cd43868cbd0b760abc180859f049d071e242831c833f0574235819f0a8611ac0ae819f07fe163c234839b084e2eb41cc86110bf208240c484ef00ee071c56e82ff19210826235815d033e0ffc234858f179216742cc81e504110ffe2c7846907360d7c5e48bad0b3234041ff83570a87163c5b6839887ff12fc2af85f90586150c360800f009231ec56e419f82ba11a40cf859707360d7c2168419175a167c0a6846b0c220b0c59a85bb0b722be459d85fb0d1234041ff4b3b829a36ec55982d704992be60ae8469033e165c5e4859f08d62be40c04b358586101a57cc46907360d841af842d08320e645d6814d0582184420385bb0b722be459a8c4505ae0bfc03a8ab319361a240b186ed15ce06ca59ac2c1049a1cb40f18a8f04de352257cc3571a0232f41804acd95f211ca565c361072d29fe152829b04e51cb613e8c3d0dd908261ed8a3b130228b419887ee833f057423582091b661cb42c985730ade15ac0f2819f08d2053430885dd0bf61c3420b86e705c601dc59181c716763242396c2091b6611a40a6815d08d60e6c1cc85a1083210b41af84e10c221c361618a7e841308242b5856f08d2057423586110e1a114422680c7103a1e02386c46b0c220b0c2ee814d080e17ec0c5885b0e590826234815d07360e642d08419085a0d7c2708469029a057423586110586082420385bb0bf6143419f8cd90e192a06161856b0ade0d6c2268d311b1e347c65e8bd094ff17ec20347858f0628d2173c01b001a0312104cbc907360e641af836109c232f406241858d8218820aec46b0412163c1c6856f0ad60e4c0ae82bf0b2e0614157c1870f09095e15f8b34830b06040c2861082fb1144203415d84120e4c2b5856f071a15cc2c7846b0c220b0c0ae825702fa06166df845105ce2a020aec46b0c220b0c2ee8209030a) (ReplayFast.packedGroup 6 0x17b421185eb08521cdc105849f07e20ff40894001918a0b6c13780530bde17b42f58187000200d409c84ad034a12ec0d3836b0ffa202439b87331622127c33e84c909ba137c27c88070afe149c4ad85cb0c35069e0d284bb02720004462826f00a6061c64585ef0bda17ac49e8669078a223440687390a56127c27c880a834b04e40008035118a09bc02985eb034a13140f284cd034e24f41e2880d100614ac50c41a797ce2afc0d341e5926e25341b583c51005069609c84ad000200d4462826f00a617bc2f681a503ca24dc1b587371622201c33e857f0cc6252c591867911dd07960d28139118a014c0f2836b0b06201a0f2c4cd027212b40008035118a0b6c13780530bde17b42f5818711f628142c088b50afa0dc4030893b10121cdc399867d0a4e127c30d84e50b9624fa0d2c139095a000401a826f0bda17ac2bd81a5099a13dc50c86d1078a2b1c5f381e4834b15ec09c84ad000200d4462830304de014c2f68187126e0dac3fe873716220d44340803d0dae06940fd8bc718c2252a2c0c4ad099a13dc3688ac717ce018445a41398002231413785ef0bda17ac09c89390982155c2bd8599126e133450c83c503cb16f449e413980022314137805311a207942c08139078a1ffc39c8787111625223c3c0530bde17b42f581870426130445b849f09f2155a2c0c10500a60a8c20d80a306da058c40181070f59079646288d10002014c266878706da2a0c4018581078a241c4ac81e512a51e1e00088c511a21334137805302720f144018a1907561e1a400cb2314f9082e2e78804834f13342c18a148273014c4a982131175044e27c860c8003014c0d38047118a0c0c13780010272082c45a880106a21ff41b8811312712006029862b127a17ac3ee889912711f7625d85ef0bd616642ab420b80a6084c49c820b11f519a62f587ff0b6e2002105c8c5060609bc02985eb140a082c25d835110021ff429987dc82730004462805311f619a445a820b027119a600088c5034e19a449c80530c5624f42f5889986e2223640485b71005018601880608cd3014c0238113939223ea000c1a700020dac1b686690225222e25d8053111622e2334c04700a612ec334821311172814481466980a622e44e488ae82270db41b580530c56044c334888b00a6084c450813f17262362089c053008e0c0c1a8888d0a6e044a446c36d00a618ac0ad888b9176179c45b4001918a014c40188c500a617ac40485b700011f9e2168423183e021a000c1a700a623142f5826f0c5617bc3f3894d099a00044a982130982155c45d857b1505000625384cd0b0613dc36886cf158e2c2c00047ed860629f23f3c0530e6e17bc2f682a9055a061c25d849f09c6137c14087ec834f231446187e70bda17ac2de88c3060609bc02985ef0bda0a8c156818704ea1f940d38011007a010c24f888b06a222a460584dd11951f9e02982a3055a13046a088c906d61f9a137c31f111a233410f826f11320ca4192891091332264190889284df223418f88cd043e09bc44b890d065e2482466c31f07c22316029842d08360e04109837e905320a444b83231125230658d889906562482446c31f0cd3014c0474559922a2494190893484df09bc1f3831f0ab20f8448b45c587ce24022c8c053085a106c60b8b0307091566137831f07c208ee2f689150bca08ec48e426f84de0cb4198831f00a62d8c44c426f80a60f9c137889f063e2d8a1f3c18709760c1a137c32f126d08260168be6839317bc2f682e30411014e02981c917fa223c02981c9039a24042f3805304de251409f88db0bca25741f3855884df014c2c8826f028204fc46288c115da17944664591898a17b42f585c48ab317b4276c4ed0ba90f8e2f6823a86fb17b4691423b89d60f8c2ea41e58b2208ea029c55903ca014c2f785ed030e22341be82e3093e13144a6866907de1752334c5e3129d0df62ac81e5111a246c4778bfd124e0c2c1be85ed0baa0f4c334488d86fa13ac2728a7c8b7f0f9c4a0437d83ca15641be894f0bda17ac2f1894d0b7e09bc3a6c141118d15662ac84fb0d1b17ac3074559830e12ec18381d706fa014c5fe85ef0bda246c24f88f90ab20c943468909055a0aa41408b95111a14143a6488d995623b2346c559064a17b42ea83d307ce23b4334ca0b159915662f688e909b6156448e85d507a60f9c63f867916f62f822acc8e909b61364334868d00ae173c0d5832912210df60f28bfd113e075c44743078bde17b41718ca083cb014c5fe84f303ca0df4183888d0ab2224a2efc04304162cf22accbfd0ab2225c44e83e511ba17b42ef4559899e2ff419185e5114e238450a85e7113a156445283e7170e228a470c32300c62dda468c4c519150c1e1be80530bda17ac2f285e71a6e0c1a467c2e316290c1e2f68307128a257447a83e70b4601542ea895909d624b4470893c894b179c4a2437d898e17b42f5837d0bce16f447a437d894a234448d84c70bda17ac46784e50b7a131c025830106fa179c49e437d86562eec36785e712b216046058b7d11760df44a948cf91a2129460888cf098e322e2f685eb0b7930461958b94894b23442638bfd0bda17ac44685bd12362ff445284a50bca22644538c1109ca228a468c4c705c22ff42f7842d0566108c20d818711a2225c58a88dd8bca229a468cbfd09e6))) (q (ReplayFast.packedGroup 6 0xf8e53389c706da294a11dc183096600dc36e42098b6e10f44b54011802237142518455047611c421a82090eb508ee24b871b07c608ea251c46b0c290f8e35c8a8b08ca11a41f1449788d62f321f1c72b07c61d92248c45512a9082e22a820a88df1b0c23743e78572055a1f1c2d118750f562978a3c876b3064620434585620d121d9c3270666261a040cab512ed0046040848100210d1600082168663041c5b8430b90520c2a195c2b90c490b960a089de85c70d9c5fa42e186562622159c46f0d321af20b3c12102cd08262268208852b152c62c426f8592058a11dc5eb02961144553420b875211ca078c11b027605d406580f084130b941708a568023082c00885930411082e104846105c60b941cb8497092211fc2bc80e30c1e17ac553814b02f1004617182e1069a00443aa405380a628c200cc45f07e50046008831f003202241054213971e0f220cac0370329082e17182e10416262c4c98321132d082e17182e104160ca41978a4684170b8c1708a4b064a2962104c4610f19079619889908393096415f8956834f091c60241a58c8a1a8c1e440818e2605c43a440778b6a0414651406180723202029ca4107aa27da028cd2f0181012e6978bb8806b12a427b402d897a17e45a74027807e2a52001c5171a52155a000c00300021b042c888fa800700b40018027006a171447c40358006009c47c8001098e0b842f7842d0566108c20d8187162a3192001c0270006000426382e100a617bc21682b30846106c0c38c1712520f9c58a8b891291009e0008035060617bc00082e10bda131c400888f034e009c2bd800304de240c0f2836311ce15ec2f5869b08d61832013c001123609bc013804b034e240447385ff0d161a741da88ff06c60d1410f404b8606069444f40278096223c001805304de015c0288061034e02040138076834f000c02980ed00ef240c10988ae80c32ca431340518006014c47888f30426302c456404b8002246c2728c648007000c030888f005b149c000805300961f9a001c02d00f6000448d805100c217140d283550005018601a800080a300b403d8001123613cc001830f06a900b6000802d006b1644360402d8002246c01684e900060ce4264826f006a160c25184f70d9e2c2c47c85ff11cd00d60008003068a2402016c00100060ce453e400387c200060298001005a303403b84ef00020f9c4808187000200b40e484c500a6000c1f3805100f6082c462826f11ee0dac48387fd0bc20d5c1f18908805b00b447b820b000609bc028800107ce00b4480858304122b1c3688294805b000c00083e700a2082c1378035122e00b4256836b16221a0434e80610bd60ecc1da846b0af6184a030c00107ce014410588c501d603b445e85df116d00d601a823b000100d613780510006082c2c18209158e1b445be836b118a014c4038a1509962172001c00107ce0b8c2f785ed030e00d44a4800312a2139c24f84c50bce254a001c035120600d4000800311e2014c60685630459000e01a820b000624641b688b900a200b4462826f164222fc2ef8902806b000c10588c500a6084c01a806106da22ba030c8c50b01000e46285bd00020f9c462855f00a200b403d800107ce082c0308357118a09bc2538b050cfa2b1c33186d1000607942f2857b1b55000e028800311e2133c02a81ac800700040c381c9098a0f8c4a985e100050186462826f00a61ff2000c8c500020184494803511f10186000890d00c2082c028807b06a223141378053011b0dac3fe406180a20004486802d041623141378053030e12ec0308929095a0dac58886810dae069c0fd84cd125602342bd86e8899b15fc5e341a780022434105806112520dac028802d04de12b4588867d0cc612ec02985ef0bda061c6018011093e137c271892f09b223aa046c5ef0bda137424f85930ee9018646287dc80a3000404683e711f2023400083e7112e01440fd890d0976082c462826f00a617bc2168423030e00d45028929116612b41b580610d021b5c266857b0afe069c49544cd8bde17b45e3892b09ba16543ba849e811b0004029808d112e00f43f3408d918a13342be808d114200d444745e585c623142f785ed030e130401a8905093d16f648c8581806a23da046c08d11a20b8c2f7842d0566108c20d81871286251426085e1162a251a046c06b007a014c046457d899a23142afc949006a2402266c053099a157a277c701045b08b4277408d868202322afc55f05c617bc2f68187113e228c273849f098a22942f088a707c622722afc20b0afe149c44f88930996223c2af8a831111157e2b188c50bbe13ba293c053099b00f45f4429596fa239a105c00112420f9c49b820b000224841f3893705c617bc21682b30846106c0c384c5162a179449f420b927a178449f83e3126907962f785eb0529069e26e81398af208cc1cb404f885a17ea01ac5ef0bd61304106855e8003000446285ef0bd600d448c84c10aae163c3f64035800200d448b84a3099a09bc488858309ee1b3c1818053085a108c59487ed11d2013c1cb40358002231413780530bde17b42f581870976069c09c8035123a137c24f873d0e6e14ac39d41a7860617bc2f68731093e069626e8a7c806b061c0298001097624444628303006a0dbc4588a0511ed04e618181138b2629f201ac5c90bde) (q (ReplayFast.packedGroup 6 0xdfc111430b89260c2a158c0df1b010aa615882a8871f098429142af859207142aa80bf190a18ac631429583de35ca0c4c5eb1add05ee05589d082e7028c05f89d10e2d0586163821c82830b1c14a40178b8a17ac0b082c7002e05ec5594017871e05b40b781730b0217fc0b082c7001e062c00b81870a960874157824b0b2e126c0c4815b010e1cd41d4814089372f2424d45ff8b8a1d9a0c4c2c70316061c2aa80bf043905860c4800f003a030406285810a9205845ef815f02b6127430684968bbf05740b84189831216062e2861483132e440c4838f8b8a05fa0c4c61b071e17fc0c481870bbe160416b82510b3e078a30dc5c5030217fc12685c517ca16021c7c5c500f61d5c1c781710e8d0e3e21a83a90c3603dc31c86bd071d186e056873e8bff003c00b8021010e17fa306c18d030e2f522ffc5c5030205fc2c0816f103917ee1fe8c56899b0c3426645c58c16177c2c0817705961714169874a8bcb0b0c42d45df82f205342f585df15660b0c3a245df82f20b543a545c58e861c3c3b68cd50e4d16fe3fb89f08b5f06340c382bf04e1120e16a848280ef09cc03b827087ab304c69289f084530b045ec40219b6635740c4818b031a16fc3a8850506960d0c3a580210b9208a40498b4d019605ac318872684531db439f8499091606240c6874303d608a416a846904fe05ac2e0855b07aa1d5a114c70f04521c9a010c189002e063400e82850b5e0a0401082d501ca13322dfcdb3001e005c5d5426f88a209ba010c189002e00840c681331a7e04da2dec557055d16be0c4818d139d129632186f3094916560a981788b2305940bc4583876e0f2214ac247052916060a585eb05922aca11cc1af15cd050611c896f0282277211cc13d027e259a116c23f045a08e2237c46f01e915fe02b84c909ba0d322bec23f17ee0ab22afc0130012030a2acc465061a170229dc55518dd149e2928bd68a1b158c1cd44f7837e0e6408d8563195d13a636180f489cf0efc09283f489c7006c00a801089b311442aa80bf17ad06b61868418822b07bc05980db13b501560908114805700ac02a86c50359133e26f85af00ad13364f085c68993145c2738056896310cc238449f88ba127a256c6410de21292254c2f501760e02252cc33181e028c2928c50893f0b445458a871826181c065856318a511de0228bf30602115e26184068023004422b4423802231e2111c0110445107e0088c8688070044201441b8022326a091c011024504a60088128876b0044344437f802231821bec01113510cee0088a988637004464b430b80220c6a156c01119250aa60088bf0845b00445ee41dd802214ea0e7c011184104e60088b808227004456e408d80222e0a045c0111589017e0088b3a80b7004459740578022127a011c0110045013e21b83b4806b010419d402f970a00ba019c03f05f500be019802f009e31b417f88d5027e00d2027c5ed084610a436c8c6c806b22740e788fe806700bc01984d911fe00bc27980010066078c01a868d0b3a250c216841b094a19fc49a891506fe023201ac02f09e6000401981e305460ab413887e4806700bc000842d0846106c2f5842900f61a34027859d011e092c02d8057019601945e98af315ae0e1401988ab000a23941b7877d110a208c23b87c280671a340278057005e016c0328bd315e623b4267857b095200d43688659083610b42ce8385006600940c9403385f600cc0c940578d1a015c027405b98f600fc56980578846165c20f404f800200bc2798b32805f00bc027859f0d19013e01785ef0bda013c02b88ff1956017c447805b11f5017e0088db319f1016e3f2832f065223dc5d988f880af004400085ef0bda0a8c156862d00ae0c1c24f84e300b60774287405b89f6044a02bc4930a19013e0178b6b0bd6013c2c9860e809f013c5c28057055a0aa414082ff14f9015e3258067084617ac2148b07001a003c09b83f1011e1324307404f970a0aa4156804f0c962dac13f404f8852108c1fa8029009e0194044803b007e000415682a304e20aa414185591075013e211842907ea00a4027402f92020004471805b113e00ac01788ef00aa015c266805f129e2e8c33286590962253449b832f09d2245a02fc2ff0e9d015e02d802f0002078c15482ad095a253c02b82ff04fe1faa02bc05b005e00040f184ad129e17bc216842314fa165c2728138805f227c3a7802f0dda0f944a0402f913e00bc00082a3055a015c3a6867f04e62b9202bc0fb0e9900be44f892700ae245c1858141118e00bc5c988b6805f00044718937005e2c74469405b80be1a1400088e311de2c1c006803b007e231c48b8c090cae198c0458ce30b7e253c5d1806300b6249c45e86cd1281022e47782a9055a0a0433c82ff124d017e00088e305460aa415688d7045a09cc138867f0076245c04584b3006e09fc477805f0326195c3318ba30cf2253c1be8926845b1a1415482ad04fe20e20e7c1cf15c608b2277c0890076058a274c5ed0bd636ba26cc89d066624d2266c8c1126e227c1948926845b08b460644cb95a61702264c501060d044e089850e898f01ac5d044bd890a1752256c2a9055a172414087ea82ab041c0aa44a783de0b4c5db82b4853f0aac14f8270892f2fcc6b6840684f7003413d43e387c6125c4e1836b137d125e1b783711495) (ReplayFast.packedGroup 6 0x21fc3ea879f19da20c214ac2e9078d082e0bb80a7814e21f2067c2470529029e3cf8881086e05fc0538613195a3334436881b075225dc29980ad0df21bec34c86b50821029e30b883102fe22040c084690f3e115416780a705762844436844f019e0eb44318843089e082c292804e841710dc5ef82f315f2158c068c6b307f20572067c43708e60e7435d86bd0ac61bcc31c8bc90bee032c2928c6901e5029e42180b1059e115440d8da510da082c35c8a870c0a10dc1d4839d0ad2159c35e86390d761bcc350876104b603d407b80cf01a2029c43a85b7162614c41b883c70b4a0eec36e425b80f6177a081c24703de0b1416b814d18b621546858139047e15f40868a9d04b610a408143d595162a1c1ea81af10a513260b9851480ef0afc0cb825900ed10ce52d8137036603ec13743c9870e2b0c25842df84b232c2147c1ef05a6192466f8855051e06f40b942af83de0abc122853a85bb0c7400a83c281630f2422a80b108720b7c16e814517e910360fa812287a30ef4648433588ce044c0ba42db861a181c30285630b920f4216cc4df05661422109c2c9042629bc264826e816b02d405d801c856712dc25a817c838f07ac00f40b1879202c43af843708aa103423840b1838e1d8c05887728427012433f86df02f902c6058810507921154109875e816302c41e4845504de028c16c876f05661d6438883b1066a29dc16d875285b302c41e4826f01460b2422a82b30eb234c42da82d908661d7a16cc2d905be11c435d86a1078e1d7a159c2b30e21084e16c82df0866084c258457f8632237a264cbf302f9100626a83fa85b7032c2ac4293877e04940868af4816302c439284010e1602c43928455038e0b6416f82db05ba2fd42388293028e1af457c87150d26158c6c8871d0afe1acc48f83a90e3d1006219872087b310cc5cf8470838f071c3af42b385b20b7421a83a90565071e0e383c981621da21a0c2c908a211dc137804918460c0425f817c838f11641e980b105b20b6c21984c9038e244c485840106820f2444841c7899210cc22c83d301620b6c1ec84011246071c1e4889a87b31324219845905b60ce41e4c47105b20b7c16d86b90d761a9c35083d902760f2219cc33912460d1c44a433986720cf444d41c780d6071c1fc44c98866116416f82dd17e90ace1598372881b1aec35082d905be1032058c48101610f3e18c8088816302c43a983cf0eb213241d28710879f17fc3b7860b0ee60b6416f875f0b6e10f41e783c70e321a7c0bb849f0e5117fe05887530e220ebc264c711016213243a945c586b6111c0a68461188a038c62985c10aee0f6c1f585bd805e10c22d7c5db0a162f62264c2d905b6292c52c8b0f0991149e17d82f90012071a19ac07f05b20b6c07b83350d2218da264c07f132d0bde34a86e2837f0c3420c8cb9037e0ef41df85931b1208f417b818a88b71aa41ec40b181621c42222c6a502ad0f3e22282d905be312c08386450d4616dc1e740b189921dcc058872902ee116c38c44c981621ca426485af0c8a1a8c3af82d905be10fc29345af8ebe16bc19887588b5f1124623874102aa16062aa8c68899305dc38c40b18902132405887628993117416881698992032c0b486310caa17243848d05061a0f465e58cf681630b6c05883d088b70bb43af43d1828e0b7c16e845b0c321aa41e8457f861a1c8a27bc52b181d132618684f6816313240588bac8a4f041c1e4440d8b6e10f41e343d185be0b6c09083d8879b0f3420683d0830f061c0ba417182e21e82291c259196a06d400e451583de0a7412f8217099e010c00e420b8882082a264c40d081612762e783d6893314f4010407180e21baa249c449080d0d2601f83491361012e020804a89170914049441f886a082a20dc1ef0485100e230852883ab07545ba400f801e13221dac00f0afd0c1e00783068447003c1114393801e107a1bfc00f08050df60078c728677003c20d431b801e233a091c00f024504a60078128855b003c1da423d801e0dfa0eec00f06f9073e007833a8317003c18d4187801e0ab20b9c00f03b904e600781ce8227003c09c408d801e044a045c00f0119017e007808a80af003c02f4023801e1ada010c00f00ad00760078022802f003c28b84e5072631ca007c23d0e8a005c007872f0042062c0c38a850a9a1cbc0c5800f00422aa400e8bb90b5d005e007872f004205cc00b800f0932122c16280bf0b79005e00b872e82e7003c397802103162aa43a2401f859e2a4200bc7450eda1c3c00b87710e2e003c0c58187003e11b45548a850eae14940b9400f801e124c124872e892708f4307401f8e2e1cfc3b6870f15421dc2007c23d0c1e003c125872e801f1c3c39f82510b2e003c11e8515093a122c24c8493003e11e43a1877114222f243ab400f801e00742c085230e1e1cfc3a18767142205dc3ab87170182111c29386fc8b0308f43b8452388d61456308823d802e1c3a0cdc19b1a3506c60d880e1047901662268406800f03e402c800689cf17e45d344e384be280a267c247156105f6164817c83230dbc25781910cb614521eec45907b912a622784a882ab10fc0aa41e5865a07920c6c18d099d126e01d8bda868b119c27342a9801a138a151c2a705510a3e1518344844b0a3c11241b3936e06ca1dac4650769093e63b824e8447))))) (q (q (q (ReplayFast.packedGroup 6 0x6841628163082e0a4c23383f307ea06b418b824f009a023c2918cff06fd095e23382c502c630f40ba82a5054e276c12b837f858a058c20b826f07e60fd418c851106fe068413c42cb858a09bc0818187046a06841658c62856309ac235817f005a0a4c233810f030e0eb420481dd054e1844149810f0316276c19d82c5021219842dc8215043a152c11d8253010606e415843bb8b6e0f2a1d6c46b02fe00b4149810f031611ac0bf846704d600b461e8175054e276c19d831907ee0fcc1ff83bd156d0e3618984fd0699093e1628a6f049d062602d818885c326640f282e114890b2e5d3827684d700b4235817f05260b2c095816d04d61842001c5790006070a1bbc2cf104d0286095811300b60282135c14b04de043c084805b04d60622165c0b305950dd60c583bf09aa10621a9cae500760d4a0c3c2d7030d00b6235802d09b236943094365825605ac089834580b62b6a016c42f00590b2e05c8112846b07bc1228364845f00ec13741c383e60872016c02d1b8905062138cf6805b11ac0bf8467021200b40a08c3d046a070c11782ca838700241a2414182122a340bf814108a217ac233814b02de05ac06f81c3068a062c1df84d507f608d41b9c25f04fd0d160848341017209bc5e780470c2a17e410c859f15f60f8c3f8402d88d60424233802d187a08d41b9822f877e0494117834486e711ac084802d187a08d41b982cb822e0ddc137856301662be41658334805b042422885eb08ce052c0b58375077e10c426a838d07f60fcc01684090c2a141412585a086ef045c13780b3003a044c2bf437583160dce30a854b049602e40cc821886cb0b14665414183de0b5c0a58109028206242d5812518890abe06782ae84b702cc1b24141858a052c0f782d3028e18542a5814102fa13142e1422f96da0fea0d8c25f0311042668c817c81fb07bc123821481eb016c15a40ef832e2aa410c85f9192903461d58686812b006c07e822e808701f4021860b0129029e6938bde812b0254021807d0f3e029c3de817901de034441840ef8892053423185eb06b610c462280e305ae04042e08d39078616b42d88281035e1fd2068c449029a118c068881b015217ac43a82b9020e10fc0aa86470c8a19bc3518109134d03462f585551872028c43a8107087e055435280ee814f010c3cf81770faa21fc421885319da20c416f87f4812b03d43ea80d10f3e21fc43683ab008606c440d80ad0a5e02543de844318aa1b2c32380cb0d32188c1ba835908c214342c3409581ea1f5403e804301a20b44436887f0f3e06c440d852f08ba0eac3338563015a025406584610892029c429886307360e64680836106be0c4442182c904b20b7c19d805f0726320c13741b190a635943fa40f581a221fc3cf804310da05dc3de80ab0756120407a80c7138503d60a6884300fa17ac324885281a31e7c41880d110fe33b43ea40d190fe20c403e804310da1e7c06887bd0656206c16384430156159416786330a4a124c2da8875020e103c0aa40d182ee010e021887c819b15240be82c9029611345eb835b08d22f7c2d484c3047a034424b40438f3e1154021881b019a29ec3de40cd80fa0b2430a80cd1a6216d42a4845117be0ba40bf835b08aa11a46df8875076e0f62066c79f10da010c20f87f50d72185403e80cd0ae609240d883d50faa038c2198c44819b1e7c1d480431036107c35e86390fea1aec34b80ad086a1854418817f019a03dc07982cf08d2218c03d80cb073a14142b1839b06b20dcc1748da88087115430a807d0a96010c3de843908e2210c35d864310ea05540518cc10fe9010e03e84d90c2a01f42a5817d02960b1c2f5885301ea05040f784cf05a6192402184c5180e051c09c8d6281eb1e7c436841f0d7a18e435c8a8b086a214c1d48831059e31f457c87d50ac6210c03e86150a9605f416385eb0f3e057410585b90b76096c04782231a9e03d21b5cb5d00390d9605c801c851f16b408083c28477154429f80208417065c12c885b053e06d467281f1021a00720ffc061166107b615d83c880fb01f4440418f85e62f7a0a3c5ed15d102c629a86d7028d001e0588006828f02c4357411f98a21b7c56a411d8a5630b2084c52501df0d6c5ef843105d2160a066c07f1ae901f603e87bd05da21d2053c07f075e13d42c580f6812b2aac609407d814e0eb403e820b1b4a206c15d87d5093e1bc41c3887480fb0eb410580a700fa02c43cf87d508ba21b4220814708c215cc04a881b12ee14cc05686f10df22a2c543866f0d32354460989f1189a047408f80cb019a13441cd835906ee104c0ff86c90b4a07b411d40958faa052c162824710860a3c429407d841621b4058879f10621f540698441028e1d8422e8c7d0c62193c329865510a6172c2e686a10de61c244f88567031e10dc2fa85f3051a14c41b2836b06de1ac430c809500fa21d405883cd0776042430e407d8c72034c03e80ee886f16dc43a418f8162210c12c8a11103611043b087f5032e1ab400285b50be614c40c743ad814e082c1d6843710fe1f54296853b093e1bc2296c5250a5a070440d453b88c221d421e85f710860aec326881b017e32140e0811515aa0cec36f80e10622170221bc0a709021e7c43f886d075621fc436852b10ea10462db83c794ce139c53540c580c2031459e8a16875b) (q (ReplayFast.packedGroup 6 0xaa40ee87f28553096465a8123189107762e78d0d154503c60818c8900f208fc347841f0d7a18e435d86a10d721a9c54383a90006010c22a843505e20b5412c82ab015a11a419a882f0fbe173c55183b9196a046c07881dd152e16d41544335883e1ae45438ce8855733a4407423f8006010c03c868f047e20e469087e280f3000c0218455086a008c3bf84710d721a9c3ce85cf1546343403c420b8f1631543bd41818826045a081c46b0c2a060420f86b9150e32240018043086a1a3c155810305e237142f5820b19d21f7a178c5cf06ee30da11fc41f0d722a1c11f42ab8302107c35c8a870d1e33340018043047f33a44124181991210d4001804308d618542e780230efe01e4081879082cf0dbc4b1402385a2059a001c00300461a3c6c1884e8007128c00183a90d1e008c6c18b390849000e1bf868f073a008c00188390fd2038c124845105e206042b6858f0725060616b823f16be0aac65a83348007000c21a845508e61aec3798180873b000c1fd837f8d1e360c01142f1849215c443742e38aea008214cc5430f4909861698b26812706bc5568092800300041304239828a0a64526421b9b7a1062105c2c504150476220811c801f19d400741ed867a2c3a0b7c065178105760f7848a82830b4c11c40958a2e0ed2046c0cb17de313a027ccb3079e1394266402380460234001845502820ea43d2878b057614cc02740238d1e07b43cd84550006205c53d87b9004617ac0b782d5187a02540ae883e83db02341d083a9086a119c3c78799059e0c3457c80790f26158c2e4812d0435008e046802303da20b4438845509221c2435a84b110d507b61d387a2830321644bb8812811b1a3c0468dc4828321cc40b81ed10d50236046882d086a115423986bd0c72000c407878f06fe05ba046c467029a11ac0b7812d187a0604217846b0c2a114406585eb011a1e6c22a82cf073a0bc423785630b9201fc200814110bd023622885eb08aa0b3c1ce82f10ac617242008341077a109c1db8cf5062e0f7c046893114960b8c53343ff815e1e2a1fdc4750d76190c1fd884e86ff02b41bf43fb8e1a1ed21f8c1071081068e67d836482ff08bc580416f88d605fc0b7800308d6068c06c80df094605743088b6703020ac619d826e834705bc0d1830d08d6128c1cc86e70c2215bc2c7856b072505be235817f034611ac2ee800307e2128c3088181029a0c340b5816f068202541a885990561025622882c9029a11941178b67031609bc131835f01290fc60d1830d08ca11ac1f881810c2218541cc89e10b1e10cc1fd43f183460c3423585dd08ca000c092861507320e5c2c7856b06c20fc430841a388d605fc251846b07fe20e40ae86110346037c044822f0301068e0c08409045e068c044422f807208ba158c46508a205f415984c5084e0e2c15883fa898b11943144433968205f21ffc12b094611ac41c815d0c2202245f1803904de06021f8c1f903020534164817d0b562dca007cb49001d09860f7826080d313841f84011832e317c21981df00d2004405983fe892f29e4539443380760a7c6704265807e0c0207ac26501e90f3e1868465086632cc4f08bed079d10de4e980eb13010fde21b83f6889b0c4c28442618376098447e82b484c309840de84c881432fac092833506c20282189c31309be0fda21cc355069e12e437441a380d611941c083bd034510de1de85d683e70aac0f982830ba200821c7c3bd071d10ce18686e6885b0d3c1aa80450a060c02211c12709c50e3e2e8838e84cf0d341338354882f0c5c26e8cf484cf00fc13343b188560ec2209c14f15b1103e28c8c5c87ff065c64a8aa887b3157c5d043d593c604f44fb43cf8a3a15e21e4cb3f00da0c641fb43b1885235a415a43ad885a33dc0174381835a0f3c20c437f9a2e30f21b2c34d007e0d521a2c263039d0b2e11e83170a510ac626f8cdc854b0c3465c4293889a0e4a0dfc3e10431044e1868465037e044c06c8aca84f300fc4f9426b87120dea039c18b00e5098e0a78d468007000c644407380e602dc00e425786aa0d3c127c4b906010686642844f017e0d6c0d0422384c6280a10ec12f024e007210ac19704962a12084c8490b6e2102011c3b1075221c2001c0030f2211ac0bf80031b8a17ac0a5846b021216e42dd879305aa04b40118972837305ac0df407996fe1e3a039c345003900b60f782450429000e162846b02fe119c0168293000602fc642864d06ca088c0ba82a715b60cec03c831900e501e62aa81c50cc20872039c003190a00b405f822308d605fc23382930c9a0d940ba82a715b60cec61e8187058a06e40cb824f0812023c0398078849f000c1118558837305fc2338175054e087410a854d0aa6150412981b900f2020c5bc8ac914fd06e60dc8b2d14fe0ef42d383fa844700b4001864d08d605fc149818a83430e046148384800711ac0bf802d05260b14135800302b602cc05c801d0316077418c82a5034204242dc85bb0c2a08f41cc41a388122de41f98ab707fd068618c8467193a36541de83fa804709642e98422800709ac235817f005a0a4c23382c5056209bc0b18887082e0b2c12b80cb02de062c06c81a1049e2db41fd841509ca000c2b581a3055609e4011804d00f6088c1d483fb0b922dfc416422389d211d20d1c2c5029621540d18222849f) (ReplayFast.packedGroup 6 0x312404e848d03f102e62518481017202cc3e785eb0946182c433883d0586213461e885b0176128c22480930b8a0164638851b014d02ee04987b710c2041c3cc885f18620eac4e1804b13cd02e6434886101260bb43db40b38b22024e05988670126128c0a5802f08d605dc3e7835b08c21e642278ced1a5a183c41588630426098c05d40b38946024c0d0881502ee1f3c3058869093e1bc469a88608127128c04980431a5a0462049c4a301e6219c049860b10d1024e42f8441094611843cc80931056284440a82c502ee1f3c4268c7d01a6193c318862f10c216bc37985c90ac616dc2f9852509020f8c05c80b3184a08742104093894605dc25180f310ce217c30587cf08ba047440a886912ee213437880930fdd04760a3884c81e7128c079811982ee1f3a079c0f3105606ec434885f0f32284440a83ab040215ec0b280d3090204646db8a6713e628d4525820d000a10440a440f381e61e6208cc48113ad03ce41e814b037603cc0178649109903ce42f83ab10d2205405682bb12ee046437c85630c721a6423080f3023a032c1ac839a8377217c100857b090205dc3cc87cf109a0eac6968ced06822184021882b078e292c1e2883d13ce0b7c19d808f01c204bc0dd8d7e8403217c29788150f3205dc3e7884d19da20ac6b287ee81772f7c56a83bd0a9e02ec1008498845b029c5eb826918a501662aa82c700b230e205ec3e10f0901665ef80bd00b106c60f782bf032e09140d8822d1a35089e16782270c11048e091837300390ece6d883b30826264a25ec489097911ae223835b08d514ae1248a9e8a47138453144678a22119c05487b88a430fc43d945198ef61e7417687a488af0be463b84568a2f2e8432f451582e20e640b584811971144e1628d7085971514165808a8a2302ac05687ae8677056c5ae833a8a1b21ac05587ba8933153c24c44ed946a29944cb81db04a513a62848cbf0a1d104e193899c87670ccc20942e1889208d20f2c4e905c207941d942cd905e0b343e944e985c213a41978321132913a64c683291491070e163853f0385016636f82fb152a0162271c3870b6e1bdc351843482070afc08144df82ca1652267c1231a3a0072264c04516b106fe63b81be82d30ff40b4400f86b61184377800f0735029e22380a718a109a61348a0f0ddd13162238bde81031b241488080892f1164343417182e2125a25bc29d19e512ae2f586e1166912362f582c310b60b54231814d0892096424a848d0a3614842ea8b350dc20a0a001c00310ed128e0018864892f000c422442387ee15bc65c416988ba05a2000c0011ac60914255849702ba0b14258419b89ca2fe421185d48003057404b84b702960b1430784a30336000225bc15d0963038c0bc44ab8ae6358a251c547176e000224bc1ef1a862ac208fc5db0092047a248c2fb0a1600fc4b0448b8bda17bc010448780d60c7223ac38b06f511ce24b85b50bc629e453a44718a5e1f421e7c3cf08e229941978a5088e30ccc4b2406f84fa01bc568446f98d60082235c46108610b8e18782e282e3000c0b8446986b62ef205ac14b0ae602d2200cd2d0efd051e162814b080100060f782d3028e04e40004401822a15cc000c24703de0b4c0a3844d037a00040b98216816b119460080e10a52113c1ad83ad04c60c5c21880b5077a1002204c35b08ca0eb46bd840888cf20cc40b44558ae632ca229c269174108e60f5823888a3019c099444d848e2aea21bcc130ac62a22178c43d05e110d621f8d0e86eb11645134079829e01e21a9c14d06e9045e1a9811683e70a9c0f94433848e1452049c24901250dae05a836a815f02bc3c4442f97de003c4f0427f89da09fa151c2a30a2510960638b5c883f15cc67b41b382a206ca105c20b0f350e7e696804284030d6c0e7831708ca04a41cf4159857208040ac4293890a121c14943458ab211941ad834488270ca452f440d886e28d2205c3651a550fde1fb83f285cb0b944b8440986b611942948c25062e10060458bd6849f0c3465b824f06a90fee2768cfc86cf0d9c30c400380061a3a102c20502ad0f5e69a879c846f173c42940cd8b6a08da058c4ab0161000e6e280031912033425143d18a9a3322037c06f07310f3e3f0899680eb01d409943bb827627aa07dc0fb16490ed6083843f19d50a5621f823788b20ee436982370e060d6435082951b1d0ea61dc83d680ab0b442e7805481270b445458a8718263544065811b14b6330c04943a785661ba21d0ccd30999089e1138706873b16e41e842938a9e0a4a049c2d301250dfe226850e866b11642e78aa315820e1a178c3b90775020604086d285631b4c37f895e84e30eac13842ab887608da154c071073508de1dc82370da50a7e1cd839906c20c4419d42718d0e102c319423f87fa32da02fc1b700bd08d61638551096e101a0d8c2c70aa2066a03cc1ef05a606c2011c15d046a073a001c42f08aa01e4001804308a61ae454386a70046173c674886b15463434416402380461f42102c6410d4e2a8a0b1c33b02c507d6005800901720ac20eec205053d06ce0fa8260820709640cb8271154a1ab2078c40d10b501e62518103000611540218c8900f2107c35c8a87047e37142f5868f01e20b5c0ee85cf0c02158c3f48249182a038c6228b5f03660ac20eec2c1083e1ae4353885b03ea))) (q (ReplayFast.packedGroup 6 0x1132091cad502e103de0b884810199037e28784b50a0d02c64c08325146101ce1ad846501e501760698563038d00660bb83fd061a156406f80e302d6108400c84c518a2029c02280728007000c230879d00ba20bc2b980b10c821bc407b886b1a9612b406587bb1a0602d443a40f79a0e25dc3dd8819028e2142058c003150e02345d6887480bb000c0b282cf04421d743ce80d318fa193c32a80f70c861bcc38488790c1621ec5d6863100ba18bc43a84d10b9621ac2b185670162111c204814b0f75017622e8bad10ea0b6c197805c81ef195438489f481a3058c07b814d0006182c16385eb02ba214416a80d1061a0ff40968515032619d45a48b530af2124c28f80d481a3058c07b815d10a220bc16782c70bd621d422c87f301a216d42fc826d108213cc42d8259032e0ac414481f1036a06dc64f812281a3057441780030c1621e43ce82c70892101c0e2852501a221aa0aec85102c6038c0f782c70bd6057442d87e282c7000c30588790f3a1f4c0bc84d906820b44676882f090234b443a885102d23594047816280bb01fc02e40f781ee074c43c40f7829a1e74001825f10d603dc16b81ef02ee038c3dd846d108221ec161885503621fca07bc00302ee20bc165832d00fe143407b863b0aca1b9212fc2cb0af600bc3ce832d00fe000c0a6844702ee0d6c2e280590f7621ec27684a5080a18d4646824083a70534001802f03a6111c0bb854d17be314423583e1008a2a5469982771081074e3ce800310d60cbc0e981770a19074e3ce807f0006074c00180f70c6a190c619860b10f5074e0bb87ba80330efc00c41498292146a0c9c5d31b0d056e6cf83e3102d044628784b5157102be5c68bd280a702bc3bc40318d8e2ada014cb6109fe00a41a18031146100de2288052806300a41a18b61089605dc230814b0062019c01b8111010a12d40ec84fd0a0a122c0ad8133026a097c080843106be183c164826f05ce129c2bc8b5682b7122c225817708c2052c0ad827108620d841af821d004220e42d3827682b7171c26683bf039e0f24137860e8223019c225876b05821f8a018c02907aa056c51a89b906da00c43f881d303b214140888a1e806f00ec0338b4b159e126c1e9838d043a12d40e981d909160d841ab8431096600dc1f681930cae198c58586790666135c511411186ae1e6c0888870805300a451d8a35064e0c8c27f81ed146100a65b08a2d005228c41758a34805301ac0148bd3011e05dc0448ba103a62f641ea829d05362d6c1f782808a0728b451d8327146913be5d084ee89c72d846da8264889f113c25a8a0689770cb41978870896b14c425d84e3096a120453344bb8a062e1425d85010c1d12ee25a84b90a62131425d84e3000a0acc17080c7149614bc4e145318a021852297c3710a5b07f440b44f589ea28aa237c27b160d0eee1dd846e8643292c4cb832114b113d64bf8321145d138e27185010a0613d428dc871065e1e8a27fc481145913d625a84b90a02131430a44e9865212044cf44e382e2140c0a4832d097212d4262879a899f21ac21f87b8894712040c340b38aca02cc0f1448d933e0c94530447f8f92071c3e3426d8b9e1b4c13685e888e31f1c23887d688fb0ca452944759032138c40d446f94ce297454089fc82cf265c0b3899e88c711fc0b8444f8b26143a219ca2d146a0ca44c04305820a0722058c305181e319c058418183de0b4c324818081e309640a081af01e235540428aef151d10861ad8cf7183617ea209c4bf04c905ce0b9846e882326140758a38879f0b4c0f78d14811b117c545808d18250f1e0ad81188253073c235812908050ece3f985b70ff50ebe05c898a874b275c4ea832313b10e8e2308393141e2bfa1c9c4610b822bf458f437d89c22ea21b9c15b164906ae50581aa86cf05dc0b841e589b607921abca0906ab12040b84351830e09d6024811884730ae411c413184ea34cc6484057854a32cc67b8db70262027c02b433b857a0aec3d74337819a0cdc5128ae314690cde52c8063162e299218fc149059629920d5c31f03550cce18f8b0c81270cdc049432f874a024a196c3af01250ca61978092864f0cb404943258652024a191c32701250c86192809285e30c8c04942eb8642024a172c33301250b2e27a809282470b5409142b1891a05c2155c2d5099d0a3e23282ca837f142c0df428981ba0e4a138c3ed051d09a606e8b3484c71164155420d89160df2104c4bb191d01fe03f80928403082417885b7087a0a2c35186f70be904a61e081288233046417241f988fa11d20f2c063175d06ee3f486490fc506a62748186833713fc4c04187879e0d5c04941638126143c1e741498746024a08ec42f02522fba08cc13d027e25a206ec44902e1035e16b8247035e358c0ae800101ba035c0b5854d1ab610cc144819b030d03ce2a2808b091635ea066c3550766024a05dc35103ca024a05cc2eb012502ce0d48226813b0b040b1409381261edc04e88690172218c43085b719dd027642685eb10c202e443183b908b202cc3e7814d01261edc21f879909460514083883d013a2054305864910ce20ac55e80bb12aa0ac442f8c310e060d9c13840bb838a1554066409d81661f3c04987b710c2128c05c8863107a17ac161885b04b20b54231843f0f3207ec52686410d4e0dd408d87ef02ea) (q (ReplayFast.packedGroup 6 0xc8e1818323064e02fc0bb852906b616341c28c1d05350c9e1938303060d0c9e2d98322864b0c0c015c00500550c8e18180f683cb079433c4201866a04f410042dd85ba28ea190c05500850c1e1aa82a3869e0a8a17ec355030d0bae20f86be806f2efc01b807c85cb061c29380cc85bb26041728a348543138406f40ff81fe34cc5928041024504fe05c813f13f108d606e823504a90a5626e80df0dd212e411f428982ee10c2143c08301990a0630f8bff0ba909f61ff877a8273022c09c42798f8a034c3ef41838432060a101cd030fa107be05f8bd70b1e096a0efc279138506965988280833f0a8c26480cc832b157c18e86eb090a067c0c38d8d00720a220c1cd9f0f1505d61dc810702aa10fc0d2416786b605dc154825a82632e84091410b9aaa04c207cc2550836094a037c06f09e902c61b7852c80df01bc175832912f901be4bd83251451001e00380b1064a0d545334007800e01bc52e40b1800e266c037c3550919001e0378355000d01be5db806f01f202c40e3829b008a042c4d88a7082170a6c1ad80bf06f6029207cc949123212e418340b1816203e4527835508f903e629380b100de0c5c07c8a810bb616cc4f7813b140103e62d98a70816301bc4c789a509720be425c87a7038d01be0378355133d01be172806f01f2042c2938bb70161042e1728303176e0f7c085893904dd042e2ed82f9090a0eea07cc2e514cd02c649c80a5838e09bc0228bd10912121416e406f85ca293a016c123000900964f2898b027627e2003c29514cd00161aa8005016216cc1904005800a17e400380250059001e1be835504060c5c0358007000a17e41be814917a60224047858f0b3a15843cb803d19c207240f7806f03bd00b61be8355040500960358da70639001e1aa80070b3a28d2003c4e7000b0a1c016848506aa0df425f818700d60c7413e84c10942118c017814901122e845e9800502ce270c01281750aba07ec58486570cba18f41f781831266292c4fd89e707d20f140ca80f90216275c0528006850f00b41aa837d097e16742814279937e0c9c4e241df83be1fa2016c35506fa00b42ce820304f2140a016c37d06aa00b4101cc77030d07f61778794805b0524035846306aa00bc0fe828707de310c1c0808f174200f40ba855d05fa0fa4150802d173105d6143835507de01ac6218381007a2f4c0bb8463005e05fc0bc814d07d230f40ba820310710bf62ab8a13081d07f61be835503da059e13e8a6d0bc22992058c35502e209e407b402b86aa02c41f1802b006603da058c0b102ce07f4595829d86aa28d20fec16701620d540b8803f05fa130c1aa8b4282cf02c43cd835502ce05c401f81fd01d22b4c1d241fd93820c8c4e24167829202c41aa8b610b3e0a72058c355019a059c0a4859f0161059e3cd835500fe265a015c4b916c2087c227835502ce0ccc52c89c3000a29a453381fd095e134c1a88219173a00ac512435180fe1e2a199c48d064a0dbc4e04321854605c404781db05390bc605c8a4a85c30a8c01c82a315a6090a16dc177089e14a2151c3210546262c175899285470c841928329148d04e6010813905450b661c183e30f3628d407489b882b708640ad42d7903e02a43df42c9848a10920a8c0bf02a22aba0d8c06901be109c20b40698362037c0888068811b2a1c4f88563011909f65358a73064e29520f3c1e303ce092413e42af937628dc07689828133031c04c8a84853b28c451a82eb145905c60b88a4b148e0c8c528417182e229641788a6482e30bac1938a5e803300640b8429b898a05c214bc2e102e100a60148170852b13a40b84289874605c2140c39302e102360468170825304a40b841f983f205c2116c22d02e109de58f817084df11ac0b840a7814e05c20b4c16902e1003e0078170823f047c0b8423f847e05c2136c5af02e1097e249817084b7100c0b842438dde05c2114c22902e108be2fd817083a7127c0b841c798a205c20d8c45f02e106a61fe8170831f182c0b8418188f605c20bbc47902e1058e2258170817f111c0b8403582e2111c2a7818e803f05c430587d704420b3c2b2801f008600d42928555001e1f1c12880cb16aa19cc33887070db6180c2c285e105960ff42fc8a3e806b05c400f80430c1608842f5835b08c2111c6288bdf184a01145a48c2b04a210742358bd10ab20ff41e48b3f006a01941f68d92803f05c430587d70aca0b3c3bf822106b6118422383d308b2058c6288bdf184a2d2433a801f0dde02fc128847f07f2168c2e78410817f05c462880bf038a1ea42da814502ed007e0b8860b04421f5c2b2804308b2058c62882cf019611fc00f80bf038a0a5c3d485b502ef0a543e9416382e2155400780cb08fd008e01187e282bb2f1408c4079861a0d32011c023035e20e2011c023107101b62bb84f0804705740368079004501b60b8815d00f20b4c0f782af0c160b14225816303022f64289825b17b601b412183a702ed06060b8815d02c60abc305844b0936060411a8481068206a20c0c16309360574157817782e20d04251416382e20574305828505b2058c117848106a1058e0ae82c50bd6052c0c0817102ba182c14282d9055e01e41628bd904b6058c04783cf00d608440be848104cd058e0b882c517b212041e3415d85a605743074149897605243cd415d8ae6) (ReplayFast.packedGroup 6 0xbf41f0812d03cd004e0c780bd0026023402a8d3503a61bc202ac08d002602f408783670296058c22e805500fa02d4204805d106d0236009808d1b4a2082046c08d058a0b04408408d887a16dc009802f017a052c0d0826f076e01540e9881300fa204434f83bd04b20ca41e54013817a043c02a807d011a1bc4056815f070e0adc0978013107d057e087887310420b1409740ad821e01fc69a8873015a02e4097832f0922057c4de4209857a11d20adc38302b5042e12e810a825304a41214203806e10e20cfc42d033d07ae01b829483cf079c01b41bf817e0d120d5c03706fd044e0d4811280c7018c0d541bd81ba115a0ddc0bf08d106ce01b8b46835b037423b41a781a61bd20b8c34d02e101e60d48078834706a4189419b835206b20b7cb65006d05a6660803682cf00dc2844165806e1fe20a7c14f069d057601b825482b300dc12941478a0200da0a0c4fb006d04f612580368273153401b824b1ab504d601b8676825f0d8c197811584da04ca05ec367005e1f4c087807f006e1f643e582c1022a1f243e68259017a04bc3e383d10fa20cbc099c35505e104be1b3814b14220aec3e8820104de0a6c02183bd051d04561b387cb005e1f341b38037035e0b4c0a08cfd022a0bfc1aa813108de264a08ac1af058233f412c81b3196a0872087c10f06ce1dfa087c10f0f3600dc6968043011a1a7c37887a50f3a1e4c2db80b9079a1e441828298811b0d54046410f9b4a074c3c586f107ae1e92086c59302cd03f6233827d0f350386124803681bf273409e89ca81b7173c53640d38a0a00da04ec0d3000a1ee4292879b102e119c04e82b910d6133c0ab81590c820a4454386d3008606a4071810e81a71f44168817902fa00146968169008503163cd80c5018e119c1aa89b8818b065c06282190096072442740c5832e004c3e885f9109e005616185eb192a216a009c86b05a2004c0b4832080270e7c0178013006e137c3dc81650f36213c12c82df196a20b40698c7d0c5e18c432785630b921bcc00a80050506063c1538873042a34d440b401582ee058c0a5812f043a2d5c1b08ade80270b441cf816909be1ee4160879b029201fc136806f0f3621c4676882d0582058c2778013002a0024035830b01be0c8a04ec5250f7220b440b879b03d6119c267815880db096c1ad80bf02ee01b4272851d0419021e12d8355089e0332040c17705de0e5a036cbc304b500de1aa803700da02046c187e88103063c0368037195a333402187810fb61fc404087fa80db00dc2b9806d048e021c61f8b75178203f41628178810f021c0368037176e15cc1d681ba810f05e403680870b3200dc0a38023026a05740d34087806e091c2b9816f0dea16840c38005062205e408a802317e60272036c06d02ee00dc099816f010e061c0628d4b06b6036c0708179176e02d418e82f505e600741a78138818b04cc0438187006e15cc0bb810d018a142a086c03716ba0434070819b013a1f8a0cdc4b1006d02760b1809c821b04cc0438187006e15cc0bc87e302ee08a414f810d06d9021e099816f006e15cc03580871782002c0cd80cb1632068c0bc419b811e04cc0b7833d00d62f04091830d0086063c0cd859d0502173c520419b82460f8c101416f806e15cc0cd413382ee00dc2b9813319f6105429480db01c205e40b782a31afa068a0b7c16f034702743f141338cf62ecc2cf84330b322ecc14d859f061a04cc0ad8c03041209ec6c9406d806e15cc0bb806d09f2138404785290b660a8a036c0370ae601b4275819b819a0e64205808e80db00dc0cd806d037a1fa20cdc48f031e0c3c04781871b5e11ca01bc03703360bb43f9419b831e1fea087c3a1196500de01b83670f5502960a680a504dd022e09687e880df0d544cb403780de00dc6d28178806f0d5404580370b2601bc2cb8187037e022c01b8593031e357c087408b831e022c1aa8057021f290c03e408b86aa043c04580371762167c219410f86aa01bc01b818705f601246db8b190335022e01b856f021e022c07b831706aa0b920cdc51302f1043e2b78485006e34046a68db70601022e27083991b6e2d64183406f831e00dc045856f049a043c30f85230b420e6427c8db716b201ba087c08b049a15bc01b81770a521384187835505b9022e0458355049a00dc0d187e302f208a4127810f021a09e412b80750335093e114810f049e09e608f84328347093401b8bc51b2d04ce6a982e7178a04cc6c9408b849a2edc3e2878106b602fc0c7803702ee0ecc0d18385055e16a404541a384f20d6c0bb8437184900de1aa8037011e0c445e08bcf02f208a43f140379536023c0d185370732165c67d834d13c205dc2e0836f031e00dc25e8264834714dc047806708a2021c18681a903450dbe0d48d3a814b0dbc21486df01490dbe0068009198903a60ef80e91469022628b808886db0dcc08f4083810a020c00e435f83520d0465b80790052076c12a435185a205a21a7c5ed078209ba19acd3308310aa623a88208357136c0d540738d82104c10c405189c202fc14d835b0b1a01cc154404180820142199c2e902450ca60828c9c864f111421a432585aa0fec5fd40538a22014a191c35502e104c6098832306060c9c202817119f601945d08324864f04c4019832282630c8c18181770b820194569803f0261)))) (q (q (ReplayFast.packedGroup 6 0x242a681690146055443d4003801200442a681c1001204f40018011034e158c0008221001600dc0098197004a01dc6528377046e1c0c3014025802600440058003001215340b480b7027a00dc61a819702f204e40d387b50c4206d45c382aa80271ecc0c7810907e2328a008c009027a000400882cf004a1e4441f80130f6500960bb8011001204f41aa800301a600dc0cb802b03fe009404d80990b1e0e6a015c0110012002c021800119d21c0c09e8037032e32943dc8441057e1bcc10c84b70a4a17cc2da8272804b0d5400180d300c2030a008c009058a0d9c09e80010016010c01b8ce91a5a1c0c3e887cb0de611040cb80110a4a085c0b481f1177207243e64011801204f400180d3006e17cc2da80108027002c02184590006034c15e8c2702f619042928a8712da1682004c00b0086063c0098d2d0f8e0d9c00482a90f5d004e00983670016010c0c78d2d0fb20aec10087d28027002c021818f0012004c3e082010f75004e00980010016010c0c78ce90e06190c63383e710f5004e0058043031e10041b385188003002c021818f006e0094000880f106e004c09e83670f6220940cb8077194a0ddc6784001804a002c021818f0002208469687c706ce08243d7400181c2002c1aa80010bb208dc520400182ee063c01b800102de033c0bc809101ad009600180d3006e0094070852b005a07ec015402d82ee000c06980370a5615cc6a5835b0a52151429c830f0042053c25884a9039d00ae00580430b9e0d540c78281148100960fd800b0086063c63a8837040220ba009c00b008634b43e4400b8016165c1aa8003054a002c2cb8003002605ac65940138016165c070835500ae000a005c1770016004c1aa8003061a108c35f82eb0ae60d6c018400b82ee00dc01e81b7002600ac012801b001600b45db835508c6000c069830d1abe01e408980570112086c0e584c302f2011c08b83d507da11ca023c2c1166d00f6009802b004a025c1e983550006034c1868d5f00f207bc360807308260d5c01e89b503ca26ca01ec003007a018c51780b1146500f650e80b1144100c61aa800301a60d3427180cc804b00941aa800303720392016c0250006109c04f80e502d6066a015c00300560efc093819a805700dc0d78013004a073c1aa800301a600dc0058085030e2b840f0402586aa000c0698037062a0a1a009c01308aa000a009c01306ce0d5400180d3006e0c346af836f00f2015c26682770ab20d941b08083043a00c2009c0130006034c00ec3551abd004e0bc8003006e02140894009831e1e0c19d87c0800f17ac2f24003800600243ce4003800e0074009802500061b5460e85a1072203da001c00306aa118c0178bb705fa0a8c0a381410b32164c038829b09aa0e2c06383bd02e500960018179002605ac1aa8463005e001c01b8d930122047c17e82a3004a01c40ce8352804b0d54003804d05f9004e003806515a62e8401f803d00260c8c1c8802d0b4100760018355000e007401280af07a900961aa8007081900761aa8007081a0d540038067160e2e8401f803d002603a44e9401397420d54003804c800700241b387d3031e0d54001887a800f004c03f80068027004c0bc818f021d001e00e813d06aa167c003850b1af2061a003c01d0b3e16742cb8355008e00ac18c8051000e265c4d082fd004a064410f897480a316741aa801d002605e4004803317a60f8c114884a808f004c00487d301c20b340218131024230ec328868307b900760bb80e100262bac1ad85970b3a30ba009c177176e04f41b3801d002602fc1ad8047062e0c6407980a70b2e0612023c01306ce04f405f859d0459004e1b3813d01fa0d9c09e80c7002600243ce807f004b0d544b1401386ce007426381ed002500761aa801d0b3e033200ec367027a00dc0ed845302e207bc0194013827a0d542ce859f03be0e0c07e4009803a002402a8013006e0d5416d82a303b607641ec804c803b015400e810d0b3e00741aa805500e2050424383db00260654023401d8012004c028801d018e0f6409e83550865007602a859f0012015401b801d03b200941f2804c804b015401b801d03b223f40048141028e122c01281f9009b16640ad402580aa007400980af00120d5406f859905b10076028801d004a0d54023c81d0f36002409f83ae804b01540a088fd0012051c24581f90865007602a81410026007402888fd028e122c1f583e50192011c012846309a9009640e80050305007602888fd001201540a08147091600741f583e50b32118c1f184d5103a1e6a00ec051063223f400480550282051c2458013006e364c57881f9103a00743cd804d1b7202e40e681990eee0a1402989ac803b014418c88fd001201540a08147091620743cd80b9004a0604120826b06c20ab4111801c80a305dc0048055053601442cd88fc801305dc02a81410b6626c460e80bf0012017418e835b17ae2edc079405d80aa16cc1a4808680ab0154009805d00d6048c14d854d08a501ae02a805d064601540358355002601541ec805d00fa077a044c177091635ec11e407d80aa004c07e813d000a022202ec177006607b401f84ca80ab004c01780f705fa0d540bc8055014a0b9202ac01301ee05e41aa846305fa00bc02a8c4500ba1cb413a835280bb00dc17e83e103c5015600980f702f2) (q (ReplayFast.packedGroup 6 0x860a98179003a06a40b5807702a605e4092803b004200740d4800901062edc2f580dd15ee0fb41b082888077054c0bc808b02a600740d4803a8043054c0bc801d03520084045803b804a2e2c1ea402182a605e400e81a9007605b40b5812b025a049403b84fd096a00745db81a9001217ac1a181d9010a020c01082c70312016c10b853f007a08ec0c6839c807b016c1d880f5177d00860d4802102a6031c5ae804e8077054c00e81a9004a0d0c042833507a900960a981a9023208fc18680b6803b06a4010800902a6009400e81a30152076c0eb8119009605e401d8c45005500ee0d481c300ad007600e802502a605e40cd8c4506de03641df808302b100c60d4803b1a660e02012c1a90042054c01280311abe05e40b5816d024a00f4041808501420b24015403d97b600fc03c40318012054c0bc81a902d605b4096812b004a008401882c7052e2e7401e81d503b601cc3358096807b00240d48021004a054c0bc812d02d600c414b8b9d02da00f40f58096807b00840d4802502a605e4096816b006209140274031802a00bc4278059138500be0a980fc804b00240108153018e0844107825f0bd603740bc814d035a08fc0d48d5919ae026c0ed828907d6099a010c153004200640bc4021802a02fc0664015802a00f41768020802b00bc01e80dd002a191400181550b02009200ac027007a05940178037087e1a8c01880410086011c0cb814d058e0b5412c812d19fa0054653805e8083040c02340338056364c02089b8805f00f40a9809902aa059432086a70ce22a1c21f804700620964017804306ea33a408d8c49006500be013803705aa00bc2418c3d025a06bc0658033059e089403e40ab81e2311204fc09f132d00a600480ad03520c341a0825700f20acc01481db015602ba05ac0b50011027e04380cd165628d2013c39f06a2009c0668355013d033604382cb06aa2992054c0a902cd009e2c880270be2002204ac0950229009e696804300420d4403f8355013e02d41aa8095000a265c0be817f004e0c8a064c09501870d544e140bf814e0b6a05ec16b00e902de07d8049066902d61aa821302460b840bf80a7030d02c61ad84a9029604a4188836a811300d42f5826f0112126418783c30252362a057cccf035502b62f5800880af0dbc152823300ad02ae0ac801102b9000e1988002800300041af40a9800208d2053c001054102960bb8150813f00040d8409980020b5c0014097800203e204ac0010291023600084708113000408e4087865a000a03fc07f00050206288800280fb08e4001400f8002003a03bc40d0005013e000804e80eb355c00140738002318a038c001173501ae0bb831a80d3207400140679a8a000a032c001172d018e0bb85a880c302a4001405d8156000a02cc3ab0005015e000857880ab00042ad405381ce000a028c0eb000501360768002808f000442b403d800221e201bc0010fad00ce000883480630004423402f8002207a016c0010f7d00ae0008250804b000443840218002220a008c14b0021005e01c81a4802706f409940038002004c3cf835500061e6c3d1801702920c7c08880da802f00040bb801700261e7c22c846300061e6c3d18bb700420d9c3bd8145088600ac012870280570004015830300261e7c3d18cd10f1e038c1cc8563061100ae00080130f3e1e8c010802b0e061aa4668878f188a046c1ee402b800205dc001879b00420d9c3bd8443028a2edc00b80130f3e116423187a3004b1bcc27b87a50bd610c41ac861907721e72010c01308021e7a00bc017060600841db80130f3e00943bd83670801009600080130f3e11643d1815302f231143c7802399a2173c654402182ee000400b842b0852109c009846300061e6c3d1810105de01d469c83670ef6008432186f3041613dc3c887a509561924217402180261e7c22c83b7002e0c0c08d845a802f109c00980170202020200bc1770002109c1aa80030f36005c4f083950196158c317877f06ce03646228d59169219d4132809507c5005e0bb800106aa109c009879f0006095c00683c3091e12542008395188a15e2009c17700020d5423180030f361e8c5db8013084e10a41df802106a20c3467b877f13c20d9c258816b031603643bd878f169208bc1b2832b002e13940b3878b07ee183c3c881970106067c0f9816080430004009879d00060d543cd81490266176c01982f909721e541f580cc8027000400183550f4600840a480128043008c1a88020804705dc0008bb700060d5423187a303360fd41f98149000a16f40888389168900863bf812d0f25004e00082cb00d22992008c6490045002e350810280130004307400386aa1e7400087930012053430785eb04de000c3cf83670ef60b542e7810701fe1e444f682590b5a09c413f400980061e7c3bf8bad1a061c14065868302ee000c3cf85cf08b20d6c1cb830307521e72001c00300120d443bf40098032000e0008793005e02fc3d18355176e06ec1de860f05960164004877f02f2000c109829a801304b461e83670326126405340038002183c2928bb50a7a153c1c78021062e096c2b185be8003002c021818f006e000400480030f4a33a469687030fb2190c1b387c1109200444398b71020a072442c40118006063c424800b008634b43ec83670f82000467487030c86) (ReplayFast.packedGroup 5 0x2d42002c0270f960534001800d000a00242f5815304de048c07f83470a4226ba001c01502a6000c063802f00420164061402190d6000c40b82b9003a010c0048153064e20fc2da82c3013a097a001c009003a010c00a815301a2041c010802300ba016400186450d4610d42f380c3009627a2011c027003a010c00480d10bd600543e8883f029a008a010c01d0086002406885eb002a16540a68021107e008e22c800f0236213c5b780070c92032c0f48a931059008600680050696005402e80590066030a006c021003a010c004800d004607142da832701a1008e00680210b2a053400e8043001217ac012805d004500960068015004a01640618355006700240a980d10096041c4f34025801a00842ca814d003a010c00485eb004703440ab883f0c82213c3248a8719d220b2006c021001a00740218023087e041c1dc81570c82191435386a312be0ba405d830308b21272011c84100120b0c0028595003a17ac428800700461fca010c00d0042009401880a305fa0074021800905d205d4068403198720022012c00505720adc2ca801d001217ac40887db1026001c011c0ab05622da40158c7100d1008600a81530042017402c8023018e030a011c01d0086008414580090da61c0c321800301a1008615c828d001a00740218009002a054c40b883f08b2173c3f880c5032e0914059882c801f173c22c8aa3040a1a0c1458a1a801b0014006800f06aa0a8c4c984b9141a25e45ce8980801f005400e8043001a01bc02c8bb7000a002406e8153028a0c0c19f84e100ca003c22c85cf134612f42ea849500d6133c435835907721aac1d4400d800a007402180090bd6037400a8153001a0c0c19f84e1062201940bc8bb7001e0084071816b09aa0edc1bc8059105a1164011402180122edc0a98179003a17ac03b80a9096a074401082c7048a00946b080710096081c12f811915de05b409b8d6701a9009603a8051009a26aa010c153018e00bc4d580511385003e0048bb70bd609bc091829b0146155429e84990bfa16c40108bef00ee003c1158231056900860a9817901c605ac019400d804e00343e280210486096c07181b28043001400a81530fe2017402c83550546080c4e18399008a2cc2006c01d0086173c25a8355003a00242f5815302f22edc006824300da09bc07f816b13da04ec4ff400d85460ba4002801d04ae067c0068049004207f403a4021803a010c00a8059009a05d44354005802a021c03f806f002a033400a80bf011e054c1ec80cd1656076400280c9043200ba00ec015003a033400e8595014e113c28a401d82a600740d48021004a00c41ea4025804a))) (q (ReplayFast.packedGroup 4 0xb402c87bb0586003c00981a9061a145419b84b5002a2d840d68301009202f43ca4015861a08fc00b81db018603bc07e400f80061eaa006c0270f960d9c0028091000600b429087b900b20d544f34005800a17ac0018179176e0d54016800f001a09bc00c80ff0086173c520827107a900361aa8005000600b40bc800f002a2edc2f5801b05aa096400681348037000c3da400d858605e42f5800d003216e405581c50055003e03f800e801b05e400382c30bd600640558325005600340ee4015800600143d9400f810e027a006c0fb1726048a002c367004e052c2f5835b003e1f2405a8035095202c40df8129029e02241714003800a000c006801d008600242f580dd002a054c16182930b2a053400780210036008c1348525004a0ccc0ba402590320ae422c81230cda07b401f8129105d008e0a9800901ba17ac00e800d00060b0c2ca814d0042006c2fc81c68043002400e80430006003c0e280d10b6a0ed40aa401b8072030400d835d014a2e941e180630215003e03080a30012007402180150b2a008440c8459001e046c4098b6f000e032c0f48a93188a203a010c031000500160018005014601840188810800b009c006800500721f2c001807b003a010c0048153108214840aa86450c7e1a8c0a184351072046c2da8b6f038a) (q (ReplayFast.packedGroup 3 0x143e887d300060034161800b00020252005c005001a000c0fa8029004e001400680030fa61f441618094800f009c01b87d100b210ec03385650f8e07d40038043005201fc16580b90b120bdc0494007804e33a438187cd00161f12001c027001a000c3d487bb001e010c3da8007000a1ee401680590bd6004c00a80c3018e081c14e4015804e00b402c87a9029a020432487b1059e125c1b48371121e098a009c027000a003416180030f761ee4016805900261ea400780430f6a001c0f485cf08b205342f581ad0186020432487b1059e159424b8a93044e0da40298a0d0672098a007c027000600143dc800d0f52) (ReplayFast.packedGroup 1 0x4800306ce009c001814b001a0b0c00285eb0fa61f4401b8059000e1f2400080430b9e1f34130801103ee02341aa8a6d14ce12f402a4001804e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21586 : (runProg 6 (evenMask 217) (s21586,get4 s21586 0) p21586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h28 h44 h60 h63 h64 h72 h76 h80 h96 h103 h104 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5380 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),Z7383,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R (R Z2290 u76 76) u106 106),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z164 u20 20),(R (R Z5741 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1408 u92 92),(R u128 (R u80 Z2480 80) 128),Z3635⟩,⟨⟨(R u65 Z447 65),(R Z6472 u24 24),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1763 u106 106),Z2667,Z3881⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R Z6822 u24 24) u44 44),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,(R Z1972 u104 104),Z2846,(R (R (R (R Z4788 u20 20) u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5462 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z7573 u24 24),Z1148,Z1148⟩,(R u109 Z2319 109),Z3333⟩,⟨⟨Z244,Z6012,Z244,Z244⟩,(R u93 Z1487 93),Z2522,Z3708⟩,⟨⟨(R u12 Z519 12),(R Z6572 u104 104),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1819,(R u113 Z2726 113),(R Z4163 u106 106)⟩,⟨⟨Z926,(R Z6865 u44 44),Z926,Z926⟩,Z2041,(R Z2889 u104 104),(R (R (R Z4854 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5601 u26 26) u32 32) u96 96) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1199,(R (R Z7671 u24 24) u44 44),Z1199,Z1199⟩,(R u45 Z2337 45),Z3451⟩,⟨⟨(R Z294 u72 72),Z6172,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u93 Z1532 93),(R u113 Z2555 113),Z3763⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z6632 u44 44),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1853,Z2770,(R (R Z4327 u32 32) u96 96)⟩,⟨⟨Z984,(R Z7002 u44 44),Z984,Z984⟩,(R u109 Z2128 109),(R (R Z2995 u106 106) u124 124),(R (R Z5146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5710 u32 32) u96 96) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R Z7777 u44 44),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3496⟩,⟨⟨(R u103 Z345 103),(R Z6372 u104 104),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2604 113),Z3830⟩,⟨⟨(R u80 Z712 80),(R Z6723 u104 104),(R u80 Z712 80),(R u80 Z712 80)⟩,(R u109 (R u103 Z1912 103) 109),Z2786,(R (R Z4529 u32 32) u96 96)⟩,⟨⟨Z1038,(R Z7207 u104 104),Z1038,Z1038⟩,Z2220,(R u60 Z3054 60),(R Z5330 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5388 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,(R (R Z7505 u24 24) u44 44),Z1127,Z1127⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z5956,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1412,(R u113 Z2508 113),Z3644⟩,⟨⟨(R u12 Z474 12),(R Z6488 u24 24),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1789,(R Z2676 u124 124),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6840 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z2015 103),(R (R Z2865 u24 24) u64 64),(R (R Z4801 u27 27) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5526 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1172 u24 24),(R Z7643 u24 24),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2323 109),Z3352⟩,⟨⟨Z261,Z6036,Z261,Z261⟩,(R u93 Z1492 93),(R u49 Z2526 49),Z3718⟩,⟨⟨Z555,Z6584,Z555,Z555⟩,Z1825,Z2737,(R (R Z4211 u32 32) u96 96)⟩,⟨⟨Z936,(R Z6889 u24 24),Z936,Z936⟩,Z2045,(R u113 Z2927 113),(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5606 u26 26) u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1234,Z7735,Z1234,Z1234⟩,(R u109 Z2358 109),Z3456⟩,⟨⟨(R Z299 u72 72),Z6216,(R Z299 u72 72),(R Z299 u72 72)⟩,(R u93 Z1536 93),Z2575,Z3769⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6656,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1860,Z2774,(R Z4452 u26 26)⟩,⟨⟨Z1016,Z7029,Z1016,Z1016⟩,(R Z2158 u44 44),Z2999,(R (R Z5224 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5715 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R (R Z7799 u44 44) u104 104),Z1342,Z1342⟩,(R u109 (R u103 Z2423 103) 109),Z3505⟩,⟨⟨Z357,Z6412,Z357,Z357⟩,Z1712,(R u113 Z2614 113),Z3860⟩,⟨⟨(R Z748 u16 16),(R Z6757 u44 44),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1934,(R u63 Z2805 63),(R (R Z4535 u32 32) u96 96)⟩,⟨⟨Z1042,(R Z7266 u104 104),Z1042,Z1042⟩,Z2229,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R (R Z5352 u20 20) u27 27) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5432 u26 26) u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1137,(R Z7540 u104 104),Z1137,Z1137⟩,(R u45 Z2303 45),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z5989,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R u29 Z1474 29),(R u113 Z2513 113),Z3654⟩,⟨⟨(R Z506 u76 76),(R Z6540 u104 104),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u103 Z1798 103),(R Z2680 u124 124),(R (R (R Z4007 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z906 u20 20),(R Z6848 u104 104),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u103 Z2022 103),Z2870,(R (R (R (R Z4827 u26 26) u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5536 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1183,(R (R Z7653 u24 24) u44 44),Z1183,Z1183⟩,(R u109 Z2328 109),Z3373⟩,⟨⟨Z269,Z6064,Z269,Z269⟩,(R u93 Z1497 93),(R u49 Z2531 49),Z3735⟩,⟨⟨(R Z559 u76 76),(R (R Z6601 u44 44) u104 104),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1834,Z2751,(R Z4276 u20 20)⟩,⟨⟨Z968,(R Z6951 u104 104),Z968,Z968⟩,Z2050,(R u113 Z2939 113),(R (R Z5104 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5656 u27 27) u32 32) u96 96) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z7748 u44 44),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,(R u109 Z2365 109),Z3463⟩,⟨⟨Z306,(R Z6248 u24 24),Z306,Z306⟩,(R u63 (R u29 Z1569 29) 63),(R u49 Z2586 49),Z3794⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6676,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1867 u104 104),Z2778,(R (R Z4514 u32 32) u96 96)⟩,⟨⟨Z1022,(R (R Z7110 u24 24) u104 104),Z1022,Z1022⟩,(R Z2162 u44 44),Z3041,(R (R Z5259 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5721 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1354 u92 92),(R Z7818 u44 44),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3536⟩,⟨⟨(R Z375 u16 16),Z6432,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1737,Z2626,Z3873⟩,⟨⟨(R u80 Z759 80),(R Z6772 u44 44),(R u80 Z759 80),(R u80 Z759 80)⟩,Z1943,Z2820,(R (R Z4546 u32 32) u96 96)⟩,⟨⟨(R u93 Z1076 93),Z7285,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2236,Z3158,(R (R (R Z5364 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5457 u32 32) u96 96) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1144,(R Z7544 u104 104),Z1144,Z1144⟩,(R u109 Z2315 109),Z3317⟩,⟨⟨(R u65 Z226 65),(R Z6000 u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2517 113),Z3675⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6552,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u103 Z1809 103),(R u113 Z2713 113),(R (R Z4147 u32 32) u96 96)⟩,⟨⟨Z921,(R Z6857 u104 104),Z921,Z921⟩,(R (R u103 Z2026 103) u104 104),(R u128 Z2877 128),(R (R (R Z4849 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5587 u26 26) u27 27) u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1195,(R (R Z7665 u24 24) u104 104),Z1195,Z1195⟩,(R u45 Z2333 45),Z3395⟩,⟨⟨Z290,Z6084,Z290,Z290⟩,(R u29 Z1508 29),(R u113 Z2551 113),Z3758⟩,⟨⟨(R Z563 u76 76),(R Z6612 u104 104),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1846,Z2763,(R (R Z4288 u20 20) u106 106)⟩,⟨⟨Z972,(R (R Z6975 u24 24) u44 44),Z972,Z972⟩,(R u45 Z2084 45),Z2979,(R (R Z5139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5661 u27 27) u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R (R Z7769 u44 44) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3489⟩,⟨⟨(R u103 Z341 103),Z6276,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2590 49),Z3823⟩,⟨⟨(R Z695 u16 16),Z6692,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1871,Z2782,(R (R Z4519 u32 32) u96 96)⟩,⟨⟨Z1031,(R Z7152 u44 44),Z1031,Z1031⟩,(R Z2211 u44 44),(R (R Z3048 u124 124) u127 127),(R (R Z5266 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5734 u32 32) u96 96) u106 106),Z139,Z139⟩,⟨Z1358,(R Z7830 u44 44),Z1358,Z1358⟩,(R u128 (R u80 Z2471 80) 128),Z3613⟩,⟨⟨(R u1 Z408 1),(R Z6460 u24 24),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1759 u106 106),Z2660,Z3877⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z6811 u44 44),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,Z1967,(R Z2835 u127 127),(R (R Z4756 u27 27) u72 72)⟩,⟨⟨Z1091,(R Z7355 u44 44),Z1091,Z1091⟩,Z2240,(R u128 Z3195 128),(R (R (R Z5369 u20 20) u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5383 u20 20) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1121 u24 24),Z7390,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z177,(R (R Z5748 u32 32) u96 96),Z177,Z177⟩,(R Z1409 u92 92),(R u49 Z2505 49),Z3639⟩,⟨⟨Z455,(R Z6476 u24 24),Z455,Z455⟩,Z1765,Z2670,Z3882⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6826 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1973 u104 104),Z2852,(R (R Z4789 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z7576 u24 24),Z1167,Z1167⟩,(R u109 Z2320 109),Z3335⟩,⟨⟨Z247,Z6016,Z247,Z247⟩,(R u93 Z1488 93),(R u49 Z2523 49),Z3710⟩,⟨⟨Z550,(R Z6573 u44 44),Z550,Z550⟩,Z1821,Z2731,Z4167⟩,⟨⟨Z927,(R Z6867 u44 44),Z927,Z927⟩,Z2042,Z2893,(R (R (R Z4855 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5602 u26 26) u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R Z7680 u24 24),Z1200,Z1200⟩,(R u45 Z2338 45),Z3452⟩,⟨⟨(R Z295 u72 72),(R Z6204 u104 104),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u93 Z1533 93),(R u113 Z2556 113),Z3764⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z6636 u44 44),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1854,Z2771,(R (R Z4378 u32 32) u96 96)⟩,⟨⟨Z985,(R (R Z7009 u44 44) u104 104),Z985,Z985⟩,(R Z2133 u106 106),(R (R Z2996 u106 106) u124 124),Z5148⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5711 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z7789,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2412 109),Z3498⟩,⟨⟨(R u103 Z346 103),Z6380,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2605 113),Z3831⟩,⟨⟨Z722,(R Z6724 u44 44),Z722,Z722⟩,Z1924,Z2787,(R (R Z4531 u32 32) u96 96)⟩,⟨⟨(R Z1039 u92 92),(R (R Z7231 u24 24) u44 44),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2223,(R u60 (R u28 Z3056 28) 60),(R (R (R (R Z5341 u20 20) u26 26) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5399 u20 20) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1133,(R Z7523 u104 104),Z1133,Z1133⟩,(R u45 Z2297 45),(R u128 Z3304 128)⟩,⟨⟨(R Z190 u72 72),Z5964,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u29 Z1468 29),(R u113 Z2510 113),Z3645⟩,⟨⟨(R Z484 u26 26),Z6533,(R Z484 u26 26),(R Z484 u26 26)⟩,(R Z1791 u39 39),Z2677,(R Z3979 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6841 u44 44),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 Z2016 103),(R (R Z2866 u24 24) u64 64),(R (R (R Z4802 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5532 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1178,(R (R Z7644 u24 24) u104 104),Z1178,Z1178⟩,(R u109 Z2324 109),Z3357⟩,⟨⟨Z262,Z6048,Z262,Z262⟩,(R u93 Z1493 93),(R u49 Z2527 49),Z3719⟩,⟨⟨Z556,Z6588,Z556,Z556⟩,Z1828,Z2748,(R (R Z4212 u32 32) u96 96)⟩,⟨⟨(R Z959 u20 20),(R Z6894 u44 44),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2046,(R u113 Z2928 113),(R (R (R Z5077 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5618 u26 26) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1240,(R (R Z7741 u44 44) u104 104),Z1240,Z1240⟩,(R u109 Z2359 109),Z3458⟩,⟨⟨Z300,Z6220,Z300,Z300⟩,Z1553,(R u49 Z2576 49),Z3773⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6660,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1864,Z2775,(R (R (R Z4470 u27 27) u32 32) u96 96)⟩,⟨⟨Z1018,(R Z7046 u44 44),Z1018,Z1018⟩,(R Z2159 u44 44),(R u63 (R u60 Z3000 60) 63),(R (R (R Z5236 u26 26) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5718 u32 32) u96 96) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1343,(R (R Z7800 u44 44) u104 104),Z1343,Z1343⟩,Z2435,Z3506⟩,⟨⟨Z360,Z6416,Z360,Z360⟩,Z1723,(R u113 Z2615 113),Z3861⟩,⟨⟨(R u80 Z755 80),Z6766,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1936,(R u103 Z2816 103),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R u29 Z1044 29),(R Z7267 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2230,(R u109 (R u93 Z3141 93) 109),(R (R Z5353 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5443 u27 27) u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z7541 u104 104),Z1140,Z1140⟩,(R (R u45 Z2312 45) u61 61),(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩,⟨⟨(R u1 Z195 1),Z5992,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1475 29),(R u113 Z2514 113),Z3656⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6541 u44 44),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1799,Z2681,(R Z4032 u72 72)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z6849 u44 44),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,(R u103 Z2023 103),(R u128 Z2871 128),(R (R (R (R Z4838 u27 27) u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5537 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,(R Z7655 u24 24),Z1184,Z1184⟩,(R u45 Z2330 45),Z3385⟩,⟨⟨Z281,Z6068,Z281,Z281⟩,(R u93 Z1498 93),(R u49 Z2532 49),Z3737⟩,⟨⟨(R Z560 u76 76),(R (R Z6602 u44 44) u104 104),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1837,Z2754,(R Z4277 u20 20)⟩,⟨⟨Z969,(R Z6959 u24 24),Z969,Z969⟩,(R Z2052 u39 39),Z2942,(R (R (R Z5116 u26 26) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5657 u27 27) u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z7749 u44 44),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,(R u45 Z2383 45),Z3464⟩,⟨⟨Z308,Z6260,Z308,Z308⟩,(R u93 Z1590 93),(R u49 Z2587 49),Z3799⟩,⟨⟨Z671,Z6680,Z671,Z671⟩,Z1868,Z2779,(R (R Z4515 u32 32) u96 96)⟩,⟨⟨Z1025,(R (R Z7111 u24 24) u44 44),Z1025,Z1025⟩,Z2189,Z3045,(R (R (R Z5261 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5723 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1355 u92 92),(R Z7820 u44 44),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R (R Z2459 u16 16) u64 64),Z3540⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6436,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1750,Z2628,Z3874⟩,⟨⟨(R u80 Z760 80),(R Z6798 u104 104),(R u80 Z760 80),(R u80 Z760 80)⟩,Z1946,(R u103 Z2823 103),(R (R Z4547 u32 32) u96 96)⟩,⟨⟨(R u93 Z1077 93),(R Z7312 u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2237,(R (R Z3179 u61 61) u64 64),(R (R (R (R Z5366 u20 20) u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5458 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,Z7559,Z1145,Z1145⟩,(R u109 Z2316 109),Z3318⟩,⟨⟨(R u65 Z227 65),(R Z6001 u44 44),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1484 93),(R u113 Z2518 113),Z3689⟩,⟨⟨Z512,Z6560,Z512,Z512⟩,(R u103 Z1810 103),(R u113 Z2714 113),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨Z922,(R Z6858 u104 104),Z922,Z922⟩,(R (R u103 Z2027 103) u104 104),Z2879,(R (R (R Z4850 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5588 u26 26) u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,(R (R Z7667 u24 24) u44 44),Z1196,Z1196⟩,(R u45 Z2334 45),Z3399⟩,⟨⟨Z291,Z6092,Z291,Z291⟩,(R u29 Z1509 29),(R u113 Z2552 113),Z3759⟩,⟨⟨(R u12 Z567 12),(R Z6616 u104 104),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1847,Z2764,(R Z4300 u20 20)⟩,⟨⟨Z979,(R Z6979 u24 24),Z979,Z979⟩,(R u45 Z2090 45),Z2990,(R (R (R Z5141 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5663 u27 27),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R Z7770 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2395 45),Z3491⟩,⟨⟨(R u103 Z342 103),Z6284,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2591 49),Z3826⟩,⟨⟨(R u80 Z708 80),Z6696,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u109 (R u103 Z1899 103) 109),Z2783,(R (R Z4520 u32 32) u96 96)⟩,⟨⟨Z1034,Z7165,Z1034,Z1034⟩,(R Z2212 u44 44),(R Z3049 u124 124),(R (R (R Z5316 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5736 u32 32) u96 96) u106 106),Z141,Z141⟩,⟨(R Z1359 u92 92),Z7835,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u128 Z2473 128),Z3620⟩,⟨⟨(R u65 Z434 65),(R (R Z6464 u24 24) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1760 u106 106),Z2661,Z3878⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z6819 u24 24),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,Z1968,Z2840,(R (R (R Z4757 u32 32) u72 72) u96 96)⟩,⟨⟨Z1095,(R (R Z7370 u44 44) u104 104),Z1095,Z1095⟩,Z2241,(R u128 Z3196 128),(R (R (R Z5371 u20 20) u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5384 u20 20),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1122,(R Z7493 u104 104),Z1122,Z1122⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z183,Z5759,Z183,Z183⟩,(R Z1410 u92 92),(R u113 Z2506 113),Z3641⟩,⟨⟨Z459,(R Z6480 u24 24),Z459,Z459⟩,(R Z1786 u39 39),Z2673,Z3883⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6827 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1974 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z4790 u20 20) u72 72)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5510 u26 26) u32 32) u96 96),Z35,Z35⟩,⟨(R Z1169 u24 24),(R (R Z7605 u44 44) u104 104),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2321 109),Z3337⟩,⟨⟨Z256,Z6020,Z256,Z256⟩,(R u93 Z1489 93),(R u49 Z2524 49),Z3715⟩,⟨⟨Z551,(R Z6576 u44 44),Z551,Z551⟩,Z1822,Z2734,Z4171⟩,⟨⟨Z932,Z6869,Z932,Z932⟩,Z2043,(R u49 Z2907 49),(R (R (R Z4857 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5603 u26 26) u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,(R Z7733 u104 104),Z1228,Z1228⟩,(R u45 Z2339 45),Z3454⟩,⟨⟨(R Z296 u72 72),(R Z6208 u44 44),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1534 93),(R u113 Z2557 113),Z3765⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6644 u44 44),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1858,Z2772,(R (R (R Z4426 u26 26) u32 32) u96 96)⟩,⟨⟨Z986,(R Z7016 u44 44),Z986,Z986⟩,Z2156,(R Z2997 u106 106),(R (R (R Z5197 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5712 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,(R (R Z7797 u44 44) u104 104),Z1304,Z1304⟩,(R u109 (R u103 Z2419 103) 109),Z3500⟩,⟨⟨(R Z347 u72 72),Z6384,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2612 113),Z3832⟩,⟨⟨Z724,(R Z6736 u24 24),Z724,Z724⟩,Z1927,(R u63 Z2796 63),(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R Z1040 u92 92),(R Z7250 u44 44),(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z2224,(R u60 (R u28 Z3061 28) 60),(R (R Z5342 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5401 u20 20) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z7531 u104 104),Z1134,Z1134⟩,(R u45 Z2298 45),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R Z191 u76 76),Z5980,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u29 Z1470 29),(R u113 Z2511 113),Z3649⟩,⟨⟨Z491,Z6536,Z491,Z491⟩,(R u103 Z1796 103),(R Z2678 u124 124),(R (R Z3986 u20 20) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6842,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z2019 103),Z2867,(R Z4803 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5533 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,(R (R Z7645 u24 24) u44 44),Z1180,Z1180⟩,(R u109 Z2325 109),Z3359⟩,⟨⟨Z263,Z6052,Z263,Z263⟩,(R u93 Z1495 93),(R u49 Z2528 49),Z3722⟩,⟨⟨Z557,Z6592,Z557,Z557⟩,Z1830,Z2749,(R (R Z4266 u20 20) u27 27)⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z6907,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,Z2048,(R u113 Z2933 113),(R Z5079 u20 20)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5653 u27 27) u32 32) u96 96),Z87,Z87⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z7742 u104 104),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,(R u109 Z2363 109),Z3460⟩,⟨⟨Z302,Z6228,Z302,Z302⟩,(R u29 Z1567 29),(R u49 Z2578 49),Z3774⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6664,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1865 u104 104),Z2776,(R Z4476 u27 27)⟩,⟨⟨Z1019,(R Z7061 u44 44),Z1019,Z1019⟩,(R Z2160 u44 44),(R u63 (R u60 Z3004 60) 63),(R (R (R Z5247 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5719 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,(R (R Z7801 u44 44) u104 104),Z1350,Z1350⟩,(R (R Z2456 u44 44) u64 64),Z3527⟩,⟨⟨Z366,(R Z6424 u44 44),Z366,Z366⟩,Z1735,(R u113 Z2616 113),Z3866⟩,⟨⟨(R u80 Z756 80),Z6770,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1937,Z2817,(R (R Z4538 u32 32) u96 96)⟩,⟨⟨(R u29 Z1051 29),(R Z7276 u44 44),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2231,(R u109 (R u93 Z3150 93) 109),(R (R Z5354 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5454 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,(R Z7542 u104 104),Z1142,Z1142⟩,(R u109 Z2313 109),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z218,Z5993,Z218,Z218⟩,(R u29 Z1477 29),(R u113 Z2515 113),Z3658⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6544 u44 44),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1800,(R u49 Z2682 49),Z4123⟩,⟨⟨(R Z908 u26 26),Z6850,(R Z908 u26 26),(R Z908 u26 26)⟩,(R (R u103 Z2024 103) u104 104),Z2873,(R (R Z4839 u27 27) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5538 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R (R (R Z7660 u24 24) u44 44) u104 104),Z1190,Z1190⟩,(R u45 Z2331 45),Z3393⟩,⟨⟨Z282,(R Z6072 u104 104),Z282,Z282⟩,(R u93 Z1499 93),(R u113 Z2549 113),Z3739⟩,⟨⟨(R Z561 u76 76),(R (R Z6604 u44 44) u104 104),(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1840 u44 44),Z2757,(R Z4278 u20 20)⟩,⟨⟨Z970,(R Z6973 u24 24),Z970,Z970⟩,(R Z2053 u39 39),Z2946,(R (R (R Z5127 u27 27) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5658 u27 27) u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z7751 u44 44),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R u63 (R u45 Z2385 45) 63),Z3465⟩,⟨⟨(R Z323 u39 39),(R Z6268 u44 44),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1591 93),(R u49 Z2588 49),Z3800⟩,⟨⟨(R Z693 u16 16),Z6682,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1869 u104 104),Z2780,(R (R Z4516 u32 32) u96 96)⟩,⟨⟨Z1027,(R Z7138 u44 44),Z1027,Z1027⟩,Z2209,(R (R Z3046 u124 124) u127 127),(R (R Z5262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5732 u32 32) u96 96) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1356 u92 92),(R Z7821 u44 44),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3542⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6440,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1751,(R u60 Z2645 60),Z3875⟩,⟨⟨Z776,(R Z6799 u44 44),Z776,Z776⟩,Z1948,(R u103 Z2829 103),Z4608⟩,⟨⟨(R u93 Z1082 93),Z7323,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2238,(R (R Z3181 u61 61) u64 64),(R (R (R Z5367 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5459 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R (R Z7570 u24 24) u104 104),Z1146,Z1146⟩,(R u109 Z2317 109),Z3325⟩,⟨⟨(R u65 Z232 65),(R Z6004 u44 44),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1485 93),(R u113 Z2519 113),Z3691⟩,⟨⟨(R u12 Z513 12),Z6564,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1815,(R u113 Z2719 113),Z4151⟩,⟨⟨Z923,(R Z6863 u44 44),Z923,Z923⟩,(R (R u103 Z2028 103) u104 104),(R u128 Z2881 128),(R (R (R (R Z4852 u32 32) u72 72) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5598 u26 26) u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,(R (R Z7668 u24 24) u44 44),Z1197,Z1197⟩,(R u45 Z2335 45),Z3417⟩,⟨⟨Z292,Z6148,Z292,Z292⟩,(R u29 Z1510 29),(R u113 Z2553 113),Z3761⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z6620 u104 104),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,Z1848,Z2768,(R Z4308 u20 20)⟩,⟨⟨Z980,(R Z6993 u104 104),Z980,Z980⟩,(R u109 Z2121 109),(R (R Z2993 u106 106) u124 124),(R (R Z5142 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5694 u27 27),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R Z7771 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3493⟩,⟨⟨Z343,Z6288,Z343,Z343⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2602 113),Z3827⟩,⟨⟨(R u80 Z710 80),Z6704,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u109 Z1906 109),Z2784,(R (R (R Z4525 u32 32) u96 96) u106 106)⟩,⟨⟨(R Z1036 u92 92),(R Z7180 u104 104),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R Z2214 u44 44),(R (R Z3050 u124 124) u127 127),(R Z5317 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5738 u32 32) u96 96),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1406,Z7844,Z1406,Z1406⟩,(R u80 Z2474 80),Z3632⟩,⟨⟨(R u65 Z440 65),(R (R Z6466 u24 24) u44 44),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1761,Z2664,Z3879⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z6820 u24 24),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,Z1969,Z2841,(R Z4758 u72 72)⟩,⟨⟨Z1114,(R Z7372 u104 104),Z1114,Z1114⟩,Z2273,(R u128 Z3199 128),(R Z5373 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5386 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,(R (R Z7504 u24 24) u104 104),Z1124,Z1124⟩,(R (R Z2293 u76 76) u124 124),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z5800 u106 106),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R Z1411 u92 92),(R u113 Z2507 113),Z3642⟩,⟨⟨(R u12 Z472 12),(R Z6484 u24 24),(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1788 u39 39),(R Z2675 u124 124),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6839,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1976 u104 104),(R (R Z2864 u24 24) u64 64),(R (R (R Z4792 u20 20) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5521 u27 27) u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),Z7625,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u109 Z2322 109),Z3351⟩,⟨⟨Z260,Z6024,Z260,Z260⟩,(R u93 Z1490 93),(R u49 Z2525 49),Z3716⟩,⟨⟨Z554,Z6580,Z554,Z554⟩,Z1824,Z2736,(R (R Z4210 u32 32) u96 96)⟩,⟨⟨Z933,Z6876,Z933,Z933⟩,Z2044,(R u113 Z2921 113),(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5604 u26 26) u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1231,(R Z7734 u44 44),Z1231,Z1231⟩,(R u109 Z2357 109),Z3455⟩,⟨⟨(R Z297 u72 72),Z6212,(R Z297 u72 72),(R Z297 u72 72)⟩,(R u93 Z1535 93),(R u113 Z2558 113),Z3767⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6648 u44 44),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1859,Z2773,(R Z4450 u26 26)⟩,⟨⟨Z988,(R Z7017 u44 44),Z988,Z988⟩,(R Z2157 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z5211 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5713 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,(R (R Z7798 u44 44) u104 104),Z1341,Z1341⟩,(R u109 Z2421 109),Z3501⟩,⟨⟨Z354,(R Z6404 u24 24),Z354,Z354⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2613 113),Z3854⟩,⟨⟨(R Z747 u16 16),(R Z6756 u104 104),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1930,(R u63 Z2802 63),(R (R Z4534 u32 32) u96 96)⟩,⟨⟨(R Z1041 u92 92),(R (R Z7265 u44 44) u104 104),(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z2225,(R u60 (R u28 Z3067 28) 60),(R (R Z5343 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5420 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,(R (R Z7539 u44 44) u104 104),Z1135,Z1135⟩,(R u45 Z2302 45),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z5984 u24 24),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R u29 Z1473 29),(R u113 Z2512 113),Z3651⟩,⟨⟨Z502,(R Z6537 u104 104),Z502,Z502⟩,(R u103 Z1797 103),(R Z2679 u124 124),(R (R (R Z4006 u32 32) u72 72) u96 96)⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z6843,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,(R u103 Z2021 103),(R u128 Z2868 128),(R (R (R Z4815 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5535 u32 32) u96 96) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z7652 u24 24) u104 104),Z1181,Z1181⟩,(R u109 Z2326 109),Z3366⟩,⟨⟨Z267,(R Z6056 u24 24),Z267,Z267⟩,(R u93 Z1496 93),(R u49 Z2529 49),Z3733⟩,⟨⟨Z558,Z6596,Z558,Z558⟩,Z1831,Z2750,(R (R (R Z4270 u20 20) u32 32) u96 96)⟩,⟨⟨Z967,(R Z6910 u44 44),Z967,Z967⟩,Z2049,(R u113 Z2934 113),(R (R Z5091 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5654 u27 27) u32 32) u96 96),Z88,Z88⟩,⟨(R Z1249 u96 96),(R Z7743 u104 104),(R Z1249 u96 96),(R Z1249 u96 96)⟩,(R u109 Z2364 109),Z3462⟩,⟨⟨Z303,Z6244,Z303,Z303⟩,(R u63 (R u29 Z1568 29) 63),(R u49 Z2579 49),Z3793⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6668,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1866 u104 104),Z2777,(R Z4492 u27 27)⟩,⟨⟨Z1021,(R Z7087 u104 104),Z1021,Z1021⟩,Z2161,(R u63 (R u60 Z3005 60) 63),(R (R Z5258 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5720 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,(R Z7810 u104 104),Z1353,Z1353⟩,(R (R Z2457 u16 16) u44 44),Z3531⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6428,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1736,(R u113 Z2617 113),Z3868⟩,⟨⟨(R u80 Z758 80),(R Z6771 u104 104),(R u80 Z758 80),(R u80 Z758 80)⟩,Z1940,(R u103 Z2819 103),(R (R Z4539 u32 32) u96 96)⟩,⟨⟨(R u93 Z1070 93),Z7278,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2235,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5363 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5455 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R Z7543 u104 104),Z1143,Z1143⟩,(R u109 Z2314 109),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R u65 Z221 65),Z5996,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1480 29),(R u113 Z2516 113),Z3672⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6548,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u103 Z1808 103),(R u113 Z2708 113),(R (R Z4146 u32 32) u96 96)⟩,⟨⟨Z920,(R (R Z6856 u44 44) u104 104),Z920,Z920⟩,(R (R u103 Z2025 103) u104 104),(R u128 Z2875 128),(R (R Z4840 u27 27) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5540 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z7664 u24 24) u104 104),Z1193,Z1193⟩,(R u45 Z2332 45),Z3394⟩,⟨⟨Z283,Z6080,Z283,Z283⟩,Z1500,(R u113 Z2550 113),Z3756⟩,⟨⟨(R Z562 u76 76),(R Z6608 u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1844 u44 44),Z2762,(R Z4280 u20 20)⟩,⟨⟨Z971,(R (R Z6974 u24 24) u104 104),Z971,Z971⟩,Z2083,(R u60 Z2958 60),(R (R Z5138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5659 u27 27) u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z7761,Z1254,Z1254⟩,(R u45 Z2386 45),Z3488⟩,⟨⟨Z340,Z6272,Z340,Z340⟩,(R u93 Z1593 93),(R u49 Z2589 49),Z3813⟩,⟨⟨(R Z694 u16 16),Z6684,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1870 u104 104),Z2781,(R (R Z4518 u32 32) u96 96)⟩,⟨⟨Z1028,(R (R Z7145 u44 44) u104 104),Z1028,Z1028⟩,(R Z2210 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z5264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5733 u32 32) u96 96) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1357 u92 92),(R Z7825 u44 44),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3595⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6456 u24 24),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1754,(R Z2651 u20 20),Z3876⟩,⟨⟨(R u80 Z807 80),Z6809,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1949,(R u103 Z2832 103),(R (R Z4755 u26 26) u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7336 u24 24) u44 44),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2239,(R (R Z3182 u61 61) u64 64),(R (R (R Z5368 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5460 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1147,(R (R Z7571 u24 24) u44 44),Z1147,Z1147⟩,(R u109 Z2318 109),Z3328⟩,⟨⟨(R u65 Z233 65),Z6008,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1486 93),(R u113 Z2521 113),Z3707⟩,⟨⟨(R u12 Z517 12),(R Z6569 u104 104),(R u12 Z517 12),(R u12 Z517 12)⟩,Z1818,(R u113 Z2720 113),Z4155⟩,⟨⟨Z924,(R Z6864 u44 44),Z924,Z924⟩,(R u103 Z2029 103),(R u128 Z2884 128),(R (R (R Z4853 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5599 u26 26) u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,(R (R Z7670 u24 24) u44 44),Z1198,Z1198⟩,(R u45 Z2336 45),Z3434⟩,⟨⟨Z293,Z6152,Z293,Z293⟩,(R u93 Z1531 93),(R u113 Z2554 113),Z3762⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z6624 u104 104),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,Z1852,Z2769,(R (R Z4326 u32 32) u96 96)⟩,⟨⟨Z983,(R Z6994 u44 44),Z983,Z983⟩,(R u109 Z2122 109),(R Z2994 u124 124),(R (R Z5144 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5708 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z7776 u44 44),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2409 109),Z3495⟩,⟨⟨(R u103 Z344 103),(R Z6370 u104 104),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2603 113),Z3829⟩,⟨⟨(R u80 Z711 80),(R Z6719 u24 24),(R u80 Z711 80),(R u80 Z711 80)⟩,(R u109 (R u103 Z1911 103) 109),Z2785,(R (R (R Z4527 u32 32) u96 96) u106 106)⟩,⟨⟨(R Z1037 u92 92),(R Z7181 u44 44),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2217,(R Z3051 u127 127),(R (R (R Z5329 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5739 u32 32) u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1407 u92 92),Z7846,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u128 (R u80 Z2477 80) 128),Z3633⟩,⟨⟨(R u65 Z441 65),(R (R Z6468 u24 24) u44 44),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1762 u106 106),Z2666,Z3880⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z6821 u24 24) u104 104),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,(R Z1971 u104 104),Z2843,(R (R (R Z4773 u32 32) u72 72) u96 96)⟩,⟨⟨(R Z1118 u24 24),(R Z7381 u44 44),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R (R Z2289 u106 106) u124 124),Z3209,(R (R Z5375 u20 20) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21586 ok21586)
