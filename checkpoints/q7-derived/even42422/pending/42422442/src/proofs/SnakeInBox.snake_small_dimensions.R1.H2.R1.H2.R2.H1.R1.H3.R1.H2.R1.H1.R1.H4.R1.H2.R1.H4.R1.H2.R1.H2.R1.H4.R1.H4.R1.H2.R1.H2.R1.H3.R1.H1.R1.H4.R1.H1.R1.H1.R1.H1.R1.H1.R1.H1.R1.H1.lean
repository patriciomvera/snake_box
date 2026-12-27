import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 1107975676206317604) (lf 57349)) (node (lf 61026184060967) (lf 7527082316872943042590) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 1130512367516958732) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641205941) (lf 738665108900970504) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 4899282953) (lf 900814494413422636) (lf 108864000032838) (lf 4899282953)) (node (lf 135802505339063) (lf 1080976072029863976) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 137998776008726) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347516) (lf 118756651433996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1237015) (lf 16107503656) (lf 130856380121192) (lf 1237015)) (node (lf 4362592303) (lf 9150548926545760272430) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 16846094384) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 828744804740546580) (lf 3326247) (lf 3326247))) (node (node (lf 6641602578041397330052) (lf 112163608428616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 1144052852273938510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057823949) (lf 16846094416) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539291) (lf 82468741185558) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 14362632278) (lf 107759119400998) (lf 1335435)) (node (lf 35737416622121) (lf 7896107270340352737310) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 666610811988508686) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 1098953083654111240) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1155085) (lf 1144009973803499566) (lf 9076689904751377694788) (lf 1155085)) (node (lf 136901614280873) (lf 1080959579623637036) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402717) (lf 16845553686) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388927) (lf 130851279847436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 963857191810515078) (lf 138550008840236) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 1080969475899523126) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 16846094520) (lf 6778560549) (lf 6778560549)) (node (lf 3473723) (lf 101165002260500) (lf 3473723) (lf 3473723))) (node (node (lf 26940786663433) (lf 139651667968076) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 698134917183275016) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324303) (lf 16846094440) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342697) (lf 108861718052886) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 12348882992) (lf 9463472261)) (node (lf 11363464594523139899412) (lf 9371909846634584522782) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415315) (lf 85221681463310) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957968363734) (lf 1062924286098538504) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 43433863667727) (lf 139646433083459) (lf 118760544010310) (lf 43433863667727)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 10402267174) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 972867688995258382) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 105558754050112) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 107762542051396) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 882786897804951572) (lf 3211591) (lf 3211591))) (node (node (lf 3020251147) (lf 136353804124246) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162573) (lf 1130512367248523272) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788341934) (lf 135250333057128) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3539321) (lf 891802890870767652) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1543626759) (lf 774711505823563816) (lf 655408) (lf 1543626759)) (node (lf 134702322458773) (lf 9150395800859894513704) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043081) (lf 1130511268542185492) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905708437720) (lf 828743704692031500) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155209) (lf 117658348077086) (lf 130855172161606) (lf 1155209)) (node (lf 1548349) (lf 1080969475362652206) (lf 1548349) (lf 1548349)) (node (lf 15101321433) (lf 130852286480422) (lf 15101321433) (lf 15101321433)) (node (lf 3359007) (lf 891790796914212878) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 117659958689846) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 1135019264605536332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 138001997496390) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 134150351650836) (lf 3277139) (lf 3277139))) (node (node (lf 33538124849165) (lf 7379454321087469649950) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097415308) (lf 698136016963354636) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 16846340214) (lf 2007157) (lf 2007157)) (node (lf 10603749406) (lf 101166076461092) (lf 10603749406) (lf 10603749406))))) (node (node (node (node (lf 155659) (lf 13423108168) (lf 107756703318054) (lf 155659)) (node (lf 91277957943850287122169870) (lf 9297969747952281223198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791076940) (lf 138003205947404) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1135043461982863540) (lf 9002749773083725561864) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 11342520453) (lf 131952939393068) (lf 1507408) (lf 11342520453)) (node (lf 9076653869361651925142) (lf 131952670310440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 891797948437413910) (lf 1827019) (lf 1827019)) (node (lf 139104664527037) (lf 8707754992490189996044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691241495) (lf 95669054717996) (lf 15973679214) (lf 3691241495)) (node (lf 4228309023) (lf 7084369478396991160372) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 138004547862576) (lf 1990819) (lf 1990819)) (node (lf 3178801) (lf 972859992816402452) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113556504708) (lf 123158724870216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1144052852273938516) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 138004547862608) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440993) (lf 882806692101259286) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 15033720928) (lf 6979977254) (lf 7158066364012550996100)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 137998239055886) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204444672215) (lf 101164197216264) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1207006484530044932) (lf 1135006073083625524) (lf 1071964470836330564) (lf 1207006484530044932)) (node (lf 1116994424628740264) (lf 7896017206044386557996) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15101305037) (lf 137999715532836) (lf 15101305037) (lf 15101305037)) (node (lf 1148555359906676926) (lf 828743704826249230) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7896026205551422750854) (lf 105564793733166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 100061195911222) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 138004548485228) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 81370840170516) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128485) (lf 1966158) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514207752328) (lf 1130485978969063432) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503516619794991923246) (lf 138004682965102) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309933) (lf 118757322981398) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10000375941) (lf 774708756708950046) (lf 107757508788272) (lf 10000375941)) (node (lf 101716973740197) (lf 1144046257351671838) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1130534357884059662) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372063017957162926262) (lf 1071975467697684488) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9961593105864873598982) (lf 136355548954659) (lf 1098987168514834502) (lf 9961593105864873598982)) (node (lf 2056381) (lf 131952938745900) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 107762541953062) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 9076536752677232869390) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399822) (lf 12080283700) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 1135012667535818816) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 138003206406212) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 891794097059708948) (lf 3457353) (lf 3457353))) (node (node (lf 15772000427) (lf 136354475212896) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 118757658787848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175186156) (lf 1071986464089030764) (lf 16175186156) (lf 16175186156)) (node (lf 3391869) (lf 1071946878649942052) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764917767) (lf 819747502097350696) (lf 134154915053616) (lf 4764917767)) (node (lf 9002839869819446395028) (lf 819747496393097256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006221000) (lf 85222083919892) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905573990584) (lf 828744804203675660) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161191059) (lf 138549069316126) (lf 130856380121168) (lf 14161191059)) (node (lf 4094074925) (lf 918829986730311726) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 135250333057062) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 78072305549326) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1135039061183922252) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 138001997692998) (lf 1941613) (lf 1941613)) (node (lf 3490133) (lf 7305649325995941199894) (lf 3490133) (lf 3490133))) (node (node (lf 130303739125925) (lf 9371702681051725103134) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523106831) (lf 698140415009931276) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867061) (lf 5534689829625983565832) (lf 68727597867061) (lf 68727597867061)) (node (lf 11544059948) (lf 972886382169604132) (lf 11544059948) (lf 11544059948))))) (node (node (node (node (lf 1204357) (lf 13690830915) (lf 6979715110) (lf 1204357)) (node (lf 104465350082702) (lf 819741998834958366) (lf 104465350082702) (lf 104465350082702)) (node (lf 5839167571) (lf 1130533258238197772) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 118756382916616) (lf 2023543) (lf 2023543))) (node (node (lf 900812293645844612) (lf 810743601377476654) (lf 1769656) (lf 900812293645844612)) (node (lf 106115288719541) (lf 1080981569588084776) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 85222218334230) (lf 2056403) (lf 2056403)) (node (lf 1139548160517701820) (lf 1098955282677628940) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100615985488019) (lf 109962706092076) (lf 15972810856) (lf 100615985488019)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 138005084799024) (lf 7852597349) (lf 7852597349)) (node (lf 3473717) (lf 738671705970737172) (lf 3473717) (lf 3473717))) (node (node (lf 88859811120685952419553314) (lf 139651399532616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453641) (lf 1135039062526099552) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127393965) (lf 138005084799056) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162467) (lf 1107986673470193686) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 1966147) (lf 135254426697766) (lf 2483101701)) (node (lf 16308936883) (lf 1116979577060179998) (lf 16308936883) (lf 16308936883)) (node (lf 47834326425623) (lf 882790748645785614) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 972885280778911752) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13758472325) (lf 963877535526600768) (lf 1071975471724216388) (lf 13758472325)) (node (lf 499763) (lf 864785691690139692) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 118758262923300) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 675618012652552206) (lf 3195139) (lf 3195139))) (node (node (lf 153933104447496) (lf 11677630510) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028272) (lf 1135007169977679926) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449944167) (lf 135252279517302) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 101165002522644) (lf 3522881) (lf 3522881))) (node (node (lf 101166412497032) (lf 14362001492) (lf 101166412497032) (lf 101166412497032)) (node (lf 15772262603) (lf 85221278351368) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058031) (lf 1769595) (lf 132507192058031) (lf 132507192058031)) (node (lf 3482023) (lf 10067181590) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 878307491057238046) (lf 108857020432432) (lf 13221666949)) (node (lf 134702322573461) (lf 7527046293573482151976) (lf 134702322573461) (lf 134702322573461)) (node (lf 122609976533143) (lf 85222083575828) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161204) (lf 9003074032256896827400) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11745222791) (lf 95668115193886) (lf 1071975471858434118) (lf 11745222791)) (node (lf 2056383) (lf 9372062976718496792620) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 10402529318) (lf 17114587295) (lf 17114587295)) (node (lf 3162383) (lf 9529769998) (lf 3162383) (lf 3162383))) (node (node (lf 12819095695) (lf 136351522422836) (lf 12819095695) (lf 12819095695)) (node (lf 97926681079912863791333380) (lf 918844280784126024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 1130533261996294212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359055) (lf 1098959680724140052) (lf 3359055) (lf 3359055))) (node (node (lf 1417261) (lf 16913399932) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1062934733338279944) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395)) (node (lf 3539325) (lf 101166076002340) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355786375) (lf 1116985077504344104) (lf 852016) (lf 13355786375)) (node (lf 65424633258023) (lf 7379562412976084877352) (lf 65424633258023) (lf 65424633258023)) (node (lf 761939) (lf 1062934734143586324) (lf 761939) (lf 761939)) (node (lf 1007731) (lf 7305649320498383061004) (lf 1007731) (lf 1007731))) (node (node (lf 3556941843) (lf 98967321215016) (lf 130849266532432) (lf 3556941843)) (node (lf 12953559213) (lf 9298077843139431333934) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 16845832240) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1098997065864609806) (lf 3227941) (lf 3227941))) (node (node (lf 99517413531813) (lf 12885540928) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 16106815566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429720636300764741676) (lf 1130534361642156102) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3424599) (lf 82466593619990) (lf 3424599) (lf 3424599))) (node (node (lf 1062952877763674276) (lf 6715398556030482104350) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232104501263) (lf 137998104838156) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329169461) (lf 828743704423596040) (lf 68727329169461) (lf 68727329169461)) (node (lf 11677491246) (lf 9076689887159191650340) (lf 11677491246) (lf 11677491246))))) (node (node (node (node (lf 1204359) (lf 1597518) (lf 12348686374) (lf 1204359)) (node (lf 130854635823246) (lf 9297978755151535980574) (lf 130854635823246) (lf 130854635823246)) (node (lf 16309182611) (lf 1130537656284774412) (lf 16309182611) (lf 16309182611)) (node (lf 66528440148023) (lf 9127116808) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13624254603) (lf 95668451000366) (lf 16376070260) (lf 13624254603)) (node (lf 136902151184567) (lf 9298275998224501112872) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956932425629850) (lf 1107970730551590934) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 14496661516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118208171532423) (lf 117659287601196) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114341567) (lf 1144013269854961716) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 107764488822852) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 90169885884436) (lf 3424567) (lf 3424567))) (node (node (lf 1384489) (lf 123158993305676) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 90170356359204) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368015970476) (lf 1269840) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178857) (lf 882787997316579350) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630618117) (lf 16644595832) (lf 15972810790) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 8265105202209998159902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 85221681266702) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323415) (lf 972886380290555912) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171471) (lf 112161125417036) (lf 1107993268392362052) (lf 1171471)) (node (lf 516123) (lf 918828887218683948) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1071946881670430756) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 738668406764765198) (lf 3416479) (lf 3416479))) (node (node (lf 253979) (lf 136351119769646) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 9150593966940080570422) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 2056376) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 12349243412) (lf 3227973) (lf 3227973))) (node (node (lf 12349415560) (lf 16912449620) (lf 12349415560) (lf 12349415560)) (node (lf 59928551710789) (lf 882790748243132424) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144046262788374758) (lf 130852286480488) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3252619) (lf 135249997512726) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 963877533244899358) (lf 13288128560) (lf 1006706695)) (node (lf 134702591025317) (lf 7527055300772736909352) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 81372115238932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 6051171644292049518604) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 783713206178758790) (lf 109961766567966) (lf 1098987168515031110) (lf 783713206178758790)) (node (lf 1400987) (lf 7896026214343152943150) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 10402725926) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408153) (lf 1107963581577953294) (lf 3408153) (lf 3408153))) (node (node (lf 1843393) (lf 109963377180726) (lf 1843393) (lf 1843393)) (node (lf 125907840311429) (lf 1080981571735568456) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449976939) (lf 1130538759554515012) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 14496727060) (lf 3211601) (lf 3211601))) (node (node (lf 26941055082509) (lf 139654889193596) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1130537656016338952) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 1108019659154571380) (lf 16443662515) (lf 16443662515)) (node (lf 3441023) (lf 90166933192740) (lf 3441023) (lf 3441023)))) (node (node (node (lf 891795199122014343) (lf 878297596391964716) (lf 118760410644548) (lf 891795199122014343)) (node (lf 11437512780695877238806) (lf 900812290088566824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 614427) (lf 16845537300) (lf 614427) (lf 614427)) (node (lf 2056435) (lf 76969035481100) (lf 2056435) (lf 2056435))) (node (node (lf 10000416900) (lf 11274928168) (lf 15838576720) (lf 10000416900)) (node (lf 16980091053) (lf 1144009971320078382) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 138001997414448) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 130851414065166) (lf 3162407) (lf 3162407))) (node (node (lf 125905424130181) (lf 16107700288) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007083520135) (lf 131955757334606) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639757) (lf 13288824902) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391835) (lf 1107967979624382486) (lf 3391835) (lf 3391835))) (node (node (lf 1433647) (lf 9150368773764572102686) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 138001058463756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320629) (lf 666607518621007880) (lf 136905641320629) (lf 136905641320629)) (node (lf 13087703092) (lf 1062968270321975332) (lf 13087703092) (lf 13087703092)))))) (node (node (node (node (node (lf 90117) (lf 12886237248) (lf 11006705700) (lf 90117)) (node (lf 61026184060943) (lf 810734799580200990) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 85221547048972) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461493) (lf 828752500516749320) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9740205152082650513412) (lf 918828892922937388) (lf 13289062470) (lf 9740205152082650513412)) (node (lf 135802102669463) (lf 9371864816135868874792) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 101165137092630) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 9395634188) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080563219) (lf 136350717116456) (lf 135254426697832) (lf 2080563219)) (node (lf 4362592287) (lf 1144046258425413678) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 10402725936) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 7231799298206673846292) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113757855906) (lf 13422411848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 1144037459110920276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 10402725968) (lf 132507057823917) (lf 132507057823917)) (node (lf 3318163) (lf 118757322522646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 14362001475) (lf 118760543928358) (lf 1597579)) (node (lf 35737416605737) (lf 918821190637289502) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879364) (lf 698140415144149006) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775538391) (lf 9127198728) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1207006482449645572) (lf 819754099167117364) (lf 108864805060676) (lf 1207006482449645572)) (node (lf 136902151184553) (lf 9371729710346070769708) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241820749) (lf 90170355662884) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 5534689832924518449166) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 963870386419851410) (lf 139649520484396) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 12349300840) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 891794094777827348) (lf 3522875) (lf 3522875))) (node (node (lf 57727649128487) (lf 688206) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 1130480481410842632) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076637231) (lf 129756868862060) (lf 61030076637231) (lf 61030076637231)) (node (lf 3457387) (lf 118757322784790) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 135252279214128) (lf 10000343173)) (node (lf 11363716799950764785700) (lf 1080987066475216926) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441748119) (lf 137998239596558) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372063017957968363702) (lf 1071931485487497224) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9961448981879698046982) (lf 136350381572180) (lf 108858631127110) (lf 9961448981879698046982)) (node (lf 1548467) (lf 1008900880974069804) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 16844718118) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 738668411193950222) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850382935736334) (lf 109963242962996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 963875879145553984) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 138001863278660) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 107762072190996) (lf 3227975) (lf 3227975))) (node (node (lf 7181017131) (lf 138552827412566) (lf 7181017131) (lf 7181017131)) (node (lf 59928551661581) (lf 85221278613512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 138005219033192) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3187075) (lf 118758261964836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 878296496611885096) (lf 14496366640) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 9297969753449839362088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930377) (lf 891794094777655316) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708437688) (lf 7231790286609372577804) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9530605704) (lf 123155906297886) (lf 134153707094086) (lf 9530605704)) (node (lf 4362575925) (lf 9371810776238875213870) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 138004682096678) (lf 15101305049) (lf 15101305049)) (node (lf 3408159) (lf 972886380693209102) (lf 3408159) (lf 3408159))) (node (node (lf 1351843) (lf 123157516910646) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 1144026463994495052) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 118760543928347) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 738672804811276310) (lf 3375445) (lf 3375445))) (node (node (lf 59926403915789) (lf 756691604454309918) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 1130481581190922252) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867123) (lf 630578717843881992) (lf 68727597867123) (lf 68727597867123)) (node (lf 13087522846) (lf 7305793448880598712356) (lf 13087522846) (lf 13087522846))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362691) (lf 108856349163558) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 7084369466302363254814) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513262256791076936) (lf 85221547245580) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1117027414004498612) (lf 90169080578056) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13490004101) (lf 1116987276527599660) (lf 14497022056) (lf 13490004101)) (node (lf 1107986675685277846) (lf 1116985074618368040) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2056415) (lf 1130512368188047382) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 108861046964236) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838725143) (lf 98967589650476) (lf 16376332404) (lf 5838725143)) (node (lf 8523341879) (lf 864790089736650804) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 130852286480432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 675621314945531924) (lf 3244337) (lf 3244337))) (node (node (lf 30239724216359) (lf 16107765832) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 9150593984532266614870) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 130852286480464) (lf 139104127590605) (lf 139104127590605)) (node (lf 3490145) (lf 891813891356016662) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 15033172035) (lf 655398) (lf 1089541)) (node (lf 3691421747) (lf 9371864810638310735902) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509764628) (lf 85221681004558) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140204444672183) (lf 118759604944904) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11610988683) (lf 878307492667850806) (lf 1107993268392165444) (lf 11610988683)) (node (lf 1116998273120780456) (lf 9297969755648862617644) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980386013) (lf 882795697320525860) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 9002677718788222386190) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1543675913) (lf 109962840309806) (lf 1543675913) (lf 1543675913)) (node (lf 1441187619047702576) (lf 963870381587415094) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 130854233006190) (lf 16443547813) (lf 16443547813)) (node (lf 3440961) (lf 1071938082557001748) (lf 3440961) (lf 3440961))) (node (node (lf 57727112224777) (lf 16643981390) (lf 57727112224777) (lf 57727112224777)) (node (lf 118760746303624) (lf 738675560167014408) (lf 118760746303624) (lf 118760746303624)) (node (lf 140203907735787) (lf 138005085618292) (lf 140203907735787) (lf 140203907735787)) (node (lf 3211631) (lf 1098997066401480726) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074117765) (lf 783715955963707422) (lf 118760409694256) (lf 11074117765)) (node (lf 134702591025331) (lf 9372080983420424912926) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 1130538755930636302) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372058511608756486326) (lf 14496628744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671480971) (lf 1135043456478969976) (lf 1107994367903793222) (lf 10671480971)) (node (lf 1564851) (lf 9150548925446248644652) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 138001863180326) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 90169483231246) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572064459407374) (lf 117659824472116) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 9371909865326282195008) (lf 1613893) (lf 1613893)) (node (lf 135255904018630) (lf 107762542248004) (lf 135255904018630) (lf 135255904018630)) (node (lf 3391821) (lf 9002902902068126203924) (lf 3391821) (lf 3391821))) (node (node (lf 11745452171) (lf 138553498501216) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 138003205914632) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175186156) (lf 1130534364192292972) (lf 16175186156) (lf 16175186156)) (node (lf 3416479) (lf 1098968476816818212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 900827139132686376) (lf 135254426697776) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 819747496795750440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454570696) (lf 81370839998484) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056315) (lf 82472767504396) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 139648580960286) (lf 135254426697808) (lf 14161207443)) (node (lf 8389107765) (lf 918829987132964910) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 138005219033126) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 9530114062) (lf 3522847) (lf 3522847))) (node (node (lf 29140078370853) (lf 139650191573046) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834057990151) (lf 1144046260438679628) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792478765) (lf 1062958374113345606) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539285) (lf 738672809240461334) (lf 3539285) (lf 3539285))) (node (node (lf 130304812884133) (lf 6420241643651337650206) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 1130485979237498892) (lf 52232238784527) (lf 52232238784527)) (node (lf 66528306044981) (lf 6051198663690790535176) (lf 66528306044981) (lf 66528306044981)) (node (lf 11543273516) (lf 891802893152731172) (lf 11543273516) (lf 11543273516))))) (node (node (node (node (lf 1335429) (lf 13691805772) (lf 134148203610150) (lf 1335429)) (node (lf 130854635823274) (lf 819741999237611550) (lf 130854635823274) (lf 130854635823274)) (node (lf 102158438002440724053245970) (lf 1071941932861472780) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69827109511271) (lf 74773770321928) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1006739467) (lf 819750800632234030) (lf 134152767570024) (lf 1006739467)) (node (lf 101717107974313) (lf 1117024660258488360) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 1062934734277804054) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 9395896332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 112161729380396) (lf 16509747304) (lf 118208171532435)) (node (lf 12953575607) (lf 918833285265195060) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 135250333057072) (lf 7047258181) (lf 7047258181)) (node (lf 3506485) (lf 828752501322055700) (lf 3506485) (lf 3506485))) (node (node (lf 88859811084653856798556166) (lf 13690847308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 9372063005305799114848) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368016167116) (lf 135250333057104) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195235) (lf 12349259798) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 1966275) (lf 1769510) (lf 4630585349)) (node (lf 12282388627) (lf 1134993975838097438) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 1130511268139532302) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 8707745983091911983112) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13758734477) (lf 918844288233209928) (lf 1098997069488488516) (lf 13758734477)) (node (lf 499739) (lf 8265006130714777223212) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 90170356203556) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 828744804337893390) (lf 3219847) (lf 3219847))) (node (node (lf 18790662152) (lf 117659421818926) (lf 18790662152) (lf 18790662152)) (node (lf 175926223011888) (lf 8265105215404137693238) (lf 175926223011888) (lf 175926223011888)) (node (lf 7986815079) (lf 138005219573878) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 118759605043220) (lf 3547567) (lf 3547567))) (node (node (lf 12349415588) (lf 15033172052) (lf 12349415588) (lf 12349415588)) (node (lf 13758980235) (lf 137997836484616) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735727) (lf 2056408) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195253) (lf 129752439291926) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13221798021) (lf 918841536971112478) (lf 118760543928368) (lf 13221798021)) (node (lf 103916265447589) (lf 1080958479843557416) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 137998641709076) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264583272) (lf 129751499767816) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11745353871) (lf 98966650126366) (lf 1108004268877463622) (lf 11745353871)) (node (lf 1466539) (lf 7527082325669036064814) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 16844980262) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 101164599607310) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140077751713934) (lf 138550545711156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 1080976074177347656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 1071964473856475204) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408207) (lf 9932767252) (lf 3408207) (lf 3408207))) (node (node (lf 26941055131685) (lf 17047617662) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1130533257969762312) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896979) (lf 1108016360619688046) (lf 7986896979) (lf 7986896979)) (node (lf 3359103) (lf 882795691481890852) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10134610055) (lf 1134999476013858856) (lf 15972810800) (lf 10134610055)) (node (lf 65424633159703) (lf 9150449844055423057960) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 1130533258775068692) (lf 1007709) (lf 1007709)) (node (lf 1007723) (lf 972867688861040652) (lf 1007723) (lf 1007723))) (node (node (lf 3556941829) (lf 105564391079976) (lf 134148204068944) (lf 3556941829)) (node (lf 16980123837) (lf 9371864819434403758126) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 107762541953072) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1108004265119367182) (lf 3260709) (lf 3260709))) (node (node (lf 95119098552453) (lf 12885590080) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 136347495596110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 1130537660177088582) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490135) (lf 101165136396310) (lf 3490135) (lf 3490135))) (node (node (lf 1062944631225090188) (lf 7527055295275178770462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 85221546786828) (lf 61028197523471) (lf 61028197523471)) (node (lf 112434676557187077582389300) (lf 7231790284410349322248) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 13087653934) (lf 108862657576996) (lf 13087653934) (lf 13087653934))))) (node (node (node (node (lf 1335431) (lf 1335380) (lf 12348882982) (lf 1335431)) (node (lf 1071961176664260750) (lf 9371765731446508404766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 1107970729880502284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826975260759) (lf 101164196954120) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11476787339) (lf 107214061289518) (lf 16510287990) (lf 11476787339)) (node (lf 136901614297257) (lf 7527055302971760164908) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 1130538756467507222) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 1062926485121990668) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118209782210711) (lf 123156845821996) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 1135006070466052148) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 138001864130628) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 81367081992212) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663461) (lf 16107798604) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 10402881584) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298226494919463764140) (lf 1007696) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211625) (lf 107762206408726) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 107764488110128) (lf 2483200005)) (node (lf 1482805) (lf 1080981568916996126) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 137998239399950) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323383) (lf 8707754990291166740488) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 25840603750411) (lf 112163272949836) (lf 13154189380) (lf 25840603750411)) (node (lf 1007679) (lf 1080976072298299436) (lf 1007679) (lf 1007679)) (node (lf 6376054863) (lf 1107975678689460260) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 738668407435853838) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 138550143057966) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 9371954895824997842998) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 891820483057057819) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509))) (node (node (lf 101166412497032) (lf 17046683732) (lf 101166412497032) (lf 101166412497032)) (node (lf 42336231399437) (lf 1130511267736879112) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762366017710) (lf 138004682096744) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342711) (lf 90163175014436) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1543577607) (lf 1116982328389730334) (lf 14496170032) (lf 1543577607)) (node (lf 134702591025301) (lf 783718699374067752) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 101165002088468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 972855594232954892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9597722761) (lf 112160789856286) (lf 1107994367903989830) (lf 9597722761)) (node (lf 2056363) (lf 1080963977804431406) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 16845176870) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424537) (lf 9529851918) (lf 3424537) (lf 3424537))) (node (node (lf 15033958558) (lf 112162400469046) (lf 15033958558) (lf 15033958558)) (node (lf 1026932878649893058) (lf 112155823816780) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 109412288176133265261412394) (lf 13154607172) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244369) (lf 1062930883168501780) (lf 3244369) (lf 3244369))) (node (node (lf 59926672416805) (lf 6346436652957855711262) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 1130538755527983112) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275)) (node (lf 3506559) (lf 1098968476816900132) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 810742501865848876) (lf 107764488405060) (lf 1122313)) (node (lf 11437512784544503480342) (lf 7896107275837910876200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608356753915930) (lf 85222217793558) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 101164465389580) (lf 2056427) (lf 2056427))) (node (node (lf 12080816274) (lf 11274977320) (lf 15972810832) (lf 12080816274)) (node (lf 1135012671898681516) (lf 131953072963630) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 10402529328) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 6051207677487115059220) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 136352327729216) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 1135024762163740750) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 13288562758) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440987) (lf 10066640918) (lf 3440987) (lf 3440987))) (node (node (lf 26941189349415) (lf 9371729702649489375262) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 882790748511567884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576181) (lf 9076464691784659927048) (lf 139104664576181) (lf 139104664576181)) (node (lf 12214255651) (lf 1071975469576732708) (lf 12214255651) (lf 12214255651)))))) (node (node (node (node (node (lf 155653) (lf 12885450816) (lf 134151425392676) (lf 155653)) (node (lf 25841409253391) (lf 810734799982854174) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502292552) (lf 137998105182220) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1135043461982863588) (lf 972867688592605192) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11342520455) (lf 918841537910636588) (lf 14497022032) (lf 11342520455)) (node (lf 855785096552530070) (lf 131952670261288) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810587) (lf 882790749182656534) (lf 1810587) (lf 1810587)) (node (lf 14020088513050138345532) (lf 972885281047347212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5838659603) (lf 138549740404776) (lf 1769576) (lf 5838659603)) (node (lf 8523358271) (lf 9372062977818008420398) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 16845176880) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 7305586274501646270484) (lf 3457327) (lf 3457327))) (node (node (lf 8412490009117514285188) (lf 13422461000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 139654083887188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091597) (lf 16845176912) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375457) (lf 1107967979624464406) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 14362894422) (lf 108858631045158) (lf 1335443)) (node (lf 1369121227842879528) (lf 7896125284738862252062) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544200348022960848916) (lf 738675560569667598) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775538359) (lf 882806691161735176) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9887797121270128132100) (lf 98966985932852) (lf 118760409792580) (lf 9887797121270128132100)) (node (lf 864792845495992488) (lf 7084360466799689891884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 137999715450916) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678910) (lf 6051198666989325418510) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 963870385950048390) (lf 98967723868206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325151) (lf 918834384776822838) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 16845832296) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 81369229557780) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 14362001486) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 1130481580922486792) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291535) (lf 138004548747372) (lf 69826438291535) (lf 69826438291535)) (node (lf 3195245) (lf 82470352060438) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 1507376) (lf 11074084997)) (node (lf 11363716799950764785684) (lf 9371954882630858309662) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122610110881991) (lf 1062934733740933134) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372063017957968232630) (lf 9127460872) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9961593097067773902854) (lf 138549404860500) (lf 1062958370958999622) (lf 9961593097067773902854)) (node (lf 1548459) (lf 131952938696748) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 12349300774) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 8707601871202370748430) (lf 3211529) (lf 3211529))) (node (node (lf 10551960965571011592206) (lf 112162266251316) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1116998268757852224) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 118760409694235) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 891794095449096212) (lf 3293511) (lf 3293511))) (node (node (lf 11745468587) (lf 139652339056726) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 137997836746760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175186156) (lf 1269864) (lf 16175186156) (lf 16175186156)) (node (lf 3219847) (lf 90166933110820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 783718705078321192) (lf 129756868476976) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 7379517376979811090472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 891797948303196180) (lf 123159866687688) (lf 123159866687688)) (node (lf 1121531563521802424) (lf 666609716033650700) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 16107421726) (lf 14496366672) (lf 1204243)) (node (lf 4362575917) (lf 7527172397661583638574) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 134150821412902) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440927) (lf 108861181181966) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 16107618358) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 963882476215369804) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 118760544624710) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 738672805482364950) (lf 3391829) (lf 3391829))) (node (node (lf 90673421238057828838834188) (lf 7895963155152276619294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523139599) (lf 698139315498287116) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727329415221) (lf 972854494452875272) (lf 68727329415221) (lf 68727329415221)) (node (lf 11275624488) (lf 972885282657959972) (lf 11275624488) (lf 11275624488))))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 5369102374) (lf 1106053)) (node (lf 131403384971407) (lf 7379517371482252951582) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060552) (lf 137998105378828) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041812513980596) (lf 74770012225544) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 110512261111941) (lf 1135001675037114412) (lf 134154915610740) (lf 110512261111941)) (node (lf 1107989974287310998) (lf 1134999473396285480) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1826971) (lf 85222218137622) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703804) (lf 118756651696140) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5838921751) (lf 100067101294636) (lf 16510550134) (lf 5838921751)) (node (lf 4228243487) (lf 7896071253637961613364) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 138004682096688) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 82473304375316) (lf 3375413) (lf 3375413))) (node (node (lf 30239321546759) (lf 136352864600136) (lf 30239321546759) (lf 30239321546759)) (node (lf 40136939708425) (lf 9371954913417183887446) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 138004682096720) (lf 139104127590573) (lf 139104127590573)) (node (lf 3514795) (lf 101165136740374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 15033983072) (lf 14496366630) (lf 872488965)) (node (lf 12282405043) (lf 963857187447881758) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 137998239137806) (lf 1761367) (lf 1761367)) (node (lf 136905775440087) (lf 101164197412872) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 13758472331) (lf 918841539252813888) (lf 13153992772) (lf 13758472331)) (node (lf 1116998273120764072) (lf 819749695416352812) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16980353229) (lf 891802896575283236) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 81373390077966) (lf 3162371) (lf 3162371))) (node (node (lf 153933104447496) (lf 112161863598126) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028284) (lf 1135007169977630774) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 138004682702958) (lf 15369543845) (lf 15369543845)) (node (lf 3473729) (lf 882806691967041556) (lf 3473729) (lf 3473729))) (node (node (lf 57727649128457) (lf 16912449614) (lf 57727649128457) (lf 57727649128457)) (node (lf 118760746287240) (lf 85221278269448) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507192090799) (lf 138005219836022) (lf 132507192090799) (lf 132507192090799)) (node (lf 3244399) (lf 14496743446) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221601413) (lf 783713201077731358) (lf 107759119401008) (lf 13221601413)) (node (lf 99517816152213) (lf 6420241649148895789096) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 10403037198) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1062924286098735112) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 92369580261406) (lf 13288210502) (lf 11745222795)) (node (lf 1564843) (lf 1117024660526923820) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 108862053597222) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 78068547108878) (lf 3195149) (lf 3195149))) (node (node (lf 10671546511) (lf 123157382692916) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 9372062987713613070400) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 138001863475268) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440973) (lf 108861583835156) (lf 3440973) (lf 3440973))) (node (node (lf 15772016811) (lf 139653010145376) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 85221278810120) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974510) (lf 1130537662727225452) (lf 1974510) (lf 1974510)) (node (lf 3441021) (lf 1107975676205776932) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9597689991) (lf 92369916117032) (lf 1769520) (lf 9597689991)) (node (lf 9002857885867424645268) (lf 7896026211044618059816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354476007624) (lf 85222084116500) (lf 136354476007624) (lf 136354476007624)) (node (lf 1024123) (lf 738667307253137420) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 94569274638376) (lf 1769552) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 1080976072432517166) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 2056230) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 118756786110478) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 109964048269376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 9372081008709192351820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792429613) (lf 1130533262130511942) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359063) (lf 9076536757075279380502) (lf 3359063) (lf 3359063))) (node (node (lf 130303739076749) (lf 6715389548831227346974) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 738675560435449868) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528305913909) (lf 666607514191822856) (lf 66528305913909) (lf 66528305913909)) (node (lf 13087637548) (lf 8707755005684329529380) (lf 13087637548) (lf 13087637548))))) (node (node (node (node (lf 1597573) (lf 1335374) (lf 135247849455654) (lf 1597573)) (node (lf 130853629149326) (lf 1080963976730689566) (lf 130853629149326) (lf 130853629149326)) (node (lf 16309215443) (lf 1130534357749841932) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511255) (lf 1062924286098194440) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9597722763) (lf 878307492130979886) (lf 135252279214184) (lf 9597722763)) (node (lf 136901614297269) (lf 1135039058768003112) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 1071941933532561430) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 118756651892748) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 11543363628) (lf 135255768875116) (lf 118209782145171)) (node (lf 12953575599) (lf 7896125296833490157620) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 138005219033136) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120682653817520134) (lf 13690896460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 1144050660901109880) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167084) (lf 138005219033168) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3260771) (lf 7305793441184017317910) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1409392645) (lf 16644333688) (lf 129749620686886) (lf 1409392645)) (node (lf 16308953267) (lf 1144001175227056158) (lf 16308953267) (lf 16308953267)) (node (lf 65427317907527) (lf 891797947900542990) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310421687) (lf 107761266884616) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112711552835717) (lf 109962102161480) (lf 14497120324) (lf 112711552835717)) (node (lf 1007677) (lf 7527172396562072010796) (lf 1007677) (lf 1007677)) (node (lf 6510338127) (lf 137999715991588) (lf 6510338127) (lf 6510338127)) (node (lf 3326211) (lf 7305586271203111387150) (lf 3326211) (lf 3326211))) (node (node (lf 18790645768) (lf 123156980039726) (lf 18790645768) (lf 18790645768)) (node (lf 12953575609) (lf 1080981570527608886) (lf 12953575609) (lf 12953575609)) (node (lf 7047274567) (lf 1507483) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 101165002719252) (lf 3178821) (lf 3178821))) (node (node (lf 11342741640) (lf 1966164) (lf 11342741640) (lf 11342741640)) (node (lf 1053954476615417994) (lf 138001058430984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 129752774836328) (lf 140203773485231) (lf 140203773485231)) (node (lf 3277173) (lf 130851950936086) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7231862348606289805445) (lf 107212987547678) (lf 108858631045168) (lf 7231862348606289805445)) (node (lf 134702859493557) (lf 7084333443002902364200) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 81367081902100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716307161192) (lf 134149546344456) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 96217938911371) (lf 100066161770526) (lf 14497136710) (lf 96217938911371)) (node (lf 1466523) (lf 7527091332868290822190) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 14496784422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 118756785651726) (lf 3244303) (lf 3244303))) (node (node (lf 1581215) (lf 139650057355316) (lf 1581215) (lf 1581215)) (node (lf 125907840344261) (lf 9298077857433082495048) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757367775272) (lf 1130534361507938372) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457359) (lf 118757188763668) (lf 3457359) (lf 3457359))) (node (node (lf 24741897609229) (lf 138555109113976) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1071941932593037320) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691)) (node (lf 3383707) (lf 891802890870849572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 1144006675268616232) (lf 891820490707484740) (lf 13355835527)) (node (lf 11437260579116744491030) (lf 7527172394363048755240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761883) (lf 1130534358286712852) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 738667311682322444) (lf 2072827) (lf 2072827))) (node (node (lf 5704687637) (lf 109962437656616) (lf 135247849914448) (lf 5704687637)) (node (lf 12685058221) (lf 963865983540903982) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 138001863180336) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 14496677902) (lf 3309861) (lf 3309861))) (node (node (lf 99517145063557) (lf 117660629778496) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 139646433132622) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873101) (lf 1107994370387132486) (lf 132507057873101) (lf 132507057873101)) (node (lf 3539287) (lf 891795194289373206) (lf 3539287) (lf 3539287))) (node (node (lf 1062952877763674252) (lf 7895990176750040891422) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465414) (lf 137998104920076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434528969722038816768052) (lf 7305577260705321746440) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 12080930868) (lf 11006509092) (lf 12080930868) (lf 12080930868))))) (node (node (node (node (lf 1597575) (lf 688195) (lf 1507366) (lf 1597575)) (node (lf 26941189365801) (lf 7896071241543333707806) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 1130538755796418572) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 118756382998536) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13624270987) (lf 95663149309998) (lf 972886384317087812) (lf 13624270987)) (node (lf 106115288703145) (lf 783720898397323308) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 10403102742) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 9396092940) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118209782145159) (lf 16107536428) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 9371954894725486215220) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 138001998348358) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 101165002178580) (lf 3391803) (lf 3391803))) (node (node (lf 22542605918217) (lf 136353133035596) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101424440460528091144) (lf 129752774959212) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9298240007367613317292) (lf 2056272) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3228009) (lf 891795194960723990) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630683653) (lf 16912449603) (lf 12348686384) (lf 4630683653)) (node (lf 33538661720085) (lf 9150548917749667250206) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 118757658837006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310192311) (lf 108860778528776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43432789794827) (lf 5637783619) (lf 129755526299716) (lf 43432789794827)) (node (lf 417835) (lf 9150503889449974857772) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 11007123492) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 7231862345302922264590) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 139649654702126) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 1144046258962284598) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 891820488761327684) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 882786896194338836) (lf 3342661) (lf 3342661))) (node (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 891787497707888648) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 134150821412968) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3424633) (lf 101166075920420) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2617319431) (lf 1134993975838007326) (lf 6979977264) (lf 2617319431)) (node (lf 103915996881045) (lf 1080959579355201576) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 101165002874900) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 78074720927756) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1171597) (lf 10603839518) (lf 13288407110) (lf 1171597)) (node (lf 2056347) (lf 9371765740242601426990) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 129752774836262) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490073) (lf 972885281181564942) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 12214452278) (lf 303139) (lf 303139)) (node (lf 918844288368394372) (lf 131955086180428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040960235) (lf 16845930564) (lf 16040960235) (lf 16040960235)) (node (lf 3293521) (lf 1098959680724336660) (lf 3293521) (lf 3293521))) (node (node (lf 33538393350157) (lf 6420223629252828135454) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464460) (lf 10402988040) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880243) (lf 16375832692) (lf 16577880243) (lf 16577880243)) (node (lf 3539327) (lf 11006246948) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4899020807) (lf 819749701120606252) (lf 13154844740) (lf 4899020807)) (node (lf 135802102669491) (lf 1080973873006575656) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 137998775926806) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 891789696731316236) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 117659019165736) (lf 16375513168) (lf 98966046916740)) (node (lf 1564735) (lf 1135002771931168814) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 16844980272) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 675621310516346900) (lf 3227943) (lf 3227943))) (node (node (lf 125906229502117) (lf 138551351017536) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 139654083887182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307900154029) (lf 16845946950) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473755) (lf 101165136478230) (lf 3473755) (lf 3473755))) (node (node (lf 26941189349391) (lf 6715425577628246376478) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 1130511268005314572) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028069) (lf 8707538817509052563464) (lf 139104933028069) (lf 139104933028069)) (node (lf 12215148598) (lf 14496858148) (lf 12215148598) (lf 12215148598)))))) (node (node (node (node (node (lf 90119) (lf 13087801408) (lf 12348424230) (lf 90119)) (node (lf 61026049777679) (lf 7896017198347805163550) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513254010252525640) (lf 118757658820620) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9298276040563618513076) (lf 8707601867903835865096) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13490004103) (lf 963864889196724268) (lf 12348883024) (lf 13490004103)) (node (lf 1107989974287311026) (lf 1144006672785195048) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1827027) (lf 1130511268676403222) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 107761535320076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080563207) (lf 139649252048936) (lf 15839461484) (lf 2080563207)) (node (lf 4228309039) (lf 9372080992216517935150) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 129752774836272) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 675621313334919188) (lf 3506479) (lf 3506479))) (node (node (lf 8412526037914533249156) (lf 117661166649416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1144050653250650196) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 129752774836304) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408225) (lf 10066722838) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 15033172003) (lf 14496170022) (lf 1597587)) (node (lf 1369129474381430824) (lf 9150503881753393463326) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308438262509879316) (lf 85221680922638) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672231) (lf 891813890416492552) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1207006484530044938) (lf 1116991674574110772) (lf 107759119499332) (lf 1207006484530044938)) (node (lf 1116998273120780468) (lf 7527082324569524437036) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369933) (lf 90170355744804) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443547838) (lf 666610813397794830) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 963870386419851398) (lf 100067235512366) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 129754721378412) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 118757188304916) (lf 3375425) (lf 3375425))) (node (node (lf 26940786647049) (lf 15033172046) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760746303684) (lf 1130484879457419272) (lf 118760746303684) (lf 118760746303684)) (node (lf 69826438094895) (lf 130856380489838) (lf 69826438094895) (lf 69826438094895)) (node (lf 3244397) (lf 10066984982) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221568645) (lf 756694358199435294) (lf 891820483057057840) (lf 13221568645)) (node (lf 11363716799950764670996) (lf 1117024659587399710) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415303) (lf 1071941932995690510) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 118756383457288) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9961593105863866925062) (lf 1135024762163740739) (lf 1071965570347958342) (lf 9961593105863866925062)) (node (lf 1548443) (lf 1144008871808450604) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 16845832230) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 9002749776382260445198) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777399830) (lf 12080234548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 1135012667535769664) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 118760410406980) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 972886381095862292) (lf 3342663) (lf 3342663))) (node (node (lf 11611234443) (lf 16107962464) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 118756382826504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175186156) (lf 2056296) (lf 16175186156) (lf 16175186156)) (node (lf 3375485) (lf 1062939679260983332) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617434119) (lf 810740302842593320) (lf 130856380121136) (lf 2617434119)) (node (lf 9002857885867424759956) (lf 7527091329569755938856) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354476007638) (lf 1130512368053829652) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905708208312) (lf 81373255860236) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10134659219) (lf 136350046027806) (lf 129756868477008) (lf 10134659219)) (node (lf 8389140541) (lf 900815588220796974) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 138005084799014) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 118756785913870) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 1135019264605585484) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 108862053875782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 828752501456273430) (lf 3424597) (lf 3424597))) (node (node (lf 95119232770189) (lf 1080956280149180446) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806791) (lf 1130484879725854732) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867093) (lf 8707493781512778776584) (lf 68727597867093) (lf 68727597867093)) (node (lf 13087604776) (lf 882795693897973796) (lf 13087604776) (lf 13087604776))))) (node (node (node (node (lf 1138821) (lf 13691543628) (lf 14495907878) (lf 1138821)) (node (lf 131404458745999) (lf 7527091324072197799966) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1062934733606715404) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 101164196872200) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13490266249) (lf 1144008874291871788) (lf 135254427238518) (lf 13490266249)) (node (lf 1107989974220161174) (lf 1144006672785244200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 118757323137046) (lf 1728715) (lf 1728715)) (node (lf 1139548161054572732) (lf 1062926485121794060) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 47832447049751) (lf 105564659515436) (lf 15838576744) (lf 47832447049751)) (node (lf 8523341871) (lf 9150449850652492824628) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 134150821412912) (lf 7315726437) (lf 7315726437)) (node (lf 3391797) (lf 738671705299648532) (lf 3391797) (lf 3391797))) (node (node (lf 88858040197222780681601030) (lf 138551887888456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 1144046261109768278) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497500845) (lf 134150821412944) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539297) (lf 118759605059606) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 1966243) (lf 130856380121126) (lf 1409359877)) (node (lf 12148170899) (lf 131951999172638) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003847) (lf 138001058480142) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440055) (lf 12349145096) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11610988677) (lf 107215269249088) (lf 118760409989188) (lf 11610988677)) (node (lf 516157) (lf 1080963977670213676) (lf 516157) (lf 516157)) (node (lf 138553499295948) (lf 1130512369127571492) (lf 138553499295948) (lf 138553499295948)) (node (lf 3187075) (lf 6051207674188580175886) (lf 3187075) (lf 3187075))) (node (node (lf 18790662164) (lf 11677581358) (lf 18790662164) (lf 18790662164)) (node (lf 1441187619047702576) (lf 1144014369366589494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 138005085356148) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 891813891221798932) (lf 3506497) (lf 3506497))) (node (node (lf 101716168319113) (lf 17046683726) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 137997836402696) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735783) (lf 1769499) (lf 140203907735783) (lf 140203907735783)) (node (lf 3285391) (lf 1062931982680129558) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 810737553727979550) (lf 13153894448) (lf 11074183301)) (node (lf 134702322573477) (lf 7379472340983537303592) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 16845488142) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 9127657480) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10671480967) (lf 94568603549726) (lf 118760544206918) (lf 10671480967)) (node (lf 1564827) (lf 1135039059036438572) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 138001997414438) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 118756785569806) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 16107601972) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 918844280381472840) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004648) (lf 1062957274601717828) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457357) (lf 81370840432660) (lf 3457357) (lf 3457357))) (node (node (lf 8633859947400709554314) (lf 16644964472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 137997836943368) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974508) (lf 16846258284) (lf 1974508) (lf 1974508)) (node (lf 3506557) (lf 11006165028) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134560903) (lf 1008898686447255592) (lf 129749620686896) (lf 10134560903)) (node (lf 1499191) (lf 1080963977401778216) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 137998642249748) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 738667307924226060) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 95668786282536) (lf 129749620686928) (lf 1220629)) (node (lf 12953559221) (lf 9150503890549486485550) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 12349300784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 1071975468100337678) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 112163071557696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 117653516222542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792233005) (lf 1071965573368102982) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 90170020102166) (lf 3408215) (lf 3408215))) (node (node (lf 846771849111306380) (lf 7527046288075924013086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556239) (lf 85221546704908) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329300533) (lf 666607514862911496) (lf 68727329300533) (lf 68727329300533)) (node (lf 11678277678) (lf 9002902910864219226148) (lf 11678277678) (lf 11678277678))))) (node (node (node (node (lf 1138823) (lf 639043) (lf 393254) (lf 1138823)) (node (lf 1071961176664260750) (lf 9150404802561591132190) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1098963530625744908) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511223) (lf 1098953083654029320) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11476770955) (lf 918841538044854318) (lf 1507432) (lf 11476770955)) (node (lf 106115288719529) (lf 1144046258022760488) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 1130534358420930582) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 1062968268711362572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615985488007) (lf 11543412780) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 1135006070466002996) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 2056240) (lf 7852630117) (lf 7852630117)) (node (lf 3408183) (lf 738671709728833556) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120685952352403462) (lf 117661435084876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 137997836312584) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 655387) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342691) (lf 882787995705966614) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483134469) (lf 16643981379) (lf 852006) (lf 2483134469)) (node (lf 16308920467) (lf 1134993975838146590) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 1130512367651176462) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 891787498379329544) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 918828891447050372) (lf 112155421147171) (lf 1062957271447568452) (lf 918828891447050372)) (node (lf 516147) (lf 7896107278036934131756) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 1062939682415673380) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 972859992413749262) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 16107552814) (lf 1269787) (lf 1269787)) (node (lf 12953559225) (lf 9150548930943806783542) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 1507451) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 1098979474081218580) (lf 3195205) (lf 3195205))) (node (node (lf 101166412497032) (lf 16643981396) (lf 101166412497032) (lf 101166412497032)) (node (lf 1679437) (lf 882780298318929928) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 138004547862632) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211639) (lf 134150485868566) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1105927) (lf 86867056287774) (lf 1062958370958917680) (lf 1105927)) (node (lf 101716973625493) (lf 7379481348182792060968) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 85222083657748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307144808) (lf 135249057988616) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 96217938911367) (lf 105563719991326) (lf 1062958370959196230) (lf 96217938911367)) (node (lf 2056371) (lf 819750794927980590) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 16846094374) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375385) (lf 78072305287182) (lf 3375385) (lf 3375385))) (node (node (lf 1843359) (lf 105565330604086) (lf 1843359) (lf 1843359)) (node (lf 112713432342661) (lf 1144024264971239496) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196222757233557544) (lf 1130537660042870852) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3178833) (lf 1098997066267262996) (lf 3178833) (lf 3178833))) (node (node (lf 33538393350181) (lf 139654620758136) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472097464516) (lf 1130534357481406472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662547) (lf 16846274670) (lf 16443662547) (lf 16443662547)) (node (lf 3408255) (lf 118758262046756) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 107764488208452) (lf 13355901063)) (node (lf 11437512784544503578646) (lf 900812289685913640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778323) (lf 1130538756333289492) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 90169349013516) (lf 2089211) (lf 2089211))) (node (node (lf 98966046916740) (lf 112161460944936) (lf 852048) (lf 98966046916740)) (node (lf 16980091061) (lf 131953072914478) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 108862053597232) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 9530310670) (lf 3326245) (lf 3326245))) (node (node (lf 125906229469349) (lf 123158187999296) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 1008923970718318670) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057873069) (lf 1130538759688732742) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359067) (lf 118757322440726) (lf 3359067) (lf 3359067))) (node (node (lf 1062952877763625100) (lf 1080959578684112926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 101165472776204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028083) (lf 666607517010395144) (lf 139104933028083) (lf 139104933028083)) (node (lf 12080144436) (lf 118758262505508) (lf 12080144436) (lf 12080144436))))) (node (node (node (node (lf 1204363) (lf 1597524) (lf 118760409694246) (lf 1204363)) (node (lf 35737416622125) (lf 7527172388865490616350) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158293) (lf 16845471756) (lf 64327135158293) (lf 64327135158293)) (node (lf 113038991888536552793096246) (lf 74773770403848) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7453250302387237781643) (lf 1116988376039227438) (lf 9002902928456405270596) (lf 7453250302387237781643)) (node (lf 136902151184565) (lf 8264925065921484406828) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510321741) (lf 10067337238) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388959) (lf 129751768203276) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 819742003734659206) (lf 136350985551916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 7896071254737473241142) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 16845832272) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 81370840088596) (lf 3440955) (lf 3440955))) (node (node (lf 57727112241189) (lf 138552156323916) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 2056219) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 14496784488) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 891795196571336726) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 14497022000) (lf 4630814725)) (node (lf 64324987297813) (lf 9298122870339612098590) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 118756786266126) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805189939383) (lf 118756383260680) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 43432789794823) (lf 117653516173379) (lf 130855037943876) (lf 43432789794823)) (node (lf 94905178124558540946620442) (lf 9298077842039919706156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 16845668388) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 7305649321597894688782) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 100067638165556) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 9298077853035035983936) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1130512371275055172) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 972885281584218132) (lf 3162439) (lf 3162439))) (node (node (lf 3154485291) (lf 16107880534) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 891797947497889800) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374702) (lf 138005084799080) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3449251) (lf 882795691481808932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 1144003926154002462) (lf 129749620490288) (lf 4764803079)) (node (lf 134702859460773) (lf 810740297540993064) (lf 134702859460773) (lf 134702859460773)) (node (lf 136904298930391) (lf 882790749048438804) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 5534689831825006821388) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1171593) (lf 10603888670) (lf 129755660517446) (lf 1171593)) (node (lf 9224227824150015983770) (lf 7896071250339426730030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 138004547862566) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522841) (lf 107761669537806) (lf 3522841) (lf 3522841))) (node (node (lf 319523) (lf 12214501430) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1117004865827618892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 108862053679174) (lf 15906726091) (lf 15906726091)) (node (lf 3342673) (lf 9932963860) (lf 3342673) (lf 3342673))) (node (node (lf 59926672416781) (lf 6715371534432717832222) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 16845438984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 16846323828) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 10940039198) (lf 891813892295540772) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 4899020805) (lf 864785697394393132) (lf 108863999836230) (lf 4899020805)) (node (lf 105015777091735) (lf 9371846801737359360040) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 85222217875478) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 76971183046668) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12080816260) (lf 123156577386536) (lf 16509747280) (lf 12080816260)) (node (lf 4362592311) (lf 1080981569990737966) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 14496784432) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 675621311187435540) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436549) (lf 139650862661696) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 1144050653250650190) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091621) (lf 14496784464) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490139) (lf 891795194289455126) (lf 3490139) (lf 3490139))) (node (node (lf 26941189316623) (lf 7084360459103108497438) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 891797947766325260) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028021) (lf 82472499068936) (lf 139104933028021) (lf 139104933028021)) (node (lf 12214362166) (lf 1062939679261524004) (lf 12214362166) (lf 12214362166)))))))
set_option maxRecDepth 524288 in
private def p31524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497e3cf86c98f061b24041525da2b2480292dc5330aa147e636591f90aa1113e8fc86ca889b113c22647ab8e0213bc39287968f2716a427787ab0f8a1e4a8cec4b723391e963e287a48da31f0c36847ad8f721eb2920c1df0a320f0c9205259a3be089292bc0d903f2089292ac01f01b1089e0af8226a4a7010c0485251829a048238dc7d50e360afa914c15f034248a2927c0830a860cf436586c90e4a1e0c3a386ff06e2043491547bb8c3e1eec3805231a462481a1b0c34306c149361b780c70daa1d0a925c4f30b7949261698210844f064c11391dfa3be1be2923c2c5042148f61a1804d2479491622582830245490e14182aaa48315642b844ff89fe1404014523f867a09cc29f922b244348843a2523d87aa0d7a91dc3d3079a1262226c44d093148e6310850a8bb3176416f47bb8e4a1eea91bc7c50f2613ba91ac25b0c1548ce2ae85bca4630554155522f885a09bc09251ed839a0b7a39bd1ed0e6d48b60af854104e60652915c15f0a860652914c1ff0325489e0fc80d8a44b039409247a18f421c023c8c00d003a1e42911c00d003203e23a0d1630e8148863c186fea43f12241eb521da38e1e6290dc201032548662818604a42f053409151d3868a0e848e952158a524752909c3430f21484613992028f431c943d0854e8a7f14fc21b8370a41f1e0c364520d80de0242146c54900e20e0a145c28b05960a32901c15f2405482e0af81ff0326030c904c6fd0dab1ee436a52078022003408f5205801a0482901c53700ce06521c0c5d50cb6191a1bec34506f909b603a838084d309b416182689557111c1be4aa595562c441768aa495570b9c17182e51555049e241847d063e1a9a091c1270032048a307c62b232518260b1804b0301167630784f50c1116662ce84f30b311c0e3d88702a40314d42a951ff837e08228fec52d03110a06294860684fb0a0413e82dea3f70c6c14251f98e4a1e820b6c15d006e078c0b651f78aba166a324c5d50c15191632284fd0c911efe1a184a906c51c8e3ee82bf0e661c8a38cc7bf0e311ece3e287b2a3eb05940e38028a3c3017c8f051f38a860dbe19e836e8f6b0cf403583708de71bcc3d787b4a3e308b416f51ef8b821b0a221c0eb0886106a8e7c391239d1bbe04186ef23db1f1436251eb8f3a1c2e3dc870aa3d315448f3c19323cb17043cc475d8f061d728efc7c30e11473e8e791df0105478e8e38756a3c30cf41b780830e7e477e3e186c2a3bb0e6c1c78bc0a3b7071410851d98846475e3e687678f7e1d9a8eac343074a474e0238360a3a3142c33c85db0931473e19e815f0df21cfc0ca861906e1473615f87270faa1c6a3e4c30106551ae63e486b90f0e13628e5c30106591ef63e686510d771aec3de51c985ce1a021a8c33b06a1398e01b803f1cc5471e3e1873ea38b05740b646818cda1a028e1c66d05d61a028dec6792379470619d8513072a0d428dfc6cf0de146f62eb8498a377039c07c43c7875e127c1e351b989a20c9435451aba35613628dbc677099a18f435351b582720c240848146a36704e418680c102914636180918ca36319bc30a8696a35f0bb42b78684a35b136c8d5c32f23531e2c3c6872e8d2319dc18c84c90d4e151417984ab0d22157405151a78992469633b83190d51468e21e80ff8ee21b9207dc4ad0d21028e33a868f0d221754291850a801303ec00880fe800b002400283bf014546860b180450a5609640d781868d6701441ae46b180161acc358438580ee0e128cfc6770c421a9c24385dea33b136c34d919b8fa61e1236dc7bf0db50e161a284530a920e128ccc3230d55465e2988554a32b14540b65193863e1a928c8c23505bd463e1168286a31b0b9c197518b803e04828c4c7c30f31461e07381248d5719dc35551858686058c0298028a30714941e88362988f31246238498a303457c3cd517f8a5a014c1af473b8f061cea8afc7c50ddd1bde027826101f91ade35b86f6813f04fc04f46e1a2be1b821bfc34506fd45f61a28380a2eb45d4370517b8b3e085a1fbc3f70d7b1af4373467f8cda19fa8bcc55d0b7145de073811ea2eb1f543c25173838a085a8b8c345070945be0e2858703e945b639c86cf8f721b3a3a8c7d50ea11e9e3dc87a6a2d712a41ec51698956459e17b91658cea1a428b1c7c50e6d1db63c287558faa1db235ec6bd0ea945868928786a2bf1f543e347738f1a1dca3b8c6bb0ee1457639d87830de9456e17891428d4b19dc35251598e6e1f143cd51578bd20bac34151558aba16528a9c1c50425454627e85030b71453e27884f30b7145362a28642a2971f4c3e35149856209da8a3c28f05a6086a8a2c16502ce0b7a8a1c1c503e9450633a82f90b221a4a89fc2ff225144f6895832ca27744ac195513982e20bd40f7470f8f961c3a89bc3470692126289ac411087944ce1a2854700ee0e02898c22d225944be173898ea25b071417a82dea257449439446c18d821db421e5129845609da3c8c52906c11cc637685c18f861be22dfc5bf09f6170235fc6bf0e611abe357879109dd1c163d88704a24f039c01451258f961f22891c72722431f54370511f8fb61ba63c686e88fa71f543e9511d85860a1a88dc2f503e144661978a318fa61f543934333896a12e4518433186660abc19844df87620f5a26ec4df08de137288bc2ff0661) (ReplayFast.packedGroup 6 0x1f547fa926f1d8648a4038828d0a6e011c90a8ec901223b1c139864f033214443d0920286e7482c3ea80051fea451c0308f6b25263f7c94a80e11cea48fc752809303fe068c1f480c70daa1d0c1b98437200219742345295a5263fd4002914700c2038473a923f01263d941f48ff2a52714dc2a18fea9ed73f041c78fc49ceb39d41c78e709ecb07fc8ca47d59fea482c3ea4f638a1a0d7a762cf6300c63da47b58f6503463b12948c23301d94a3e7f08fbd03463f425a8c42116a1491627383508e8300e429a91cf0e820dc2898c039239e14d489852258eb61ce22abc7990aab155c2738554a41701c41bf51af89a2054a8acc3b3013d32be6568caf0931451e7b5838f1ed113ae18d914683bb0efc1a8403586a2139c1b74005806a004403784eb024a09bc0ee8041008e00ac7fa80051d863afc72c8ebd1d72473c39a85c12456068c75d400587d23fac7388fe31f82024c19d91cf02be018c39a873900161b3c00241dd806a3fd402381dd13053fc603292830e861b5406280c9012607fc7374ea59fd63f040d18fd483bb01bc0ee46b19cda0efc7df44eb80de0dfa1f5d15924f5089e8f2927a83bb0dfc0c7d1af1fd60e547f1403580de0244037837f1fea063c0708199020200d40ee83e91d9507767f58ebf1f823f54738853707d6018c0ff928b0126089c37e87b106061c2c0a3822522420774393832c881749ec289803d0f36458c1a9418f833201bc1bf8ff50faa49bc7ef923f01c213ac1f48feb1f8239c49458537012617043d8926d0f3205047f792450a2249a47f840358332063c01a840b0d62134c326846b234d00d67dd803524123a9413791868d63482c3588ec2a41749fc76286b11f8900d693f833d1d763eec737815f23e6482404980350e8e09bc91286b489d749bc91f818f071e49fc7e284eb1ce9102e2058ebf1d72482c8f9440b88161d5c2e091c7251e3fac8f98fc4a51f4a2c7e0927f251b14d41b7528b80c607fc29b8192a5131d6c20552878eba1e7a942c54707053f7e7f0838f1fbd49be761838f1d7d49a6327854ea47f3f541c78fd8a4533b0c1ca8ebca44314d41b7920ba3c6102a904d1f323d34884915511da23a0ce2275c1ff0126150c8ca418f9d7e39c40498fc11faa07fc03184eb018e039c36a81250dfa09bc0c751cf877e47028d8c6690baa199a8d7c38f07123f9a8d3d27f1d823f5c7628fc29e2b0194762c54303fe1f2e3e591f28d6314d42aa87990f3a471c3ad836f080e01941db8e59077e0f0475e8ec50a4a0d7a275cfd51d7e3f0478a8e7102be07fc03180350126031c36986d50dfa063c0c9826f09d6049407286b09d4b49fc7888ea51e1e465e941854303fe1f2a8cac0c72412064a8abc20707da2bda3eacfe9071e3fda3e5c7470df2064a3e2c26f02451f0e2a091ce8f7344dc93747b180c6482a3d7c31f04311e8e29b91e88f2f14dc8cb479580b249a23c6c05d24511e2e035923e8a7f0cf429f47838c9e422a3c0c15d23291dfe33691ae8d231a448d3477d897a46c21e3c3ff078d050e09c8142829304e40a446878cda1a1a0b7c15d02dd052e09c814a828f04e40a34145827205120cbc15f032d063e0af818e86e30cf41b8419382be064a0c8c15f03211a76337869c8d3319bc34c46978cde1a5a399c66d22ad1a0e336868286db0cf41b64373867a0dca342c66d0d091a6e337869a8dd71ccc37546df8e661b7a390c78d0e411da63c6878a8e4b1e343b446dd8f1a1b7235ac7250d691b2e39286ca8e8b1e0c3a2455b8f62156a3a7c7b10e9d1d263d887488e3f1f2c38f46ad8f961ab23a5c7cb0e951d863ea87608e2b1f5438a44138f5e104a3adc7b90eb51b363e286cc80171f0c005455b8f46156a277c79709dd1dee3ca84ee88f71e0423d47798ef611ea3bbc77d08f51d863bb847a8e431dfc23d471f8ef211ea209c76108250afe38f82be8e3b1c8415f46ad8e3a0afa005c6ad00151ad635a800aa507150c03583e906dd4a062a3837ca45701ac915428d868a0a32136c34504d947f60b191fc82db146c0b644438692110a8f9c06b23e5398e01d8e6281f719d407d51b3898646ca359c3430d65460e1a1918281db04f407645df8cf2177a0e7c165039d1a8e33b86a28d4f19dc35346a98cee1aa21dac347076906260b18188830f058c0c3418382c6060a0c2c16303090d761a1835c86c70d0c1b145678cf6159a347c6750d1d1a3633a868c8d1719d43454383868a0e0a11cc1670471106e1a4841a8303058c0c041538276054a349c6750d250d7e1a1835e86b70d0c1ad51b7863e46da8dcc677237145fe1a1917ea28312b48a0527f80ca01ac75c41f785a60b3414341f383e60b140fb527d874245f293dc5130aa149e602383a1012149de038917ca3d3068c8f4527580e248f62a3917ca45f0e8c1a28447051946262ae8592a2631d041b741958a6a06548c492008e7f149491e4701863644c237cc7250e0106560af833d0df21cfc0ca922f06e1479e1d983dca32f068c0af91970402479a8f4c15f040247a2939d1e50aa146662669198a43b48742a84aab8a922aaa938c7870ecb1f2c3b252358cb648d2937d1bd093203ac20d435386760d4a936c65f08d149ae0af8194a437057c90d52698a6e48a2933c51324cb14c42a852358baa14a491a5263805e020a930c1570245)) (q (ReplayFast.packedGroup 6 0x4bd43bf53458b0a0f5a9a1c4110ec14bee2d99342a5bb1a6496e92faa6870c8c354534189421cca99fc41701d94cf61799164a64b11fc22c47cda64a1f3299dc311098a1a6a99cc2e902d6091a99bc52703091c8e337861704561c8c34c53358bb6106a999c1d3048145ee32892dd0d31052e34e911f02951c1e05c917a84131c1c10453318a4e060a997c62b0d4d1c5e356871704e91c1e3748706a65b08ac12144d5893a1352969c4b725a54cae2b784a70d0d4ca6253877ea64f17fc34753258ece109a991c6350c764c862c185770a154c0625e9300a63f0c1434c531d85d617c4341531b8ee610f2983c2f9260d4c5e0579316a63305c41315317815600a298ac22d04cd4c4e24483dca623071406c530f8a4a0d82390c7210f9d44ee89d8682a5ab131496a52cf894a19449678682a61b123c1ee530b85f212ac34753098e321b92983c4ab25ed4c162d9832304254c0e3e9869aa023067480847c18d7e1f02980c6150d314bfe26180c102954bf60b88264a5f717b432852f9875e0fe297bc58722c94bd63e792f38ed21352978c58925df02cc0fa517780ee45da35ec6bd07f13b262a28ec8a5db0c4434c92eba23e0522974d1bd0c154b9e2d3869aa5cb449439952e385a607c2970c4a50bce1a0a96fc65125bb1aec3ec52db8ece108a96cc61d0d314b5e0868276a5ab0c2c969c6170d314b460698216a59f1aec3e647738ee61f6a966c52b03054b2e1da8498a59307bc0e48592a58f04043088288a58b030452e52c380ee0dfa7f8c5211fe14b060228184a24f01cc89352bf81ce461295ec54303254aee3778ff0a57310b409452558c9a1552094c14d00e64954094525180e6494295bc51500621b14361915f0b821e040b783e105d206fc38e52b580621bbc94b52b380b6020a38ec53700ba0f84935822b060e0824382871ca56314dc957c5150aa14ab626486a6a55701d491e52a984ae0022953c3bf11ed4a960a68128851b108414646c98d921bfa205c42108154a8e11d816ea45314b491452a18dfe0e1c3644a0d941a05ba94fc04b01c54a76026835ca5370e7c1b052998a520d8a228c45122e14a5e28a8ff0a52b14b40298362a5271c2c11252898a6a0e4c01892838a2a47e2937c565039d497628184f30c1548fe0168059010548a60298360a44300b429891f9a3f2020a222c445087e126290ec3b706a1486e10383e0a413039c900c25701ed3fee29883e71ff51d3e1a98351094610441e4874f0eed47ae29e921aa39f095c0c351318a420d420eec52103b914ee29d802d2261469e1d88566a32f08b4144516d8106451e8f78192a2630f9c8f05001871e15427fdd21d06dd3fc601b81d923893fbe29581869fd300fc1c5816f230248027efc22523d615527e9c47d08b13f36278917c9f8b01140484fc185ea450a7dfc0b307b53d968af879b0aa13b0e07083dc9d830fa49104ebf80d6150c90d4ebd8a5a061a75cc52d030939b60228180844f14dc11343e18a6e06940c943db87b612041f047cb8a8601ac10083e70f9539662c485c896b3144c92e874087d70fac3a04ab7863a0a22506c23b00111f162fb850a8f6305040ad47a186260ce23a1c039077e00d236ac4d90e3e1e1a01ac4070eb21d5c8b191c700691ac60e6850a8193148c3344097812e073a002c0c91d723fd400286d51d7e150c75d83871d820e9476186b11d791b5675d838707423b0c75e85370d63068c93d879b22c61d040708e58819300141c38ff5141a0fa403280c91f860e947e2853506de1d0c3ad80e10d62101a064c005070e28347fa92830e8e1be43a186d50a8601941f483650f6207fc06481970f8a04243d047b1800a0e1c5068ff500ca0fa47eb83a501c21ec23e2c7c50191283600283871fea2adc7e08071074228347e280e11f7e1ac47368407244a1d0255bc0051fea2d6455b4ea58a32024c01c81df014a45b41a84ab79faa0e1c7f58ea525264a2c2e0879924f62ada5acc063074603847398ff71fae2d64049853703463d927e4c74122c61e6c289854c9ed705047b4c4d302b51f160a087c5032d2d667f4807116b13d8e1de91c0956f3d8c1d18ab69ec73fa41d08fe49d970c7c16f4ec9a2a2192a763c4ab0d153b16287854c9d5f14941b14e758a8e45c25acc3ed22e2151c7fd4b2380c6465a55bc3a51fc5089e113928a8aaf17042ab4a2189520f5a506c3ed22e2151c7e447d5a3c6101a3d8cfd91fa644c473747418072473a146c51d06a503160628a2102122c8a062c10d02162832002c0051d9501860868370800b0a340028ff524161d043d080e100c20fa47f58fc11faa39c47528537012629ec08587b080c31e840308a771d4a1f547e28e6d1f7614d4049836f0e861b543ad80c5018e101c085821d076e1ac41e08b59156e011c7e3858306bd1f56030929325063fc43a381090df2065c0ff8fdc8e83482c14680051fea06643a083e91fd63f047ea8537251617043cc927b0aa23f8c2888fef242a3fa23a0c7a100c206cc0cc808901c21f5473a836d0e86471c3ad87991d5e3f1473685350e823efc2038551076e3d8a757d20902123fc273ac061086e469c73a8fc51f9a14d432e836f08d61d0c26992889ceb48240878ff08fab3fac7e08fd51ce214dc0498f648f433da41f48ec486e707fc0c9428d86e63ae400283731d5e) (ReplayFast.packedGroup 6 0x2e846da83951b0d37260d48db497433fc437a873b1741342e05d81790f5a353c0158db5035a0e646e48d0b19b9372605d81790f5a353c6078db5073206b4622923f0d8a458c3a08d86974307746c347ad8056014c023805126da32dc5e88c71034e368c0958c931b6a1e0437685c1027a04ec903812104de11246b5922b19b91d4e04980a481770b1c16c81f502f202ec3a98497090a1eb41ee8bc303be0f0448947ad8ea6125c242804707be011c3d6475380562e84023804517f64db45f68c0b03521e0437a873b1ec6300a05dc0bb02f21d4c9b78bff181637240d68547005604f409f918517f60e642878c031ec6458c3cd85510a6645c46038447183537263a9807b02f200ac9b68bed0a36069c6e49292a6df1d4c0bc802b23be302a949d36d238a2fb28efc05f0a1e06b41c9853523f13a966a58cc9035a342a3a9c1df00f605e43a983c126e6360c02981ad1fea4a5c6e4c6f10e16354e11281f926e2038a3a9c497090a0f7416382d903ea1d4a685c05d0a6e45b2623c38707364aac6b34a5187863a92476c07b01c51eb69b987528f531ea439d835081770b641678213017516a694986f0817705e416382d903ea16a49b680bb0f5a23b45d58a5110f2328a5eac4b926a129465d581ad196523b63d688ed034e06a45e648ed91da0b1c16c81f502f216a405d855926da146c0b686f10f4e15c41e0870b14a204fc09d80d9187123b63d682c705b207d40bc85a901764db40158bed1742146c0d391c50dda17045f7805d23d51eb616382d903ea05e42d480bb26da1eb45f688ed0352302a476c51b008e15640158bd523891eb6242849702f2011c1ef82c705b207d42d480bb0ab24db43d688ed0a3605b45eac6f10f4e4dcc2b84a5184060892476c04719560f0c0448a508f5b011c3d68cab07862a6c1008ca28f5b011c0d489130786352a05dd36d092e12146098cb901761eb45ea804707be354c1e18a51035236e23d6c0bb034e23b205dcc130056125c242819902da1bc436783dd1b160f0424b848d090a124c09f813b153627bc05280bb01b2311a2d4c2c705b207d424b813d090a04fc8c283df0b52354c3d68c128ea7077c48945a9890a125c09f813d230a0f7c0bc8045058e0b640fa85590ea6342c5d08bef034216a2685c13f0276077c68583c326ea2a6a685c1df1772332410081a114991d4e022813f027a46140cc875303be1eb45dc8cc910f3080429e805d044a477c0c947ad83be0f0c4894753833215640228ba117de16a609f813b040214f402e81930dfa1eb42d480d917c20fb46014179827a04fc0bc8d0b02c61d4c01488791b92077c9b78c0a9b930b641678dc90426337410087f2a6fb017c9bdc083089e49ea43cc2c705b207d4685875302f20b3c1098879027e04ec9bac0d926f54db69be936d181d342e6858179058e0b640fa82cf04264dc49bd887926fa4dd4607537d83b2077c65b537ba6f6080c0ff8ce0a6f7125c24684850926309c1008c46a6e304fc09d80d89a1705e416382d903ea0b3c09f813b1a0e2fcc6858ca703c6084c6608879040e03646154179858e0b640fa8497090a05e46838bf30ea60f7465381e311060f0467d475397e6341c16382d903ea125c09e8485027e058c8c2875300520f7c6798199068a0f0c28c803919ee4dec4598351011e1cf45d886cb26e14dee1c58d02a6f333240ff8c30a6eb2fbc5f08bed03fe076c43c4753827a04fc9ba417982f20b1c16c81f5092e04f4242813f0ea6076c0ef8bed02c6461401483df17f60d1427b8bff030a4dcc601838911664dde04783a8a2db04fc09d80d903f245b29bac18502c613dc0144753858e0b640fa81790ea6121424b83df26e6220a442c3030659220e09e813f110622140145373a6e60f041de8bfaa6e7300c1e18d408ea70b1c16c81f5027a04fc1a187e900510eee1dd81a90346328a1ddccb3033633620bcc2c705b207d424b813d090a04fc6078cdd077600a40b184f9196e07640cd88610ea6353c0bc83dd06bd05e628285010a1204f409f808f02f1489e1d081b48ea70b1c16c81f502c632dc60781d9092e12141a583df26e6220a1fcc08f03690eee16382d903ea3374607859f027e04ec1a183451a9e35ac01c854300d60eec65b81d90a42066c8e283f90dd90eee27b8185077636d21fcc5c106e6064c9138c448777066466e83451ad601ac2a183431a9e00e45ce82d9026e0b3c1c5851326ea1cec3a2835306a21d041b7837109460eec20884bb0e3e1d4c1fc80b903fe08443f953758a861e7c8008d86a6e70efc6c3537180be020a9b7cc13181e143c16382d903ea2fcc09e82cf027e2fbc109820110f2076c5f68163230a00a45fd834517fe01ac1c587a290f304f409f887910ee00a29b6c1db17d905160858144a6d709640c14179836a058c01481790a154da62ba85810a154d9e250913d0d094d9638c872aa6c719ec2b18498a6c3044c08c8028a6bf0d0c1a383d6a6bb15fc2b9850aa6b717ec301850aa6b312dc969919b09b12d2e25984b716954d5e27e84f10c154b4e18592d2a6ab0dd41d35353891e122422c535182924d3e8ba84d89c4f0e241cb8e26a3af12942f8868723ae109a9a6c55f0769109e20884269f8f381c7ff81a51f8d4d2e2958188a6930c8c9a3c62904331334353421584320b3410a477f893e))) (q (q (ReplayFast.packedGroup 6 0x225c44d8cd9184e33241c783e900ca1d0a44dc54303fe30c41c48c4103460faa44bc89711360efc1f48c3098072fbc5f0898187d207fc44d486381be139a3c6c34509ce02345ff8d3d077e037c1a28ccd05b20b3c1088c3503fe225a2cbc13d027e2184431802889cf02342cb878d09cd001e1c48039080e1d0c3ac80070d9a0292273c497027a121409f8c0b179a360c6b383911806139c0ec898089cf302c5e68d831ace300c1c88497027a121409f84e7130332cc8c283d907522602273cc0300be0e4401681a701064aec36284e70d9a1d4c620916d19b1300e02f8391005a04f409f813b077e352c8c28cb3034e076404192bb0d8e139c38591e107d2495c6204bfb8bee177a5e1c13b02b52efe04191ef23d51e361b28597011a04f409f8c0b179a360c66c802d034201745df8db90f1a352c8c28cb301c6311c95d84e722d91e3602e81a1005a0efc1cb80830d8a1b0c8b185c106a2139c3c6819318d231025dfc05d034200b409e813f040247ac37e86ff0e16483c112808303b20e5c65991851a952ee6016803317f52ec68df80a4974300c40168bec8e3b17043c68c408b2f1c742cb838717422f0c1c78d93177d2e862cb871d070e0e6c1c98d931abd1c762cb813d027e1c748c28a7d94fa0e641cd8d4094fb2f0c1ca8bb88e3b165c0468bdd035a0e6c6018d8b1fea076494b86f10e1608941008cd08b2f02345ee81ad174202345ee8c231a16125c242813f027a308c8c283d90176149c0b18bdd011a2ec40d6834500521c742ae859703a205cc53e8c570d8e1c2c6a9808c98d307e49b84a7d875a29f238ec497090a04fc09e8c23230a0f640468bdd17621c746348d47075a0efc5a94c69811a2f746348c228e3b04fc09e91851afe1c746a04c23811a2f746428d8f1962308c65e4cb1811a2f746428d8f176206b46588ff51b9232e429883eb19560e7c0da8a7c9b9302347fa8cb117ba32146c781ad18ae1b148b1874119560e7c6c9d2ab01c5321601681ad0a6a017c8f092b51b252ec60468bdd035a2ec40168c851a16363c29a805f173647846c9cff507d230948b68ca29b1f06b424b848d090a124c65792b51a2701746664d0f9a7a2e6c6554d0b805a06b424b813d090a04fc8c283d90752342c69e8d410a6a47841f48ea51861342e0168d0b1abe14d49be4c8597ba02345d88497027a121409f8c851afe32f465891851a8e0f641d68d0b877e260265ec1ad256a017466a4c85817602345ee8bb1197a1732634c345027a04fc0b191850052013c38e8c5f05aa04ac642471d868a06b438e879b22c631a43a0812b05aa323238ed26724f614bc299871d1ba532f66118345005a06b409e813f0aba151c62b86c5241e458c3cf8cbd02c6149c8c28c690a16356c3a0927b051a14cc6c785d51b2531a609e813f02c64614014804f18d21d0462f4c57805a020c02e805b05aa31ea611c1ad03b24a5c95a86f100b2016c385822503f20b549b88c22976306b45d0cc071742315c5f680311762483c3cf92b117dd2ec6041805b1761315e0d68ba1068a04f409f81630052013c5f2812b17630b545f44ba1827a04fc5ff8ba10a6a017c8c28bfb00664dea5d0cbed17fe2e6e02f9288941b01ac3d148b380ca493238ec44722e10f7e0d4929683ab017c1b8408d811a340c0ea83df1761075604681d51a060114324cca7033e33021efc1a51981023668181d5011a0f7c5d8839b19f50f7e0238cf3072a33ea16ac13d02761124090408d83aa2fcc24b848505aa011c6798cfb07b20efc47b808d13010b5668181d50e3a0b540158cff17620f7c041864919dd1c76289851519e6014c65346498d8a457c8b1802b0e3a344c32e864919e622cc0278c57051a343c2ea82590c1522ce0158ca7141a0152324c02b00a601446538c5702de08ec11f86491a1d1c76907879f24b513fe0bd81ee87bf017466042d583aa00ac6818bf30176143429285270a4633cc27f82d500aa340c5d88399194e0f7c37a8a0c87bf1cec1ef42d59a1e329c67982c705aa010c62b826b084208fc0448a5e89ff329c6798d0f058e0b540d58bb10086315c1358421047e25220eac1d519fd07860da87e483ab340c5cd8bf3017604f409b813f19f613fc014816309f2329c66080370a2a14dc0cf88b3174215443cd87990f3e457c2e0920f238a05bc0f081d5261e47541cf8bb119ee14ec91f871c974313e41c38360916733ec5f98cf30f5b0e541f544ff99f6340c5f98497090a0d0c1a28cf307b233dc1ca83bf11660ea43a087390eb60efc1ca80df080e0fa461543df83ba33ea0c1c13d027e13fa0bcc4fb0b3502ee0bc80bb030633cc0298047194e2ec41ef81ab1a050f7e0bc80bb1a0e2fcc0c18cf300a6329c0f18047176200ac0b686f10dea1b3c9078d0319f60f041cd80a5000e020a0c1c0bb17e6341c0bc82c705b207d424b8485069614641e183df0f5a078c6538cff009e315c0228bb100562e8468583510e6a17046e481830a56343c21089949b93013c62b8045176204f409d8199025631fc903812104de1124660922b19ed2e860228bb11742342e1cc8d02974326040278c57008a2ec409e813b025631fc677920702420a4422e815a8f5b121424b834b07be02ec5f98d0707860b1c16c81f5122502ee05d81791a162f440228cb70f5a353c607802b1b92) (ReplayFast.packedGroup 6 0x2fdc91a8c16969f14dc04680570776020c36185c107c22d3c1008cf717da47825a7c08d00ae0eec29b80830d861704935826f238e0b3c039848d1ade32546d3878b06e2374c2168d2b0cba1aa4322486d811a015c6818c0b19b236e40168bbe8f8701842ae808d11da01cc45c80570f862d3c068886c969f023445c801b003a01ec1dd80610a16149429383a9113606d447a47c3877615143e18d6717fe33346448d5f1aea00b41cd86c924211f0e1dd8bab005a1f0c5a78cd919221e2c6e047c38a5e0e4c5cd80830d86483c8e3879f0aaa15443268511175a31ec64687c319312eb629f8cbb1bb234c412c93569757302c5f48bef18360e4c3c5486d811a00345d5802d10da2fda5d5c3bb011a015c45c88ed00e635e45d58b4f19b2493c6484bab89fa01842ae808d00ae0eec24682cf072614d4041920f0f3e170c2a886a70a2217546ee4b9d8a260d4244dc89b07262d3e1c88d829137226c6b348b9811a01ec45c4ab599b233849338cc8917301d407143bb80c222e41dd8bdc9303012c4c04a9d956a2a745e64ae78c7a0a3a55acab519b206746594ab5834a06ac6514a9d975a067c5d549818a4e07b40c2478d810e19221ddc78d0776348a3c6c3bb19de068c66246fd81b602321ddc3bb0c9201bc63d8c7f034632421ddc3bb001a010404643bb8dfa0eea324c0e101190eee1dd86491a051bf60cc8527030e06140f686fd011a021c98747318a8a16f237ec1ed011a021c398808d00e201b437e4731892e12141ec808d00da01c467d8c2b17e633cc67b83e9169d1bf616782d90422023402b8ab50dfa134c54e46fd82021234249813b17860a4414f846d08ae1e34062406180c2361a05dc7312389018605d806101c2303a05dcbd1190a1bf465b8d07034e02ec62280590062020c36185c119ba4a2c6da46ef8a4200fc37791c48dfb0184607813d027e058c0258cdd173a1bf48c280291a9e0d146b5806b0a86341c4c080db17a200cc0d0916c93030184607813f009604f437e8d0702c600a41a28d6b19ba0b641678c450422260237ec6fd1926311c68346fd8dfa35ac5ce8cdd020202ec6228ae71a0d311e37e8d6b173a3374039806f188a2f440d08b2295cf0b6416780b907d207fc03c8211010e2b9a37ecb9d19ba01c403a8bd1188a1bf46a78d070342089c6da46fd80ea31140388bd100ae2e7466e82d9059e1bf4683821103fe068452b839f1b451bf66228b9d19ba0184607804b033236d46938d0703fe1e5437e86ff0e16483c112808303a200bc8fe825718e12e766588b9d00e235ac1c78db4973b0184607804b02c604f409f918500520d146a783891ad502ee03080dd181d018665c8cdd188e2f4403081a11a0d01866da8c4717a200b402e80830d86471c2e086c522c62e7405d8c45027a04fc29b874124d6353c8c2807500e635ac0308c92973b311c5e8802d01762e7409b8cb71b6a0e6c0d5851519ba01749108083256a4ada65ccc47196332145e84c47817631140508c46817702846588bd119720fa46b58071017532e666e80b905b20b3c683821103fe24ba5a7c3bf0712021c5a74cb1817202844764c85873636d229ec2070a7a0fb48ca4c69833a0e6c29b928298af13140a44c4780da02ea611c07526e1300e28781a50aa12fb667d83e719ed29de891832c93c329dc52b80c113c12f86620838f18692e861f48a5a953b2a7466681a31acd2ad662081a3184d2a7655a8d8307d22a7255ac1a3149a334254ec883125d29361c78ec0917322e466081ad19b122e60d081a51a0522d626292d5223e46d244dc39b1abd226601691de912f0e4429d4881840249648f5486d827a00bc5d0920117c91cee01f85210e763fc2431c45924151e366a38d9f0716359239dd15d06a1165e1ef85151ec9139e1c783951a790fae2d483de800f0efc003418381ea475a046c86307d60b1c16c8c2303de3664273808d017621b43c683bb110200dc0ec888307be1bc437a86cf0e76060c3a09378830714940238597011e0d7c1db8753186a011c0c1927c910731040ff8cd89103328c0ff8c248f1b0b3c16c82110fde3664046886d059e0b6410883eb058e308c0f784e7092e04f4242813f11060f64440878d00520eec44b81d919560e54659489781122932441c13d027e0d0c02380289103366404682cf05b208441f58c2309ce125c09e8485027e0f643c680290776022c0448a5690db0b3c16c821107d6308c6cc84e7011a2ffc5f78be117da066c0ff8345027a04fc4368183005245f4047886490db125c242804707b2022c0448a5b14ae0ff452c43eb98463664273808d05b204f4167813f07d6218c108886d17de2f845f6819b07d207fc52d8899011200a2436c2cf05b2218c108849707d60b1c61181ef1b32139c04680bb090a225c43683d911360efc440888303b2022c55a4883994649fc612854307d2024c0ff924c910304f409f802911062a7445c486d859e0b641088897027a04fc0238029077621b40478881153a22d2436c86110da2a760ec83e91849225e1c4889b008e225a44dccab186233240ec83e903fe2a7244bc387261d0fae43182d91846125c242834307b2366404682cf0422300c44b83bb113633646648535071e0faa611cd9909ce023424b82d9027a0b3c242813f02c6461402283d900521e3443182111806)) (q (ReplayFast.packedGroup 6 0x326600f8124992b176c2854c93875a0e9c03891709923026c0e74c8d82f607ca644c24905bd321626883250d5531fe2db850a98f718d42854c718d7e0cb2636c5b5234d31a618e82de942f05c450b826298cb07242b34c5f8dd629f2628c10f097e051a626c48f07ad311e0bb81ba988b18bc1434c41845a304a317c6250c5e142a61ec22904cd2ade1168ab698730bd40be8c35838a07c22d6c5ad0b62142a3a1c3890e8530c6337919c8a770e3c29d453d80c614f2601c537180530ae1739366984f0e3c7fd4c258a423fa25acc38f16b1308e29a9000844f0e541134c1b896644d23a7c5110e9d1c7628f871c83070bac0c14145897e051260bc4c525d9304e17a92fc973706ac5cd467380ba486a0eec03703b9104e1a084128ab719cc2ad4699898a1a625e6c30b1799296e17b8a5a981f00fc8984c0b80d64af2603c52b26d52ffe252931c851b00f414644518a8e11425fbc2ed26552fce028929a97df068c9454aab868a2aaa29fc0690a7d2fb6847864f211907b629381ec97d3014c75c4be580a647f25f0c31122421f4c2628699028e1844080845897a313143e387d122421f4c35f81492676080c8c6469986221a625e6c4bd25b12f0e264831f0d4d2efe25484e4977312dc26c4bad8b6646e25d5cc09180e12625d0d1a3028d2e7616682c103e12e6625f810b028d2d3e26c919b0d312c8e18d8210956b134419286a694fb0ebc251847a94b717fc3464a1785a60b0c0b881f0941b0bd4971826493c30b9c97048b98b2203ea44dc3230b661a92441c42f0e3d21b631392388f870c9426891b90d4e16bc91c4795864a46ba1e8c2ff065107b602581ed031109ee1e583d1093109e613d82b704f10f8602e83e08f1b042c0868a168deb04f409f86f48f03111c322474f8a66193c2a9471d847e05ba37ec4610ccd14ee0358ffa89cf00348be43738f2245f216ad2730325057603980d880b3057402c8bc905aa01b437e42d5859e0b640ae86490422021403883bb1aca33fc61e8cd503fe2e846bf415d82ba0b54038864885ab057432482d506e60eec03082d9059e04ec03682110e3a357c61a853b0dde139a38ec06d189a0eec1b982d5059e0b640368211027614ec030838b071e3504377c52523a914ee04289e085ab359c02c8bcd1a060eec16c82cf1b06192403682d517c2084444183e9010a296a1b9c78d02b90b560368cd9164631020aecbdd00b301ec030853b00b20e1c39f8a7d00b214ec03083870e7e352c1cb8d8280b314ec1dd80591a0605746a5803319b20dcc6b382d50a86017404187c30e3a1b0a16ac05919b2017429d815d1a9600cc03d83bb00c20b540418cb30d8a149c4c081ed0312458c0dc825704b231b41468dbc86e7016466c805d0a76340c0ae8d4b00660eec030813f0dde003403a82d51882020c65986c50d8607b48b185c1016e0dcc1db92448ddf0d1402c853b027a04fc3778cb30deb058c02580288ddf14ec02c8cd9077601740ae8d4b0066020c362915f22c6148416a835302de012407a8c6c85ab05746a5852100660eec09f80830dde1b140e89163243a02da0aec061026f1494026874e80b314ec030813f00b204dc01580330062226c05b81ed1fe904de02c813707760b5402b807519f6057466842d580b2334402e8cfb077614dc8b6815d98721b243ca405b80ba1e8a02cc059001a057409b83bb0dea020c02e805b18f60b5466a46f58a7601640258049009a004c0ae81370776483c3cf86f50f0201746344781a41e1e7c3629163068a0eec0308cc9156a31442ae8547051a49ec67285330a4633a42ea850a8deb32ac65186718a26124e29b855080b3057409b83450a760eec030813d027e124c1db83d500b219c404186c50d86458c2e088b9238232ac66481630f2a00a403a886c8ce304f409f805700ba00a40b18ca280b314ec0ae84930776016403083d5076e0eec362920f22c61e7c8e092b11991124e09b815d0a760eec09f80b703a2124c3c086f5241e0166041805d00b20374613449380c204fc05b81ed0776329c651805d0a6e020c361920f0b821e7c3ca83e124f6124a0aec53b00f601840158033006200bc506815c892721b40fc8c2282bb32ac62f8527130207b40c48257037104de29d83bb00c204dc0158033006200bc0ae83d51a1e317c29381ed0312095c68c415d827e02dc0f68670826f124c0ae83bb00c2357c02f80830d8a458c09b83b7173a226a09bc3bb00be020c362915f22c60184050813f016e07440f68781026e19c67578caa892705741dd84930d8a020c02f805901ba30d2249c0a10776018424b848d090a124c09f916322be2d3c33891c1076e02dc0e881ed0f0204dc6574b4f80c22836292874f87aa0d8a338c3bb00c2343c69e81690a6a478406e83e910d905760258049009a02841dd815d0d8a020c02f8d1282bb0eec687915f22c60eec2898353026e319465680f502dd04de289833b077604dc02f853501064784361920f238e1e7c1b8874f0ce219cc5cc815d0d5d22e61db83d519f64704679474f897614d4289900106a20ebc3a7489b87aa3502436c13f186230941ea81ed016d1f0e02e800d005645b229dc3bb11721f0c44d886d17de3334670853b19a121b61dd808d11da1f0c45c889b10da01cc5a78bb9005a00bc5f98bff1756304c5f28a0d0a22) (q (ReplayFast.packedGroup 6 0xc6c38353c7861a04e49e346af864a1aba9e4c30d173118265f493310c120f6a9e3d1210e2a1c6c0a1820504e94f161159396a7370c249cd53c38a56181a9e0c29b03ee2c8a9dfc52b0c194ef629381889acf0a846b353bb864a37649a38124a7730a0c15352e385fe4b8a9dbc4cd0d51325689b8c9509314ed62c685fd0d191abe09d8677228a1aba5c6c30917194ece09c88e2a63b44ac3e4528b82124c72096c12d2516050a9d8c1a5202d493e185924ea5d70c6c97552cda59a4cc434653af8616131408491bfa37e051a9d6c63102414eae179937986264de29d4c207202d09161718244a74f08cc8fd53a585ce1a129d1c6230c5a4c829d0c1fb04e947462a491d0a73f03d4213539d9b7a185c9cdc6e50e3237029ccc6e3272f06fc17486ac9b8308ac6e0539585d61a1a8fdc29b23f54676188919d260113ae05c84ea91730be445c539385f217dc347539185f20b7a9c7c5270b254e3604e83b4a7170c649b552b186224ac29c4c31b1c1549fe182927ea70f10642ef5385883203b29c1ce451ea604ac7d35381a2421f4c3834b77897a13045bb537f85c64dd2927c4bd249d4df607a89b2a6f7058c0d9537985320ce20b9c173016a07ca9bac30506594dce2c2868aa6e31c9c3e993008e47185c391536f85fe0c1459d5367821604ba97ec4ad26cd305e0d992fd037113ae08086110b3e13aa391c30b0272131460b8723017206f4108536d862a4dae1518338a6cf162c9a5c5fd0d15364e18f8d928f8b12b407d868f0af2162c3e2532f86260a5c19c532b8bda09120b4c5e102d13166161828898ab315462c86aca32b0c748ca420d841a2c8a88ec3130c56447298ec3092242050c989c0b90421083616991fa8137083404d52fd808a4d2a36ec6dd0e254bb62938045030d4bae89087d31a8e0b4c38342438ad2173a0b4c16904854b9e2f08664a5c744fc9b283288e0f0c443834c518612314296cc7c70e6542662f490989d7b014c75e4b8d821e12fc13b9309028d2e2e18a83388093012c024826296672e2c5998b3a97172e2c5c9861917192e2e30b861d171531fe2da8c7ea4b746ec92d52d785ee00549ad92d584ce013c13252cf808606c295ec64521354aee2628311028d315e1888c56a56f011c1ed52b5a4b601141314c0f870e303a958c32d224636f294dc375075528e6086810914714a5e2cf929381720852945c6db0dc94a2608b91faa507148c2ca527f8fba1a6a93ec165042549ce26686aaa4df4c2413a5267a6760c4426292eaa4b7098c8fe8184a4b3453c0c252578b3e1a5a927c61d0d3949361168601188947b633d91eca49713ec2ca52458e3606f410b523f822e044401451e18ad24782657c679195d357e17b93268137026c93746af895a03ec2bc8d5e8bc7178c35752398c324b5a91ac41709310cbe172832ea4431b9490ec6db025d372618e8dc8a4371f1c3424d47898a0c4489087d31a8d480618f932ea3fb098c29582668f73053c3dc51ef80ee0492634c22d18d1478668786e2a3bf09942938cd0a3af0bb497051bf8dca1b6c09651af8fb61a7265bccb705bd468e25685850d2546763ed86e91731466e182832e95870c3c5615199899e054a8cac4cf0236054a561cd4f158545b618c83388b8b148c2e250118b5e1a926b7c5ab1add3f6626891369f77186470fc411174312fc5d04e019c023f648088e1e9c0338040d281ab1f75457603682109ecb07a41324d5f8cea2ad48dc84d10a8a357a706c2f504923d92700ce01033e3832898c363252a01340f7512d802a009c07c508f85ea180c2c6868ca003161c2e34ffb835a068480d4cbb99761b926a5c4150c4617e466a4b39862213146a5933a96672ce430a8b329c170c447054e239c32388c0d18e4e9fe308b41424fe98c2208627b2c1e905bd36e66dc8e189d8312fc1888bcd021e352a75cc30f2601093612682de9d5f08b431582869b4f369c752c06f0249382e0e2821122a602e42cf8c57223e4cea6eec7150dad37663158ab49ba70c848964c398b0630e26e4c63102360a226e0c10904ed36f626291b49b73382c0cf8e4e9aeb08b46918d749b6b0bfc19646f38de617d26d3c22f01ce098a6d1c2e70d05364e31e86aa9b1f071417b85870d2609640f84d8b8982269a6c3c2e51235360e2c38a5a9aeb08b4380831b0cf631126b7c575234d35ae0b881f29acf18040bb82689acb16240f947c3a37216ac3e14d5fa26e028a6a9c58501f5353e26092e68fbb31c43ee4d4ba23e051a6a3c699258e051a6a0c167197934f60e293048e0f4cec3838c569a6311f49894d2b8596098a693c67b03920b7a691c2f502fa18041324d198b3e1722370c6e10d0d344e0b881b29a1f44943424d0b827a08bc8964cd981ae3362683c5e7259d340e49a818b11fd33fe257849899f718141334cf78bc21942679c30314ee2e62677c4f1249533a6086812e99cb04347c94ce185a60b1416c86b099bb0b4c162826499b303540144cd58462177a668c26504ce33360278184999308c42fc919e998b129c4cc4cc18c52466265ec22f005108268d9830d041132ee36d813298f718ec63d4cb9992600340239171075532de1d883b3039d1ac68a286b105bd32ce1558cb182e206d2657c23105bd32b61a18345074d1e9e3d386f0995705f40f94ca794ee46d2651d1230651) (ReplayFast.packedGroup 6 0x37345a6d25527852b46296867b0cea09640b88dcd18320f542cd41299b8e0664617853700ba49ac5f7945f0a8a322c1f081f91aee3074908924104de19dc3cc91c70f6a10b430c861d0b7e04a41508171053a2b4410f8b4c82532fac0948c4b17c52fae5f58c4b83da173a60ec05d248209bc6258c1d010600bc63b825703da44546018799238e1ed4216810d254a326a6bbc5370cf219d4361920f238e1e7c3da85550aa2193430c851128f6376a645d45f0a8a151c5f786790cea30dc6bb921119164afc907879f0e9e15546b9864d28f709649e152bf80e601749208083180200bc04a92bf18cd1b2e3a386cb286d51e60199436a8ef09bc90b54758cf60b6c16886770a8e4aac10885c2a8e70e5c6c25471a38e1ed42169216a8df517c2a38dbb03a201744408d04a54b01cc07392a4a3d319e433b86410c8610b413791e90f6951b633d849505ba122c2418d591a7e0d148e85467805a00bc5f3546580ee11241cf837e985f1c2c0dc4863888e192a385c1af185e519c3858d21070e48bc431470ba8ce30bc1c381af0e16218e9148d1d0716346a385c70b185e0e1c245849110c61c2ca338c2f035e06640388345008a19ec16d849505a219dc16b849102c6038406f8211013e00a4076946928de5194a36546f872a347aa36cccb17fa350c6198d55012614f2a34c52d17e51c2e61783870e1651a4a35c449258551a60d78d208e17519c617838724521c26384838f072a34fa384cd610716350a112c2250e121c2c2e0879d1816153c2888ce6a8cf06bc6924d2f8cf619dca324c2f835e349406f81af1a5e33c42e08cc717de30baa32c5470b8534be0d78cf10f3206bc0cc8d2f1a49518e2a285c2a8bf19ec33c8163068614b4285545d83f2170a697c67b092a0b74245848302c651741a286710a5a47446974671998e19c468d545da8ba517c68e8d1b0a26308c68f54618a6a14dc667545f8cf619e40b183430a5a142c2a28d2f9a4234cc90a874f1a5d517668e8d2d198e1f2c68f545b8a2614446ab545985e61a3aa2bc1db2389515603181a303fe0b52739c1db1ce5514e14f8b8aa8a314dc2a9544f87120ef428c836f00020d42a26c55903c615c216ac53705a9512e18182e304560ca49e38726a35f131418791b30b4e1ba48d754499772511e8d48db4a88b0c142509426a64f0bdc2559326a887042491091b4a88301bc929543f9c9643541c890eca87b435485a838921d950ee1d883dca87309bc2e0922aa48300b4920543780ba49060d080828f6b150c3da47a9878600e43d49240a21742d488584211eb11f763ee931ea86b12dc979931ea867121c272543181c20f6aa17c0b303e550b61779401067150ae179868ca85304241848c88a84f0b9c5dc8c7198e21e3a26ac7bd1b450ee62f384a70cda104425984d50f0a1e1c3b2912508461a0c33f82b307721d829e6d3cd065950961798d52a79b4f34397542386461a92a10d1a926e9469e2bc91a6a83f0c44980541d85c60cb2a0dc0c10d79506625984d88f9b2ffc2f887cca76b0c3c5a74eaf852a3aba689c2a11a2529360328a4c844f068c113538785f24ed25bbc4b716ed31b60e68c6c998b12846624d4f861e353a38ec03b0e3908de11b938688a301dc228541785b201642b482c703e950560188ff4832b01ac0ca4035871200d296ec30525b940a60d4819b2051504e318845497a30c045e85303896e4c0c26c508b8892422a833c30506020bfc56e4e319c620e547234ecfa0ce3b3c77782011da9419e8179067201d50461768682a81f0b943ee49e9896e12e44f44d0f85ce343aa06c017001a02daa05c81f107e179c41c5409896e12e42598a40a7e30c0c5cc508b80ee0e0a81fd08b207d38e69f88e311c72391a9f3d3e71c8e068c708540789e20e0a979d2f30fb5501625b8bb9060a4c0e9818784a80712dc98f540185960b0413251ad896e0c148d653ff89ba46a419840e981d203e29f9c16327e54ff61d4834306aa142a9fdce0104a634145d993f9834a330a9fbc3051861386e70d8cf0a7eb0e648524c69827631a270dcbb5035a3492707ce0f1c354fc69f890af071a433a9f9c16503e138e61c58e38a7e30e4c1cc909ca7df127c24e8aeaa3370b9c8cd53ed8a4e166a9f5d22907b53a3e0ed81d91d1d4fa68bf835b0d6614a4134508b9c5606b484552198a4648642cd53e7834206b48164b49894212745a453e5a2460cba9f1c7250e5d4f8624f849d13294f7e30b89609177127c24e88ba9ff70bdc9ad8692969f12dc5a74e0f9ff64f7c0d18e0ea7bf3fec71653dda7b638440cd8e04a7b7069c0d08fc2a7b30c3464453d782c606c29eac0b100514f4e29392c082f313c40bc53d1894212744dc53518a4a0d6a9a7c2cb058209aa89ec04304d544ee173832ca0370b941738920991312e49a7814684a7094c6444ecb8cee08b47654fe19fc2406c0cf81ab1c1d406e70181a51f793f867f0901b033a38b270dd0071c3606948204ff180e63fc259fc4a1093e2cfa65ed145197a0b7a817c20303fe40ba833c20720cd3a06173913a96cf2784173913c93d73a040f18fd693bb128424f849d16cd276e4f589dd043e276a4f5c221044627aa8fec4b906064d4267dc2670baa47f467d53cf9f0638740958f26a79b1da426e53cb896610e264cc01719311c1e3e99121038a))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc30d8d61186e333c67c8d7107da1c2a30dc2d105b6084433b85bf0c361bfa385c1ff15ed1bfe16882db0422341433b85bf0dfe334c6148ce307d2080c57b46ff8cee16fc37f8c3b189208041f38af68dff19dc2df8dbb03fe0fcc57b461b871e33f461d8cd310c6363210dcd4d07123612103c3871601015e1c38057040e0254339405780ae086c6a6855999b602545f48d05034251ba10dc057070e0e6c10d437b8c9a193c68d86ff1aad0b5e9148d54843748a46a1420780ae0e1c3c04057868a19ec16d84950cf20b7424582d1090619dc16b816306761c2c28983990ab24744285852f0a8e2c1402b807700ea01c41bd8ba9051e086c5d28baf17b62f5c139820702be2b6456b8add032e168430d87aa960b1c2c1cc8387072a2f14580c0951f89218e0d18063110115663858399070e14ac29384f10a260cec16882d704da3f3402b807700e22ea45d78bcb17a62f645d2853728ea2f5c2ac820710c62f6c3a282850aa5218e0af85d104e613bc37c81968e170254a398bcf070e19ce0388fc48aa719e433b854910c5124e0198f62812b1c2c0cc8c2f1b8e02545d7849319962b4466786730f36458c2a946738a26308c6694553812a371c3858baf0926332c1cc8c2f0332335c2a98ce70ce61e7a568c39919ae154c673874519d61d3c3cd879f22c619ce90786728e8b19e433b865d0e8919ce019828d18a6013c12b80fd01ce4acc63e44938e1602545d78c2f1b8e06642498ccf19a614fe245834302c614b4241867b092a0b748e88ceb0736335c2a9839f28d2339c629874f005e1e7c907812b010631f402b8b0089271c2c04a8baf185e371c0cc8cd70323334c2a98ce70a220e4c02f945f00a6309c6118ce30f321e7c2a291c7241e33ac29f808318fa00bc9048c52812b371c38580950ce62b4404a870b1b8e066424987990b822ecc3398bc100d647ac5eb8c0b03f22c142a28bdb24222ea429b8bef174a064413791c725721ed2582c67b0cee170a339c0950e162f2c04a870b185e2ecc6e384930f3217045f78ba50ce6066429b819104de19745ed92111752112490b4b0188920dfa339c70b012a19cc5e54781a4522eea339cdc70e16025461781990a6e2ecc24987990b822fbc5d281910f02471c3398bdb24222ea45808bc100d651dc2168ad106e12c0603984491cea2ecc16d82d10cee084c5eb8201160a18745804191832248ac0fc8201178234bc5eb478189261e642e0870b185e02545d98dc70332193437f8bd90c9e2f6c5e586738ce609bc1419203175119ce33c86770f0245345e08ebf17ad124e3858c2f012a371c29b81990cf6125416e848b0906058c3398bbb068614b4249864d0dfe2f64288864f0aa22f6c8e88ad1a3ba2f1237fc6790cea51ea249c0950e1630bc6e385370332153c288849317b119ce38580951b8e14dc0cc85130ce62f642a78bcb0cf219dc326864f17b61bfc1c58bc10e8b152422386408dff066493d4673812a30bc38584938aa62f2a04acc2f1896371c04a85c10f32124c1c981990ce614dca2d85508ce7371c2498393012a17043cc805d185e0664a2f8b4d0ce630746884673985e371c04a86ff241e17043cc849307262d343a287b5085a01749208c031b8e06643398c050c9a371c61781990cee0a4c56886450a22193c6118d94980b30146118511183207b46e64c059b1207b460246739b8e06642aa4493812a17043cc8dc70a6e30bc0cc86790cea124c630852d0ce631d6296834302c631d42888daa98c314dc6a4839924f5124e04a85c10f321bfc9078dc70a6e30bc0cc81630aa6124c1a1852d18ea0174287851118c234446b98dcd073649041cf873f183131d663a839b0aa131d633d849505ba122c2418d611b2247449348d94892730bc2a980950b821e646e3819928b6124c1cd83991a85025602e8dc7033202541c3839b072633f45f791eb1b1a35849558c3a98c314446c845538cf219d412c865f278502566178c4b033230bc6e380950aa631d43cf920f28f201740cc8c2f1b8e02542a9879f241e1e648e391eb17de14dc935826f07c207e46aa8c3318ee484464380731a5e34fc3da842d230e020c0178c6098ef355433d867728c6356263ad45b0332124a2a9c53700ba49ac13786790cee33d42898c4b1a2231d42a9874f0c9a345468086430f02307467c4c758066497a625c6790cea09649df4095812a345a094c12928be017467c8c1d169a344260ec5110e9e34542a28d0d184e33f25a6c52d0cf219d4339c2590c1904a6a2f853700ba49ac1378799238e04a468685470a8a33e468a928d24223204a388c2d07d233f2094c673185a1e7c907805d010600b406e8bf4812b01746e38537185e06648f58129012a096412b8dd118ea1444017844f8aa2113ca1b409580ba47ac5f78c490a5a0d0c29b926b04de19ec24a82dd0916120c33b8163169a37548e88d7117d6490460a81ed1b96300c3cc91c70f6a043464b807301292fae361920f238e1e7c3da8555085a19343224b4d80ba47ac5f78c4928be19e433a86112422152c64b8075012a3054920920f0f3e1d3c2aa8dd10c9a4f0a04ac05d03da02546e591851806039c3cf8c75241e498a094cdc717de517c0cc853700ba49ac61786790cea15146458d77248230740948c030e9e2b445f581ed169a30625f5c6790cea) (ReplayFast.packedGroup 6 0x2b44338403d9a9a341466d80330a320ef41468350800f000402b80071aa236dc019851319be342401ac1a50a6e113a003c0db00da0d140008d9d040e015c04a867902c6260401e80352642151c00383bf181a30545fa8bf10a26016a003c16300da149c000800700ae35342d1946d19ea332c1bd805d0f2d036e0368207012a0b6c16882d50b46167c67a80db0426332c1008a5885ab01b41a28001040e015c33c816300660b546db803d006a4c84682852f0a8e336c6dd84e98402031a16ac001006601ec0368d9d05aa0eb41038057012a19dc28991c10e6a458c2e0879b01b62a0c27492650da113a628980db00da000402b8cdf0a6e0174a28926b04de185c2a9911485ab081c02b809514ea036e06d800127f2341206dc001035a068466d406d800201ec6ce8207000e015c04a8d3f1ad20ea40368d6d1302300467c83bf035a29d2036c0071a7e35a46ce800100f60ea41038057012a0ef453a81ad19f1000600380011782001c6ce8d3f1ad233e403680e1180101b666794610c3500066ce80950002036c0368bd3177626043688ba3176614c430d8bae80db13a42d186d10bc613a42d182d50da201b42898d9d0e82458c3cd80570a9a14dc66f46d1868a367404a867b0cf2058c4c085270a1614bc2a38c151a1a338c30dc1a30f59168e1a2867b0cf2058c6a88d550a4e151c28544e9840e001c02b816309d23544293803528da33d40e88ccb06f6068c1008fde89d314c46ce80570a260b54036854d0f36458c3a08095092a122c24184910b4501b6326806d068a19ec24a82dd0916120c0b18da51b56149c32791d11b590b560388045012a1b4206dc001068a36741038057012a19ec16d867905a2058c6db8d4d179e26042938c0d0a1634141df8cdb0a8e36ec109820109d22b92000c05701b6186c0008d4d01be310c0708d0514a23032000c071008a025400086d11a9100066ce83bd008a15a41a2820700ae025433d867902c61bfc2a3850b0a56000466b8ce700e20e8c9298b5118a50006038800103461b4468040018a6e151c287867b0cee15443cd91631ec60004a2e82d48dff338c68685c903462a02368c3a30121186e06d83451b3a015c33d867902c62f3c5eb8bbb0a1e151c285852b17b215c430d8ec50f36458c7b18001175e2ecc0d182d503f234ba30dcbcf0a6e2eba2b8c64f17b62f2c3a28bb481b7036c5d98d9d01b62eec1de859f0ad2081c16d82d1080e17241098aec81b736742cf8569040e015c04a85710a1e186c2e486d1077a1ea45a983a30dfe036c60446ff9502167c16d82d1042e2bb41018ad68da3143c36880db1866515466546d18ad20b6c16481f517fa0f040ef8aba8c37015c6ce82070b3e15a467a85c9077a2d4c1d18d008ae336742b48d4d077a167c10380570b922d4c274c3a31b41102e0d2805d05a9101e1008bae851b1cdca1b40c7834201748a39436806b19ec33a93ec800f001c2058d8519fa068c66940078f56025400383bd077e00d437f8db6806b1eac00383bf012a1c2c3d58007077a102c68481a319bd001e6e38207006a00f4003836500ae025416d82c90cee031c3ea80a103ea0a340229258851b0ea45a940c785b60b4433b82110b7d00d602b8095051a00d44c08c0d0c361f545f14035851a1eac205805715ee36dc6828c0d006a310c66d81a101b62f3a01ac51900ca0fa420380350eb21d5c00187a522c6471c368944f018e13a410e857095ef0a3420580570faa186c56b47d588162c043ea8cc3035a036c5d747d5881606940d180db1765186e1f487d50f010a362e787ab00ae0a346e385351f910a36293840b19da0a340d2861a851b33b42058d1703462f3c326840b00ae02540d18d252342013c6df821b18de0a346e1474380ca0fa43a14ad7988630b40d18c28800f001c6dd8007081634340d18ce2800f081c3d583e7000e2bdc56b803d8cf619d49c740078b921eac1f380951302081c33d86750a4e166c0e88007081600f41df8b0197ea068c5f8403d8f560f9c04a8981040e19ec33a85270b360744003851300ae00f41a891631601001e0038c0c807b149c04a8981007a00e45f38b05809e2fe2580c3e700ae1d642034ad785b60b441098ad695ef0ef45ae4ad799be34241008af68f5735342058ccb034633d23c0c06507d24a32205cd5d0f02102c10380951b3a0ef454047818486102e2058d9c8b4736944c08baa8817081c20585a31b6e025437fc9811819168e04a92a6881714d43d685a30f0214d402b840b0dfd1e0633c86750a5618143268dc716b2373c04a870b9302307a37fc0951b9a260460c45a38b4631e49548d1e8b4731e437f85a28e131f2c6e546ff877e0ef49548bf9012a260469445e381c230422d1c207012a23da036c52b00d90a366a6851d19b601ac2a1815f067a19d433b8421051a1cd42e091c70dfe1ed48f98545085a36ec322826f032e169c2d18b870bc62e2237fc6790cee190421687b519b5186e0d08d04809f013c8e7421b9b8e193c6ef406d8cf219d43024057870e01b410d917f00ae186c1c8838d1a85186e5e283891775015e0368387043645fc02b8bc11a7e0e5c6b0421b870e48a4103c095092a120c1ec898107ad01b602b806d0e1235a402b806d0e12086a036c20700ae0e1c04a8be922fe074416882db00da0844164867725e2)) (q (ReplayFast.packedGroup 6 0x20fc3f684b709420bb435cc6b90d091fe61c58e4e8fe70564416428d851a15523e5c00103e11eae179833886930b9c8d5434585c636d202bc4a12851009e18c801d85de29d200ac55500ae0d242698345004e00741a184650752005426883252776037c0a9401589a60054193815a8ce319c49f845078216322227bc4d9086b0b9c638437b86461eaa168c3ff09b5015e00a83270cee134c0ad813b14a2126c1bd822505a2206425a883f0fce0b9c26c87870f1e015c35f8db5066220041118221045a1fb46e987f285a3005419384d302b604ec528912d0ae2126c1a188191026207c25a83af07fe13647a98d9b1b2e0b44856437b901a134c3e54057a24a1fe441c8733107d008e1929346802b201c18c8023268e141c27b8027003a005402b8299053e0a8c09281871fea0dec32e8ab50fce40a42fa8f8086f7005427b8187003a0dec656809110d64f7482d4057900e008c28384f7002a45b417882ef03123fd421a80570fcd008e40384d3003a008c0aa87e31522119c26692fb15052a4628390ec95070364541405780ae421a21ac435054606ca541c50710321fcc0608eea95034b943c3482581ea510a338d17509ad141e540823b0ce2134c27b8027003a141c2b88825100e46dc0aa81211506181c2fa846728163eaa541c31f053218ac62c9378904b19c454088070ae20c6441f8819080220341128a83268e173c41285690306207a541c83f047613dc28388390c0e0aa484c4a8195022004403844f0ff12a063388571100e20fc0aa84a128521f8a53ac29f067119c63388812889f0a4422745a38b4622b252ccd2b0671294633b8fd8912f0be42c3868c91030be497b4571895a15c23eac08102691f2e236837a86934d1c19283488f6b04d436d872b06590d261a28027003a0d248db84cd0c52047c22d47b3a7e2042c9104209837e030410447ad8b0e4cf23d5c5b3042d1ea62c38c348f4b44ac44247a3898604e42088c5f27e11e861718cf28e770c1439d479985221e823cbc2e719e509a60c282688eef179c740473b85c64dc49ba4737845618645c647359fb63f2c0d08e088e1742b41e18e928e1305543f146ff85ce36d2368c31305091b261ff877e8ce30ffc40c461ba8422ee22fac82502161f8a2f9c305169d178e18f8eae8b470ffc45742d185a21e122b8c34706864d122adc4ab0ab3132427243d981660f622aac34506860e9c1bd880c8aa7131c22a454b8352066c816415f82be414a22bc4c708ad14fe82b8fd503c639f229bc31523b514c628d94568a3312ac274c4c709c9124e06f8ee689230e2c825448b83b23a5a227c2ef22d910d627b801505ae4e2c177818888170c4c19c93ab05de20fc5ff87f8880f12a49af42dd85ba0d141a3834906f60a3427084e3071235e46be849886f70d141a1943c85bb0d141a1943d068613842718d5d1ab644da16bc2f127150b56177945285a310743b0428d89c2138c6cc8d9d226d08961a2834326ed081e27181918cee132489b415fa0d610dc7c1412981c23a347fa81d920b5036e2ae8561042d031e07a88fa812b0efc39d405b83be220202bc1a9207900f68b284ab02b5001e25594588003367400092950a5a00f48ea809517d20b6c16880070426396402d80571a01016e33b8a97150a29742d38da880af000402b852d007a47540d18cd6800f000494a852d007a47548e98057000e517c04a8ebd17d2122c33b84910a8a11546d28d0119ae36b42c481a315222a5c30a861d1a422a4c14a8a6e80af00f4000805b074a368201ec001018e04a401e85591ad100f60948095000214b406d804f1d7a09640638057007a35cc6338511005e33e401a8cce807b000409480db012a3af401e853f0002517c2a380951d7a04a401e80db04b2031c003852f17d207441a5805700ba0894041920f0f3e31d42a8839f0a220b5c4408d10825302540008ebd01b609640638be903a2517c02b8bc117b2151c5d98bcf175e2f5c2b881a3080e3f7a06dcbb5018e001c04a8d2913023474000945f0a5e015c2a3815f19e234b42748cc6818f036c68280570002517c06d8bcf000e14bc04a8be90cee04a46db8cdb1302057c06381f90b7e162494a412999b6015c0d087cb1b75036e02b80db02522ecc5d78bd703461f2a094c3650002517c2a58007012a3af402b867700be00f40948207010600b40c889810e123422103c6c328722faa0c8cbf50f963052094c007012a337c6718981112e2fc206dc001012a3af406d803d0252335c0c88cc6825302540008ebd007a017c1b2800700ae08941038cf10d9204a2103c057040e50da112c0010a5a0254017815f130231cc0278d28840f0004a2f854500ae1b0c90785c1238e1e7c91587b50aaa18646bb8d3282bf00042968095005a2c14a3340db8002517c2a2859f067a001c29780951d7a08ec5f481d10a5a015c3358b9717662ebc5ed815f03462ed412c804f17b22e9c2e8864f0e9e1444112879b0f3207ec3d99237238e17cc2fa87b523e6129420f843507c6156c3bb406d97d202cc8bf405ba452000201ec07b05b60b741688e1b035a4fea003c0010ad202545f482db059207d404a800117d202cc94a4001800e01b40008d9d00ae00f4287805b19ea332c02e840b0f4607e46978d5480b736740038057000201b401e849322c61e6c6018cc3035a) (ReplayFast.packedGroup 6 0x59c0b180f904c52f665ec8330911b222c43d85e91119302e26492fa98134eb4143428585820a122b3c57318121aa423e848922ca0b142b34c0985820b348b284810acd301655d9192980718e45e74c018b661aaa10bc21724fa2bda5fec31505de0ce253bca77028d2fe633684a50e3d2fd60e691a697e3167c6184beba24646ca3e4c21f0f912f9e5d786a697c712cc5d14bdf882e044c22c4bdb8c7218cc2854bd9a35213625ebc59f04492f3e26686a297970c0c365d221028d150e17b868e83d7132425586a7175e1aa205dd41b236501760858e1e806300c40ce805d017649aa0f4c1e903d60b7a0eac5430d9607525e2c4c90b7d2f06347847d090a1a9c8a2886c9777077c0524a7589f60a5411684f114e92ed65f493d307b52ece17c9393270e45942bd850a975f15148b2855d01452eae3158bc2975301d41bf4ba78aba151c2854ba588c619825d1c49d09b12e5e17392e122561bfa320c6471d9619025c7c04d026e0d8c5c3c5290d2502662af80990769005600a912696b300547fd4b53802a35025a8c01519792d3600a923e960b00549d147c5802a1f12580c01524992bfe00a8c7e95ef005466c46b1802a1ac256bc01519c11f0e00a87c295a300546ba4abb802a31ea548c015264521b600a886c8deb005437a4a83802a4c8253ac015188916b600a85ac8c5f00543174a59802a4d82528c01526b921e600a93688f9b00549ad474f802a4c5a3a2c01523e91a4600a869081470054051450b802a142a014c01500511c761778a588de3133431486a28d73128425b86b88ddb12943e645c1808e0d7229dc025023d039e00081a901cd120e8e6832a85034e5c394426d908e212c10e88488437076443c4195996a066c66d40e78346329204acb7915fe169c5c7403b9b8e36cc1368d7d090634e401d865d19da0a040008cbf0a2a09b46be91e90a8a375c29d8d9c807700ec5ef828104da35f41c98535000232fc9578393000232fc02f803124bd00ee6f082810b8209b46be8ced1a720a0468b86ed0076357404a8d9c807701bc0008cbf0a2a48546ef821b0e9e06543cd80e722be00ec63c46ed84da120c6be45c19bc209b46be8ca119da1e2c241c38f1b390a060008281197d09b60008cbf04da371c140c19f19d909b66e38a511b661d146f08d39000232fc28a8533050209b463c803b22be1e6c6ce839b17be485410d854e84db000465f8a511b662fcc27885250d66373c1db8483183e00dc0f1816d04da1bc462786cf0ea5120e1408d9d073603845ef4281800232fc28a8a511b661d146f08d39092a120c5418ca1050200ec63c8bf30a4a1acc1ee80e117be002401892a285031bb42e08a748077000465f803b0cf219d40b7871d0476377c32f8280950736cc52887451bc234e40008cbf21161124278926d17e6377c63c874f23021c72528cdc714a22f7c68b8a83000232fc6ae8521007e00d46764a51950635746ce8d17012b000465f809514a12a0e6ae8dc7072a367253ad21119d91d1669c87451b6529460708c1e8093005418d81c5045a1c04685813f282e01240148ff1042122ee18c92728d3f1a7c32048b185a60b1413143eb835207641f5418f831e3fd2457c015015a4f52456c0c711e12256008920490b3088c19848559a9e447c8d948518c2a4b723b3c615263d1d363b3874c908b44849f84349860a12dc2508348907f034c19091729073128427b483398e21362416c5690b91207e182913a9033169c981481386424b42406c4c90d45201e18f86a8802b005441946a586261a923f9c291231d1eae18c87aa8fc73b6c9d490728f974bcc96946a58522465a2fac311173115c62509410880f36e40ce81ab206d0a3694785a305190d0e179936a844b0c64352420783c6076482f4015802a17320c8c2db0f9500561a18833040e005441684070b1212a42b48059032208942b8859f100e20fc42287e320360c14262869b0fae449434284a5103d15560d3819b0352384a103c207068700543f94207840e201a16ec66d0f45089600a81571059081e1038015105a055c2aa859f05ba203422e8845060a08943ed86e9060a1f8c26285f5028d089699d869b097a2162103c015105a089440983430aaa0ef402c8206868715541a18d5b040d1c267de8fd10342380a2d1c1a9212d0a36803819f2081089600a828d105900562d18015044a167c45d870927ee2062384c2251176168c00a859f0e11206611288bb0b46005425b859f1862136c188830f10722064428889510a7034c8ca45a3844a214c00a859f02aa168c45d940490a70054112859f10a60c4445d930290a721541ff88529157328c9f84883a10e41dc1c5907e90d74174824838b20a100564198015108920e6182830b11552066337859f0f0a1e1c3e987510d361a5c15c8305115a22c445783af11060fd23ccc2ef0f311c263848c309003076c73b47f99fba1fb680181a31f9d102e25b869687af0c2c6184225906615c44198015108a12dc112859f107e128461884db055e0c141858787100e20048928683103e502c14c840a868f38d43fc8e3c844b20cc1a383430ae220e41eb8fbf0fda126c11247e78172499a112c833002a211425b883f0b3e2064200880d044a1f9c435880726061c26188870890d70c14111869b1462466a41cc8330b1215a42b88015108a))) (q (q (ReplayFast.packedGroup 6 0x37649a387fd104204347c9865d1f5903de19387b08043140400d8025004203dc38484a902ae1f7c3f488410bc6132460587fd023e13943f7810908be118c41088090706205406c80c106ce3ad23f4c1570fbe21943f7885510291c2607b82e702ca058c40784a702ae1f7c384884110ca1fbc5e89329274a1fa42b4911a90cb213c42fc72710b744843e9853a909f0b9c44247098606178c3fe810914ee130c40a45098a121fa2303c4b914ed15c68b094188a13088c0a587e4857f12e48da41d38942368a0a5c14b057e20d20a5c1d30bc24dec07384f90a1219340a58607052615c440185e120360c0c19687270e52448489287e90ffa20ec8da846f282115c6401901b0fbe055c3f487fd1b6a1ca4892883b0ae220a2368c6190ca1190e0848fba8297190c0a586750c9a074c9bd80e70da20a4c12a803d0ad201648a280250036047c13683230fbe1fa43fe87ef0212087c7c3453b98ae4a5c99d428390fa212445a888e84db1f7c3fe88b51081052e0738803027619340e9937b01ce058c29d814b064a134412a86a7054e0a0c13681528a7716e442741fb85ca1fa20e9c1fb03a6055c41441d383a614ec17b816702c61c24135453b857e4dec07382a70c86074c0fd85b90a76213e3f487ef1082087c19887270fa6353c40a453b8a76213c425885b093e203c40d882e90b75064410484f8f1e1afc19683010fdd212e18e816702362b9a0e9c1fb02760afc9bd80e710960a9c17d831d03a64512425c1fb0b72190c9bd82931796406c196872f0ed220ec250884789b212d440a481b895a4dca0fdc7df057e07ec41a47c18972128426c4735893a50a20fdc64303f60c0c009802502ce058c07c826b05ee19ae40d8b67107507ee0fd86430a760c0c0b187b500f606d2321c0e710050afe07382bf100516e60b2832118390afe15f937b054203dc073815a8a770b8c172887a857f1fa49bd82bf05ca0a8407b829b02c620bc0da80df0b9a167c414853b065a1c9c42087d3096e1a6a29dc16505fa084483342bf803600940b193bb0f2a09b606f81b483af19443e08330832b16e410a414b8cee0c948a2413199764aea073c0e70626065409882c1053e054433541318cd60654073831506260c6418b82fd0582140400d80250a12190c0a5888f10be2284098811f10020a7442788748263217c09c81bf02ce058c10e8875053a4f5c131807b0a7603bc0848f731ece3e44641813104e2075c36d82be82971424073831906261404321866b032a0c5418b82fd0036009439a829d023e211c13684c510962194438861702123de40ff82010295212e0b1884b0c2e04247b6819b1ef1212e445821d113d211e423884b0c2e216c44f884f831604247b8484ba02a3e140c581091095211e42388710c2e04247c24801a0863df413990068a77006c29d4735832a058c07382c102ce1cd2335c19501ce0c4c160816702c621f43358869053a1cd613187098026009407c466b86260c54449821d0cd6058c7ee466b86260c54449821d0c93405c0cf9070866f3b3476c82731d6107862cf87e304060804768419581ce0c541898319062e0bf43f488410fea1f7c3fe87ef045604e433793970dc636f2073c1e1032a039c0e9c4f90a1219d430388a51bbd039e0f083370546074c073886083a707840ca80f7066e0a8c14c80e70cd619d433b816310ce21cc43a886f10d20bac250822b06162e7c65f8d1703a6076c38d921a866f07841648338832b0cdc0ca81e0866f0a749bd41958fca039e0b180e71a0a32a40cf8cc281cf058c073819483c305940b3833705e60b7c324816303c11b4627c85090c150cde19b87e88c93059400d81670c920b7a19bc337181203840b186d110023a0c368c16303c6077c7ee43379812229c19b93d70fca0bbc19b93d70da21cd40b287091152037460a821111220874822473589f21424303816310c2223439a46d1866e4f5c17786d110c2305443d46d185de4f5c0b2801b004a1f9438488a901ba055460a82110da2228c4278891023e04240c58f728e13058c0f187089153058c45481db0e1122a60b18e791bc6067473748a782ca059c0b182df03c32a740f048a5914a232c45485ed1189229646188a50bce229a604c0591822451239ac7351812404c0ce8e20983b034c1084c199f86068c7fb47f982c61fe2608c16318220cdc1464c15866e058c384816b0fd1230e2f485f1118530463f2833726f530260d3819b1c2d1b4600d802502ce0c4c60486d097970bfc18088928da3059c36847d18c3a44a2241c303060a217a11ec3050fa22ffa07bc0f703f708f440d40f7903613e428481fb0c1a009400980f70fea20ec2f88f6083f707ec22f881b02b2055c11e882110061ecc3ef423d81ea1fd20fdc1fb0fea206c0ac8803095603d427284b1098e2f2c085882083f7055c3ef4151981a1fd40128013181a03dc69a8151100607ec69c914483f708ac00d802502c60bf418b83150632047c3ef87ef108204e40848dbd0cde3c047b98f670dc608f435681fb1ef905460128013181a03dc69a81650036059c69c82df02a221041928323023e1f7c3f781091ee6062c9bd87e482a30b8c95887df05fe0b8c1158321064a05443f788410cde206c07a8c5b1e3a3aa410281ff090506de0b18fe1036e1f923e8c7d10d7e5072606c013004a) (ReplayFast.packedGroup 6 0x10e625584e5098e056421c8d5f104620143d087f68873208c3378439106d11ee41e847b0edf208c40e84bf02720d0419f8bf90edd11ee45484c709ca126c23f883d08f6296409c881d114b229441b447b898e20f433688a902720d0419f8a75118211ec37591b50ffe18c422c81012576210a53ac4c7107a19b445493470c520bf422c810114a22966261881694a304e41a0833f08f61bac0a348c3898a1a7221cc33d0872230a465cbe1118b1c9c42748c382720d0419f84bf0e3e1dbe3b788a29183130c26288c0917f0cec1a085e7094a47644f048af8c320c240878ba0887310e43b9941e9153117441184bf11461dd437593f1115222bc421850b100922be25f88a30eea1bac2fa48a988ba22a441184bf103a04e41a0833f17f220f2454c45d1152130c25f88be91531dbc4518822914f0c7c0f548a586760d0419f866d0bce4b6c3bc48a386820cf4085843a88570bbc8f84429885211c421548a1825e4b1c328403184e600c22a5c54b1831079e0f38252913f178489281d290bf217c0a946ed8dda42ec1c690dc8ddb0e641c990a289d3117c2744649a2421f4c324443988e211bc30a843888ef2ffc37687cf08ee1da45d148938956197c32e868f05824ab2349c4ab0d25081e74782069123169c618488f8b12456a0dbc31905e612b40db488d824a4832445c1cb013d22260698214910f250c07a89848de708fc379816e90ff06a40b740d58a2a06a42a7401380260352401c013100506de00981b684db004c136433580260cd2241c013090521f60098c0490f7004c5d3487980262f6a43bc013175d21d60098bb283d7004c0f54873802629d2024c013009121c600988ae802b004c00a486f80262d62436c01327f921a60098c9490cf004c5a6486580262c123e2c0130f891f7e00987de90c3004c57f485f80262bda3e1c0130f8516ee00985ba9097004c55d47e580262a423e6c01310d91e9e0098a828b5b004c2d6462f802618ba3a7c01314b11a460098a508bdf004c43c45d980261f322c9c0130e9d142e00986908147004c05145058026142a014c013005113e60f4818480cf019c916435f8bb21a3a029c0530f4d05962b48d1882c7169c104414b9e1e006e0d48f1e802717bc3f2814b1096058c00981f3003613e40da808f01be05942c4835f1d06418442f83bf209d05960b187e502ca052c42581ef05f206d406f81f30a0a13e42c983b710bf006c3f2814b03a2058c8388e831fba3b6c28a883490971f940b180e10369006e3f2814b03a2006a0cecfc7109640d40ce8e4c909706ac0cf8e1490932fac8c64847a36a448c88b45e385c6178a420c2cf091a1aa241dc0930a36181a41ac0930c0d101e2038db91f9e0694801482f898e117c5df482989424bd45ff482185ea3b2a40ad1250d0e272a06bc5cd0aba173a06ac0d701aa00a45a693a6901f06e402281b283bb0e240ee45a98a5a013a298c53103b616a2404c4a7075e11ea3dec4a10bd21ef439947a784b23fba092c011001a04920b6c3c10a3605b43d3944c8b2f06a42cb4803827a1d3ca0b47fd83e61fe675e83da8feb0c6c8ed47f39e6604ac7154207840e39fa3efc2950fbd07a600081e88c870c243214767896e1d9a3f7c13b1ba51fa62678bde8fcf0c8c600478186261fca277c38f0f010b2616684ee81330f3c04c4191859206421e8c2b107a11f7e18d8b008f630b8c97147a986124e72384c01325ad19ae0008e0c8b770a5456842538002094a2dcc3091b81140614c911c89df0b6c56b4483899a2f6c3534335899a09b61798319036d07ee11a85de836f2f9c8d2419586324d1a0b3c2b11b69054617c859125dd039e0598d648037039c282850102ca059c0b1819500360bc49f981ef0ad2016427781b70b0e0e0c2dd83350626054406e81e183c23be40ff903882a30bc40a88892836f07ec17893f30ad20164277816502c607bc241826d052203840db426d906a055413644ef82ca059c33b831905bd120e178829f181907ee41d816502c60bc40f793f30ad21fd417580b3101e129c34287cf0ed2056441481550f821f7a00dc0e703f64fcc17c801b100507ee073880303f620ba1c1c675272107ee2c3801a832b0654073816502c6200c17881fb0a6d065607385050a0205940b38163003619d417c87a927e607bc2b4805905be0c8c06e819483f703740f740e781ce21fc0a588610442222443b85b903f50a0e42f888483f7039c43f84ef0906223c424816503f6222c141831b042608442cf87e683f719ac44384c502ce07ec9588a7710fa040431883828cd707ec679464998ae080c99d4607806e2ec48e245ef8ff219242f2c19b035240da2f1c30319463142284c22b048913be0b2930487070c6c147411f8bde17942774025a64a1392010c26b0cbe098a00dc02110820c1400d402180422084012884b0ffa0bfc00dc01b0cd620d207bc4c9177d009600d88350fbe0c0c335402190760b9c0108cf30fbd00860ab883b05ce20a42508021104233cca0c87df0f1e1afc19683010b721fba010c83b1052511442082e702ce00843fe884b063e18f43ef828f060604043034021907620a425086ff0e5e1da4423401b907620bc01088290036210418284a105ce05940b18bb906921ae43c785090ad21afc88d941d0fe9006e00d802501ee1f7c1928ab52776)) (q (ReplayFast.packedGroup 6 0x25ca60fcf270842412a60cc5a712e11ff6a1f804728791836306866082e70b9c4ec40b5816a05cc3fe4c15827a48d2608c1c903e91bce80c81a12079147687a90f31e9e429c210851d0ba21bca2b1c5632719047639886a8822b047408a8028981b05c488d4c09864a15dc2c18482980b0884198447b852a11ea601c47f1fa5300614991968b1f08b4147457d8b1e15f42824bfba1aa41b4819910503463c525fcc26b0cb6098a42fc66104b6199a126c00104991bb6190885e88ef03d423b43478dda0d1a5f5c01f082e4b2a5f3c58d0c152f7e119838297b7062c13a4bd18b6633025e5c3b525d12f1e308925704292ef604c8498976f2b9c2d682129767212c44d40fd8032003407e4bb19a8e1e125d7c12b1e712e9e2f686568c43161c44b93870ec50d0607a83408acf16cc2b392fb08fa226c31386210f9a1a449a547cd8f9a508a5cfd38723722ad4310886096b303d40974b4d8b1a15ec2824b4388ce41b259bc29b0bfe31020a4c14912652cae8d98b42945b12e45164b0593824f7c4e24a2d896a28b202ac35700a90f46181810902861b9489087190e4e0f42580c2f50ad52bfe25293a495ef130493f4ae78cf24642520c305060629020a4c9c51a9e269208fc149023d1ad60a486b4801705240054ad7829248da3bdc1490ef52b460e3886695772c8c54ec0df03712a0e231866895030bc49bc4a59a36a2caa528c4a50be24e52463d1b512c1085e190813b0b120bd40e28c391f8232bc0c880b50b5a342c10b48bf895222f623185588f270e9c2a48c928cff44942f0867e8c830c842d991528ad732bc32041658f0a1e1c3e991250d360594342451782920bb43c287870fa6449499d869928221a142e885390a2e15ac3c948a982122cda452c4a115021f02451d2e122964b4a44ec6271019217637186e50d5a1c649d048578316088480346bd896e0ffc1d791b30182169c35e484da73646d2421c5a724fd20f618282e51a9e087c88c4837a5c245845d1483187fe169c9fb482b8606087c9f291b2904717fca16481d8cce173c8d885cd0a8a1e9a402c5491009205e31e86a49023212c093480b8afe50aa402d171070a01d43ca47ff846a2fea2efc6751abe296c17b85ff08fe11f42bf857317821f3416585df0d4616bc34846238c5a188c28247f18396219a3f3c29117f91f862d585668ef318f43f3476b899e1d3c0a946c98392071c96543fba4fe0594615434185c617b43b5832c867f16bc601433d896a1b2219dd329043e4c72136c5af0de105260a4882b10160524415826d096e19bc1a0833f067a0cec0aa8804867b0524415826d096e1de219dc7ff0fc109b619d8823029220ac1a0833d067e210c26683fb0fc204e425c87f1100a0c6413686a70daa35ec2238db084db0524415849b094209b441e47f190860fec3f0833b1046133441892fb0fe2205c0a4882b018247f4405c49d10390fee40b8149105612d41fd8ba310390fee19d8823064a052441584b5067a0cfc3c28751276e167c1fd80b90f2a033e55a844b08a64352065c0cf019600a23ffc1390da90cee19d881c8ef30d0419f84d90ef21e1415a82b30ec115c625085710e651de61a0833f10660ae415d86d487a30f4413b476d89a206da212c65f0d1d0cee19d814910550cee3b684bd085a052419d833d093a1de43ff8d451a7611941d18425176d1ffe3b68779093a12f42168149067a202c2328d630ffe10945e3480b8eda1de424e84bd067a202c212c4d906760d0419e87850f0e1d543b2843b02561092405c80b1ac60e945de480b873e0e845e347ff80e2501c8e94779893a12f43378341067e1b523b6c77902920d0419e833f1056210c3f084b30eda2f8c3088785190a1d443aa859f087604043ca80b907f6205a3b6c341067a4f2c3b68be28fef062c13c474d81ea1d323bcc14906820cfc09c84bf0216228c3ba87710dd6051c15d8779093a20aa3f5c75107f505260a4815910091dbe99d83ed18ad1dae9f184288e9b17b4214414982ae1f8440b8149098620c43a684a9067620743b78d530b0a0bdc34587f70bc203d421494430ed61ffc35f91b726fe210a3b7c76f103a22fc41e4149829220423b7c8370292204425488a909d21d323b1c5cb084717dc2d643f7809a484a0a4c83102ae108c26492fb109a1d8c3f583f70ab6139423f876f107a052445f88370de218a42d7845908aa01dc8be4149913a22f40a488568edf0fdc405476382ae1fac211855b0fc21dbc42e414987fa052221cc35d06b600347e6442382ae2074421843909460d0419d866f067e1f8409c84c50ec21d8c21185e1084a1c7c37183050fd629440848a5901ea1ffc3fb86310ccb0a543324439906e22fc42187eb0fc210e441e47eb8fd6055c3a687e0909b0c04181884c90bb231c541885c8fd720c422f88a5103a210c26391b725f61ffc3f8883705fe2e5c41e930702ae1fac3f082e5043e0ca439391212366205a548c35b26a214a434548a591521d3422f84c502720c143378341067e20c440e84a3114a1d8441e8727260e0cb417287ea8e9b2a0c41143c5878a1d342114a83897e228c07f93f0829303040a448c1864607aa1fbc3f71153055c3f0447b845a37221fbc47b1152156c4604149867a0cfc26183f702912306460884294eb16142e74a599732208a460c8a908f6) (q (ReplayFast.packedGroup 6 0x1f4618587d08d3f151434f4b5585c630ba572c30316e51ffe17c916e8c4b18943ff4873863621ca53bc30314ed1f4608687d080930bd40244671897e19c201ac39b006927e6180830313f127ee1808305060627ea241c2e510650a2617f896482ef325c4c98c0d192e0a240bb840115ca0c0425a84d310722d54241815a992f05dc201828907fe260a5aec49d19792be66548af289ef1f8427b4af18b3e49fa421c30310650a261448f6889ef0bdc64d85d908fe1a342bf869110f23352144caf90512303427b8023192e210c5b08b63197e2d72421c023096a2bac496884313412bae173899e89ef2be41448c0d09ee2d7c5748b6106022d9c5ad44f795f20a2460684b509ee0abc1808aef15e220dc57544f793ba12d427b899e95f30a244c98483981a266c2418af9192f0c041828af295f324b44d085a727c24c0a144c28902ee303464b83ff1352008c57c89ad135e32fe17384b707f5325e1448177181a0ffc4d689ab125e0c045b389a285130a240bb8c0d07fe008c57c8461093e26a464b89af096e251c65ec2e310650a260bb8c0d197a0ffc57c849f196a26bc5dc878f0d7e50744d58bb90f1e1afc9ac8331125e251c4ae8221043e046c47c8289122932f60bb8483196b0ffc4d44cad861a32a60608bd499370bdc2ec868e992f17fc6a58a5b0cc218b43484c0d82ee25c41ff896e89070c943f084830afe173a506c2e324fd22864838923166e25aa32bc8b10bc203bc450434fa36623aa01fc2e90bda03d43a686510cae091c09a9339007e0d3c1a6853323f10a262c3822d181a05c414982cd03922834144863f0bb130ce8db8b2491231e3c35f91ca903f071c0e483b482ef05dc7b444d79dd60cbe81581ff20c105de26b832f02ee207c5788c3315d212d426d87870f1e449435f86ff15aa2bac4f0847715de11ec569481f89ae0cbc0bb881f096a264a40fc9dd0602136c3c786bf2276267a26bc177065e135a295c93b2652242226bc4d70a5624bc24f84b505a21e3c35f893b103e24f2295c30119360c0424f8831192e276226bc4d7195224bc24f84b505a21e143c787510d7e22442954ca9a036328e18093cc89af135c4978301193726b464bc2e72799300637f896489af127c25a82d10f0a1d44448878f0d7e135c295c93b0dfe249a26bc49f096a0b443c786bf060250746518c05065a0b9c4a9890513a230246b5432f89ae05dc197892d132626842d393e127ed0cbe26b81770a56127c197892f096a0b443c786bf121224f459fc2e526e90cbe24f832f122a26bc172821f23590cbe180849f096a20c4168878f0d7e248c10f832e8a57127c26b81770a562be449789a9135e12dca1a84db0c221e3c35f941d128e360c4d593ff0f9608844ae88f9063a046c600452b893e135c0bb852b167e161c49e8d1927ed2cfe2c3849f096a0b443c786bf10620c04a0e895527fe08844838d6b02e202bc0558b9d192d14ae49b849f1062274a26bc4d7064a008c64d89a889af14ac192802302ee135c59f8c9b8fc246dc241857f04ee0a9c8444b3f967e2bb226bc4d7133514ae24f84b505a21e143a888910f1e1afc0bb852b1936249c48482e51b69326e0bb852b093e12d416887850ea222443c786bf064a008c64d87e12372120c2cf857f04ee31e4153833103fe407264dc177167f4ffc2b0c21f123914ae29585608b1b249c1a289248ac3135c49b452b82ee12d424f82d10f1e1afc180941d09ae253c26b8ca3064a4ffc11089011ad644e42b0858d0905135e65183250fc2326c44b852b090505de4b8896f125212d40bb8b3f09ae0b443c287d31a9e25fa26bc177167e135a652c97d12f64d044a04ca3864a02bc0558c9781ba1daa448c4cf1b2646542cf8c9689af12d48dc82d10b3e1e143a88ca318f105de4b7892902ee127c4b8889112fd05de4bc817712e109de17b86030d1905de19287e109062ad48dc859f0c22127c25a84d70f0a1e243a887150db631e405c8795020246dc4ab830704f244a4097827703162504077822911e60bdc301817704d5328e55a80b90f2a112c81981ff20d9224618788908f930b943e44c9b981207ca19dc2e70675325e05c8c788f9712dc3e54c959a9618042824c8ba18e43c41c590a8990f0e941ed4c6f98de3fd2641c04706c532060808816806315040184c7f835a068481b4baf8b5631d23f1cbaf1f2507860f087e298fb16242e74c7b86ae0ea263cc4b525f131be8148c6e98ef148c1354c758632120a639c547188931c675d8ed7033e3b32637d00d033e41725fdcbfb1de929be9ac8a6e843316fc398821898cf4d5c3464c6184a607ba62fc47d243d1d1616980ed0e8916f691985bc982313346c94415882a09ea399c733127116f660885bc8e6724ec39989248c6f18dc28241fb882a07ea62cc3a30371314e1bb807883f718dc0fd454b8a963f5c807819f20c5313e6258668983f307c8344c4da02e41c40cf8fdc98970e9c1d580472531312696481f2988b173406b85c298874f9c8364c418c46199a61dc47f180645dc22a4c3783ea149c0f74c3595ce15f2619c4a1093e2bc2617c2eb12f930b62f3897a9853133497d4c2788fe31325bac1c91add285e17a8a1696e70c1417f8a1a96532dd45b992d316512be6182830115f121be256886e8ef313343bc4bcf979e44cc22a4c23893a) (ReplayFast.packedGroup 6 0x337c4914563893e2a042b188eb11ba23541ff83d7981a0f5a2b1c315038a2a0425c8a870f0a0b444d7856312b92a1e8909381236a25aa199c05306662a1c4e74a9ba6522472543c8e5093e50a45438bfd05222592543ca870f0e44949a0894e94571e6446a433380a630a40298333145619f424f89f3096e4d6426c87850f0e44949949341119e2434485829125d528ae24f8a2b0f0a1e1c8929341143e23ac469935917fa0a4446a4a1f838a0c549c08ce30fce2552199c0530666275c50f89aa950f127c26c87c1096a28ba515c49f09b2137425b8b0694534e0496c4a1f896e0ffc3bf891e86670ccc18a8a1f05a226aa50fc1c50f0a275c9c088e6867b26a419e891c93e727644d7833d1245207626683190d4e18e43198b728f4f0ffc4d74735928a20944ad46958bfe352c52d829f0d2218b4331467f843a47fa220c30f0cde4f12200c16b1e21086625a817785da20da029c21900a62bb4200821900a605dc220849b09422da419a8b6a888305dc02984010882055446d4441861a05046548b63236e19fa200c21900a61104576421980a624b40bb8053088210040aa82188803126c39a89a0843305dc02982190882100465688da88032d8c5b0840109360cd2220c05302ee05544c9885511b50866029892d02ee0554220821905da1284029840111b612848d991e10b9d10062008a228883086417680530942264c6a787d70807449412186848433014c496821902ee014c201869502aa110234ac49b0d2a1cd619a89dc8d2b2db43d68ac0888305dc02982190806110434a84cd234a16bc5d785cf09ea15fc3d38abe8d2b28ac1868af888832d8c2208ab88cff288c5ad87351649100e0aa8403093619fc42a8a290f5a27ba33fcb610f5a2ae2201c30f1032264a10cc05302ee128410c8ae9153612d42018af3236e055456a942913e5100e2018a8102aa2b544f985638212303459c440389422bbc26c93590f0a1e1c56a91210fa6449456e92bb0d324d0408086110d4a2b4a10cc17702aa08640bb8053080628ac4f78441899a2dfc8d24403843212840bb8053061a100457c84cd234a2ebc2e78583122510065b19429186508660bb8155061e12dc34a84a102ee014c10c840108c217342e78c450b3e15a4316869b0cc219fc3eb4401861e100c5118a1f0b4e1004618440390aa2ae454094291649086618784a1043220645114219861e128442a8b5f116a1f049da8c89164a1e1c3088101224a1a949a08b1280a7100c22083ff125e2ab40bb805308820ffc10c849f0ac6127c99487cf0ed2136425c815511b9014e029844107fe24ba029c053080732d4220405388820ffc10c8177154606540aa8aad17020ffc201866d032a28d45ab8ac7027212e418684610b9e20745408c4510ca0a7c1518b2f26aa198458c8a87236a0424029822b05d621746264aad861e127c5be4aa387fe2a8c4d6456382aa28cc5c091b70ac52a8e5518155155a2c1e1ff88dd07fe127c25c84d90f0e44949a089af128e50a4227895c955b0ffc4d54aa387fe127c25b84d90f0e44943c287d313564b4c9a08cdb276a18449ec810112ba1a944a344af896a12dc51a4441895e110467b81768c9308b46a3893c895f1104257893689af127c2b1932909ad12be22084af19c1158ea148b2c89af50a455644afa36e12e424f84db0f0a44848d98c2e8883192410c817708822a8c56e444182ee08643248aa3160e134c8768d9d1b3217340aa84af11d6133418c86a7088212642b184d696ff33ac5d74b0782ee0864324815509ba1e143e98d4f11ba2a8e5838aa316fe24f48db8ce696ff2a8c673849f0972136c3c287d30d32184489092bb02022a8c3c386a519e92a8e5518b0788c243b2551c49f154646dc6694aa39546127c67084b909b61e1489091b30f0e1e648928b7e9547127c5f8464982ee086465f864915462b760aa88d09547065424f84b909b61e143c39121224a33e45839329236a2a8c5408adc99f3127c25c84db0f0a337c8908dbd124d337e189829926f20b0c6a3464982ee32fc324819519be0554475464989ba1e1489091b302ee32fc0ca864899ef05544724cf5a24a330a655c583195533c606e84d699db23a499488ce99d7160c2e74649935e13743c2864920c1339e24f8cd699c750a44b54ce1893e334a5bfcb7f16324d045c04cdf82aa13743c287d319b1336e0aa8cd99a9e237266bd429124d30be61789ae8b27038c03c859299a713743c291212366333ea14895c99970bac4694cc78112038a661c49f0e65330617985ff14b6360c00e829f0596477a65fc4d308da43b264bc49f11ca31e6a148964985f13743c287d30e392fc6187825197e2173210cc49f043209441ff8cb5135e24bc1878b7d981a4c0a1a7c5870b9d094610c817704a205dc0aa8219093e13743c287d3069e2df4606c59f0b992df6981933b061e23421a7c4dd0f0a44844d7834f127909460aa84dd0f0a1f4c890893704a21c766a789a884a329248d98b7c843305dc26683190d4e18cc8d2854516e6133418c86a70c660cd424291a50a8a06541798675043248cc27985652856182c16f824f04a2092c38e4b738d22173a5a6cb4d19ee50aa418c49f10612026336880889f3149c27c42d1893e0b4212ec3ff18f1093612e824c90470a7c411487f8a2a21fa215c3130855)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c19646998b3e400234bc4b7060a127c65e4621807e127c5dc878f0d7e4dfc4a9849f0c3f0c14a1340138536203c0098b230fe208322e9c61d263515b65e393c08ac72b648da89f4807f00fc4e9803f00a625e40aa89bf093e137447242518bc21b420a4d32915964d04554403f893e014c0a4803f04a22d2c4bf897509b21e144b887510fa619bc24f83af07fe17342cf869b08160fd415c842f0ec109460298155093e158ca04825109b21e143c387d3224a15b433e93ab1582187c671456d8ada27ca128c8e1138a09444d2403f8292127c029803f169625fc4ba897b0ba613643c287d3165e1df201fc155093e18844e288eb13ae506467187870f121c3c3b286db0d761a5c491879912aa00fc4dd4697a8321e1467187ff143e15c44ec4621a812127c310869909ba136447387850c2a1f4c60686968d33502424f88e11382246445a896109b21e1c3c487990e1e1d9436d86bb129600fc4d84621862a127c0e2862109ba239c9ac88d50fce1ffc469857111d1188647089a527021e1416843fb995e16b20a4c49f00a605241fd815512fe24a428bc30f18324c0a209c9690efe24321fdc49f2812174c20983fb275613643c287d30a2e187e26e8bcd11a9174e4bf897509ba235a1fdd409093e104c26c87850f0e1f4c89283fb0adb127c5e684dd11d223549948a81119d13761888506882723844e289330d7a26921e3d12114b1052624f805309ba05240aa897f078e25d20a4c4dd0826502426c87850fa605248ce8eb911a10526a0484d90f0a1f4c0a444dd96da137228bcce311d5137649c89c10666239a1e3c3c71251114e0aa897e882727141fdc93d066623aa1e3c61527690cce1868506820712d48d540a18606329a029c0a113360f1c02980a102064f845e883fb0c420ccc069919512de0fbc4d0944912b50fee02983c717a2028408189a1096e25bc1828aeb07f6267a1e3c0a1078e266a1f7c2e512250f1e02980a1078e0ccc5d689a0878f014c0508103078e0ccc069919512de26744ad891305ca0f5e9698a3126e90f1e0298af306673da4081c1030142266a081c0a10206014c61489a082070554050899311b64f84188810326060fb45ea41618e6a2652081c10300a602849f08c2902aa268425b84db0f0a448446d8cdf08a5040e9f080530142055461489a1096e136c3c291210e0e02840298c2902aa268425b84db0f0e1c3c08182f317160ccc3cc8297122626744a288f716ae2652081c155096e277426e878522421c1c25b84dd0f0e44943c287d322420c544ee8155066619bc0fc842d04de0f1c28b88db02720c449c092bb18ae4cec34c81bd020616942d083ef0e3e267c2e982ed0d0a1c6c2b6816115ae1dec3db841325c2187a199c315038a0d3c4ee84dd0f0a4e0419983d68f830bb4451451796c2288c45b8ab90942145c3e0470787ae114e8da895a87af289c3e58a0e878f1e1c8928785157e27bc55e934125d60a4455343338e0e236a144c45308921982050c0a107ae0ccc0298bad19690756557895d096a1dfc4b440a196fa0ccc02980d3232a2dac1eb8b7f01420b9414493cc8143034c3ca8101232a10b49ff84dd0f0a1e1c3c4878f0ea21c543a586db0d7e04cc097802f122a12d41d7890d05fe36d4158821504ea167c47683f5014207541c683c696ff0ccc579805291db23b40994b7d86662dac5834b6d82aa25ea5b5c3d706662eb40294b69881e1d825b1c2e9045603d49954b5f82ea06ea5abc0f50bda4ce21ebc33300a6034c8ca83d716ae2bcc4e9849f123a0b94a24896496b7034c8ed4b5786660f5c583c15512f10f5e199805315e60f5c58383ff135e127c48a82e528920ccc02980d3232a2572583c3d700a60ccc069919515e62d5c49182e5160d2d5e24f93f7165f167c44443d787ae0ffc199815512e10f5e029833302aa25fc0aa80d3232a127c1eb8956964b023c0714b13860a20ca583d3cd15f30bfc4b54af381a60c848ed4aef853a2e2a576c5b104292ba618d91f095bb16c42e646c387fe28ba005c00b0d852b5606680d100512b4e04781b8807f03d401f8107025d0cce1998f68958f0b944854a87852a01223eac2e711d11e9e25c882486672a1c0ca833300a61e9c56388eb158e0c5425b88e90686007400488df1536233446980f50f123d6436d84610faa2362563c4b9093e27449d58aad89b212e455647a7950e0ccc02987a715830b5418a88e911a60bcc3108343119e002446f88cd259a03d40b58f1884a30c4424f83ff04a12ab63c29121236a2592543ca8711ca2a1c24f8aad18f246dc4e94aad89722a1c0298315155a2b043c287870f12448436d86bb236a25943e986990c22448495d810702021d9438786a5139e071448e894f007e26d2560c4b91537127c26c4a8780a630a4199849f0f4e23ac47388e926b20bcc46a87990ffe4cbc46988cf119a4b340b58aa31fe91e9e0298c290666127c54389d905e6338c3cc87ff265e25544918907259a05ac3d38ff4950f12e424f84d900a6216c3c247ff8fea03743ff4333950e0ccc02988e5032a12e45608a9b224246d44b2829925d6274a54dc7c715352b060ca8315038a274c556c4b927021e1416889a8950f0ccc02981950ac62a1c47588cf096e1dfc551c3ff11b92a1e0ca849f097213643c28787224244948da9329121a) (ReplayFast.packedGroup 6 0x33b4949814484fb127c25984d90f0e449467683330e65052651681490e0e1e1489088e1057e25820a4ca2d02921f8454d827d126616cc5d985c510150526516849f029218ac44d893304fa13620a4ca9b0f0e44940a489c284fb1e14890827c84a344944e8894f2682273a0d8c30717b5012602482510702004c24f80531ed2120c2b18975096613643c287510ad60bd42c38171054206c2328c2f50cee17fc52d93870af62f022c3c49f12ea12cc26c87890db6161c479813300f6383c03d8ab50cba310a2b5c795017225c412e859f2371158e0098f69064a2d6c029848305ea127c4ba84b309b21e2436d856b0ac6161e0868b208ad7127c25984d90f121aec36d87850e2a0aac590810d0ad62954539830719d21b4491c80ef0bc230f22b5c13300f6383a241c0131ed2014c32a849f12ea12cc26c87890db6255c086897107fe158c24141b19b4e06c22b1c13300f632c2241c2ab11e61bcc09943b9912e1f8455a91b90a8a17621c0c1550702004c0298123077234f424f8965021a50a43618fa68773014c091849f070212cc26c87890db6004c18c82f50ac623540868f8706720a7409988cd03423dea1c0c01300a6120c0aa805307710946024801300a60e0424f825112ae50a446b883f0b6625e2128c97512f2127c25984d90f0e255c3c486bb224a1d942b586550b0e19445878251112d195667587c28ca3127c25984d90f0e4494652438180920e0400981551a7a325a241cd3d02aa28b43be878522421dea1c0c04900a6004c241838119ee158e24f85628703127c178831922da05542b188dd0ca223a43d6889708fa469435385af070119460aa849f096613642b183ff11a21e1c8928ccb0d0a15a432888e705ae33c40f98ebd0e1519462b888d28ac70ccc66b448382aa0ee651687070f0a44842b1827d934a46cc470404984fa012402989750772004a213c22d063e0a4c24143b992f20ee43f0908f102222021dcc49f096613643c38765045a0bd47b483b902fa099413185e101de109c4b943b9852a25f44b8897b12e60ffc1dc417d8cee0bd463481c7063e08b409d8d2702fa05ec42588670b1d120e60985d90c76463a13ec049089e004a024c0490026014c13e8975093e12cc26c87852242120c05c80d3028a235a241c1c506f625e213ec0490026014c24181550026127c25984d90f0a44840e282f104fa0c7c47293130289120e0e282f1137e09f633b85b322da508c420827c8093004c0298049090601242689201009205544a0849f096613643c3876512f617ac4b9400b8016020a2f5c5ed273d161e65282f90b0e1a342f0939f12e5120e0aa89748093127c241856b150201222b5c8d7066624a2024c56b1546239c47282f1093e12cc26c87890d7617ac47487ad0b0e225c0938c670baa01222f5c571077228122b5c49f096613643c486db021604cc03d936705e2134c9978467188622b2241c19106d728b454d41918f0a44840c888e086d30ffc4d24191926646cc4d240498c222d3201fc5450ad5004e024803f093e014c0c88013138a25ac49184b305fe120a009c053007e01240c8849f138a12cc26c87850f0e1e3c89091250d7e4fc4475892326521f244ec893d01a6004c198867505ee31a40e5822d02760c748f68223120e274c1498aed041a1c244334013893e06444e284b309b21e3c35f89230f9224f43c2912127e223ac3c486bb0db61d444aa941d10b20ae415d89071112004c4d7859f13ae0ebc1ff83f50daa10bc1b5836706d210c43288655026604bc2f580f323f1187e25986208323127c0c8861f138a12cc26c878522424fc432b88eb15e624f232bc4b309b21e3c35f87850e2a0c046028621056225ac48392391a26275a310c89109b1187e4e284b315f2187a0c8c49f0c4208b44e284b309b21e1489093f10cae064433a88eb0fde24f20c8c49f096613643c2912127e2195c3c39125045a23ac49e89d90fde0b9c34285690321195e26c878f0d7e1e2435d86db045a0bd413781d1180a1cd433a88eb120e228418e8c6902e20a4c609865713ad1cd6180883913b1188624f8621138a12cc26c878522424fc449e88eb01a61fd2310c49f06022714259861f89b21e3c35f941d12a9012601f861f0092188424f8bb90f1e1afc2f9861d0e6a2cfc4864735893e2ee43c786bf167e127c2f986110efe1cd424f85f30c2a247a3bfc49f17721e3c35f901b26e91cd614a85ff0cc5187e024803f00a6187c3978769096e1af230fcb3f12310126310803f00a6187c0248735093e17cc30a861d12ca360c4b34735893e1cd44df477d85a22de23bdc8c711c11cd66c18b050be5012630f8621007e014c3bd8049093e1dec5dc878f0d7e17cc30a86750e6a127c2f98615139e2cdc4804735980a24dc54389ce8093161c6c1849f17721e3c35f85f30c2a184439a80491206301449c477b893e26fc2c385f3177218443c786bf00921cd447e8c051265012633a8701009212146c7473582e20a4c6b58a17173a02bc8dd91968d372b4455b461f807e014c24f869b09ba127c5dc878f0d7e0c14981859f0c3e0c1419682e7127620fc474461f893e20c430f89ac8d3712dc34d872f0ed21c1e1688ba316dd1af65d189b08d370c1434cc32d0d2f0b9c4e14621807e188434b894f093e0c149818699093e2ee43c786bf060a)) (q (ReplayFast.packedGroup 6 0x109c4cd87e123722ad42d782778c6a212c3488276884f0ffc0098dd90016014c269846700123d644a280f51329004e26980130f32056a009c33d07fe002c029899711b625143d0896f1336004c49693e10665104e2d7887c867b002c4cd800b07fe014c19e899712de2774a0c878522424fc446d899f096620e41808bad12590cf60aa80530016265c19e829105de277446d8b8b066624b219ec9dd00a6002c1ff899711b60ccc496899b067a16cc307899c870312dc185861d070211c45a743ff80160cbc4cd43f5861218645d04381979a04342e943698d7e4dfa197d3e1065e002c0298369132e2684a0c83050be61e3c30a861d0d7e26744ad941d04ca25121b4caeb132e26842598b12865f002c1b4832e86d7072c014436982aa25ba19ec99f0ae22512197c2d100164f84a0c87852242236c2fa89a085a3014c0058996839f043489a40bda37216ac5d68ab5064a04ec33b85d50bba225c16f81cf192202f215dc2f122d90ae611581b0856b04340858a0a85671f842d98bb30afe171a009c2f325f611f400942b1821a187489a42a98536173c06b857f0c5e305c33142658bfe296c14a857f0ae609463178662849b37745ac41d58bfe0a7c4118cc1252a19a42328c5926ed074e2f8939e83230bd409d831d052a08b498a92d504ca349c691824d0c5e1a6a0a2c6e90fb6493a05fc05d1375004e3f08bb30afe4592005c013017e0514005849f00a60644172832f1bb2075425984d90f1e1afc3e48db503a625920eac9a512c212d4a2382d08323127c48c891509660ffc16886710f0a1e3c46787150d7e376455a890d0c220bfc08691491b6902fe05f81450016004c029819103aa127c25984d90f0e1d943c786bf05521f241728db504a226a441983af05720aec38f8411136909463f08bad23722ad449c89270b5e18d4425869104ee094449242a9893e12cc26c878522424fc44678915075e0aa44848bad12390aa625984d90f0e188415a82b30e3e104448b4191893e24644d282e5096a20cc0c8830112662eb44df41d3975a3764493419191c212e442140bf828a002c009849f00a60cbc05f84b309b21e1c89281910a562eb419e89d08323406c24f861e817f269425a80bf05a10516029801300160c9c0a2834f093e134c0e984b309b21e3c35f81910552056c1928dd9173e19442c642a9893e12cc26c87850f1e1afc180941d22424fc447283250ca2253a12ec325042109462f589308323014c009800b028a0d3c0e98191093e12cc26c87850e2a19dc0ea813b04a2273c49b87ef0e0208a44b282ff2471094624f84b309b21e1c3b289cf129e17ac4da4191893e12cc26c878522424fc4472813b064a32d424f84b309b21e3c35f8301283a253c24f84b309b21e3c35f8c0506021e1438a82f9139e24049e682b1247206444b241d3869e26fa0c8c22d1a4e109a0a2c00b0026014c0a2825d0322274424f84b309b21e1489093f10f1e1afc3c3912503a61784154825111c90aa6259894f196a20a44da4251980204ec410829502fa33720c8c25d00a6004c00589d1028a127c25984d90f1e1afc3c391250cee1bfc0ea813b064a46e455a854503220aa40e28b0104a10aa63988cc315b6072417a8c6884bb014c009800b028a09741b4865505510da624f84b3001613643c3912504864e92197c1d500150aa624f84b309b21e1489093f111d1097612e8d3d0025097602980130016051412e893b093e12cc18089ad075e20cc15a82b30daa10444dc425d893e014c009800b028a12cc26c8787224a064449c89e11261064624f819083ab0c9c7b44191896613641808434828b26fc0a2849f0c820da40c884b516f62bd41738ca28323136c3c786bf0d320c04499414586d626fc69e8190817b32643ca40498e621e02005c01300a6002c05e8f6900170554009800b0092014c0a2831909a6052412e81d51f5a0434515425d89a6042c18c81491f5a075600e846682930bbc0918895045a0a44997925a828b002c029849f11c250a43cc8960817f1e1c89289192652270a005c01300a6002c0aa80bd92ea127c25984d90f0a1d444bc8bad125246e44b8859f07fe0cbc12e400b89a6056c024801300a605240ea89bf093e12cc26c87890db6002c9d58483093e12cc556400b937e127c25984d90f0e1c3c3d583f502460aa41c081990016233c46a88d311ce2d8c46f400b896613643c486db0f0a4484269810b285205149b381331f5a1fec49f80bf017a00bc23580f1070e002a1fac9bf0966127c26c82f30f121b6c99792cd11ca134c08593670266119c5a193db11590afe19988e483ab014c0098149137e12cc24f88e50a0e13643c282bb285204e43a882bf13520ebc1ff876103aa18ac14c860f0b3e0fd4217909a857f014c0098149137e094624f84b309b209443c3427d929603d44d84149893e052425984d90f121b6c13e82bf02460e041ff841309072354469810d16b2237a209c10b1f4d0e0666788dc857f0bcc24f84b309b21e14890932f259a0e041ff8413028a0afc2414413919e233420988d28907127c1998909124a23bc209c16b1fe90e0624f84b309b21e1489088dd0666051449782bf817216cc3d7427d893e12cc26c8787224a09f415f84d711b90afe1ff8ced2852104a13ec501093e12cc26c8787224a1e14890827d0b66) (ReplayFast.packedGroup 6 0x27544e0848d12cd032e17a92f1038e16241948fbf016632ac5ba80e709a20c9443c876b2452116c065839f0fd117fe21384f70602406c4ea89ab123e128425a821f2355046e192863d0236163a27bc7c303eb16042e7419183ea0642267c4ad0b22459a0fac1f51172002a0fac1f5001614244eb41f583ea247c41e89aa83eb1424005419182060c0427b800b13b2275c25081f5138a50642468787032225aa0fac9d9185615a44e98d4b01660bd49788cab0392071c31185051cb2151c26782f503ea0ca4166845b8ed61d3c22d8417019513de081800b0bfe128418084f7103226a227bc2e709ed17fe25b89ad1a9e1f6c3b48ba3137113de25b8af11cb1040e180901b02062484491891509422062081c301043e13dc4ec89af0942040a27bc83d09ee26b22f5c93b288a24f22d2c4a112a5168630a8b4e8acf12744db4191913e0642284c4ad1abd13de3e4872f0ed212845dc448d896607f617f8838828704e4084885d028607fc0fe8716890b02cc2c487f901cd11e618188aa88830c3497f441f8b661732209c5a10b4a2b5a0aec22b03163144087926e80e701cc8c5815c880338c471f43b9801e0ee21e4c08b010e00a21ced0d122023bbc52690e8867f09943b9924e867b03b40658152865302bc64642b18a8a141213cc485091a13dc4204127938e0d3c093412f8c2a4b7c9804127938e049c09781d585ee354a099d42502b5049e48d812f138e049c099869503a904ce099899884cb12f41584133824e09940ad897705ca271c093812f136609e41858d5f08fa11fc52d857f0ae617fc19e89bd0c46198c33082a108c223fc4c4822301020d34194872d0e561d2436d81330202116c1b282b307390cf625e861d021a44d43ba87710d7e1f643e4924f165e24d2132c9c7025e09944b14279938e049c09785df1399049e4e4812f024e055419e93b305ee238c4cc89b30f32258c30b81090622131433792bb0d961b9437586db0e321aec0998279067e2e2c14e89a711fe29f40d2841f0ca50cfe49a91af134d0cf609789c7067a09dc4e6433d825e049c3cc8155067d049e19e8976817b049c05e433d93920cf4200830505ca0f22200c12f02b6271c20089cd017b0bdc8dc82770b5e02f2200c12f138e049c4e643c9865a1c9c3e989630c2e362c98f42c38622185402e42858b3e0852126c2c30509079660a8870825f246c4a689c703ca04bc0aa824d0792104c00489cd08820c2c337937d04564ecc17988e3126a042495d936d0dc64b3447f860f0801104e00482f30ace4e2c0ca8a39024625349be8d031df90f2612689c7025e07940aa83c90826253447187a9139111069d984410dc636f447144138bd62c721e4c155103a0cfa126c1e512c504be48d894d12ee271c0f2815b0c3e258c11582ff26fa00240a082e91366188449a85d301a60c8420989990cde128c12689bd23320404315812f0e1e1d2c3078509048211e46358c210bc2076c0ec828907922934631412f8db204ba315c2ff06524874395424d8fa20434126462185d206fc10f87c918aa1ca230fc2a700124df462d8c5d12c60bfc1158281126a2eb4790860f0e524dfc4e6460f85d21c3c99986ac8be7048c7c945eb970629145c98b3b01ea04245b186dd025d07964e3833d05e64cbc96685f3123607944a642b39332269c1fe898883cb17ac0b582b3284a05549d5937d05d2273447189b3133227242f682470e1a1c4438991210e061c9462b874d1fea02e41de83bf164606f40f245f3867a0bcc99792cd123625342f580090802087449a45eb85e64cbc47f45d3895a161497e87630d1510069be8400867b25dc6c385d3067a056c0698889232a167c5bb927e8ba70cf44bb83051b0e0cb439387d30ba62b0c54f45d3926a20f44d3433d938e27343f0833d02b62ad431a8b728b8f042c59c44fb86464bf427d87c50586171c4308bf50a09171e2fb919e89f713ec2db87cc8b8b15e42c5884a8b1b162c43744f790ee1a9a147d249051d104e4e68bad11c50cfe4718963139226cc32189bc84ef0cfc27b41278fc2104c093863b04ed161e1a683fd215915c625d934283d70bdc0f5456b898a04e43378b6917c105160a28c508ac71afc404452b8dd6202226dc84b1785135e2fd869088e311c41be449fa6a2173a241c5af11390a06180822b05021f220b1c21f02c511c65d483ee886b071418d8bde87df151c10a43b9801a0362168d03b207a0efc73d42bd98920b4c63b41cf8c52203205ecab5017a191a009c2bd0c222f5c105400b89060584213801307fe002c16884b30772357c55a849b0c2250643c28755039d0ee621a82d10966120c235842702c20ffc005899d12de0bfc23883b912260fbc10f883313362eb49f743b98772266a238c619021a12cc88b8bd90e4e11c436044839ed211ae0aa816107fe4f84009800b00a6134c091895b08d610bc7d6802708cd11aea148a24884f0b444ee8427001610d44cf94190f1e1afc00586ff12dd10d6005801312b5109e0aa8426839f256c0e7899482c3004c1ff800b00a605840aa8ab50c22265c4a2895b12de04341a29365227d0fd61fa8471285105860098053001610d4259816111b510d65938a25162a1e9c5b2442f821a042c50744278026002c4ee88db2852256a209c7e119360cf6278841280270ffc005833d0026))) (q (q (ReplayFast.packedGroup 6 0xf1e15583c6879f0bdc33a842d064207e425680fb0d1e15e427f85fb0bb2435429783cf0a56054c7d68437221a1a7c444452b82761ee21e7d0d51dea0f2c1e7943d1d32029404988b284bb0b4c12e444197c626d20bac175259e22c21e3c1252492496a015c155005509c61778aee83bb1e143e98b29135e127431e402b801608ec013802b03ba0f1c5d6827112e90f1e17b85852346180c2fd85ad0b91077606983212332465408c811310e209e4071876b0112011402182ab11620842015c02b078e08ec01381dd088213fe0698321111208448a8914f0a8e0b22220c0d3014a26920eec3c709a6119a06dc077019f39d444440c381b64a0a029c1c505ea13fa015c23b004e00ac5bc80d30f2a2ad41c28053014b3bd486a83e921d9014e11d802709a6119c015c0d30f2a2ad41c291b90b6a0c840fc805310f2046408983b70a1a21c413c876b00560d640bf8ab50f2a112c0a080cf1dea3a6485a8ffd00ca024c06186d322c61b341a881dd014a04a471c417d80ee05f21e3c23b004e0c8406980532332044c08c887104f21dac8ca83c7198e10f6155909087ff0fb41f491090a8e43521e3c32101a6014c8cc8113023221c413c876b09a611b404580e284f3072c8ac41918a561102024c4f509e2192a013c3c70322032c05e804904f20ffc199849d0942002c0248509004e2e247608b3084f306443cc827887ff0bbc9bc42798016064405e80cb078e0124284829f04f20ffc21e85eb094250643c39125085a048c67289ed143650449da85e10c22198a1ffca190702292a13cc0270093002c13c830d17320ccc37487db0b8a12749e8942500920ffc4dd45c584f210b4091810b085a134c2338fac887b28541c08a4884f3002c47294250aca1e64112d4190f0a1d5421684d308ce048c7d6810d142612cc20888e7087a2352024c3190cee0bbc2568279267a01242e28224895f043450a43c7895e02f406581910c820f1c157863b11c117ae2f5801c878f0abc22785bd11c20c3425c84d917aa1e1406083c68c8312bc4df462b8c5623aa31ec9ab26b22572315c8cf11d2239c46f87c111a917fe4e98855135112be0658191095e18ac30b85fe8c770c3425c863d094218ea31ec9ad10aa27622ffc5ff0c7918ae31580ca8c6b4f44a1489688c5718ac31a463d861a12e431dcbd509b203043c28ccf062608b41488d47135d18d631a80c1097217fc26c87850fa61c744d74635861a17fc5ea462b8c5618d406084a1061a32240808817199d18d6315830d09422f52315c053099a06dc18693d117aa030464494290202205c5964209843a0822310ce0f051a333495a461f945e169c52444af8322032c05e88e50c2e12ba30ec2ed106e237a257c8e500a650942b284af09b21e143e98cd911d5185e02984cd234a07d45d7429d85de0a72138c9c3288a2712105c271041517fe24e89bb10aa268a0bbcb45168e2d040bb8ab08bd70b3416092f084db18a413686f10b56325433045df893a237a2dec4a113851596250849d146d145e24e89b4866b127449842afa84a002a0a4c4cd2401032e49280bd019606442358509004e234449d84a1097213640a48785053e0c4c324414991a224ec02b8926819702f40c8893911a2032c0a48313045a0a4425c8931127a2ec45d14149924e22d449e40cb88d6234426981490972145ca14893b124e032c157850719123204499414985de12b445c833501f605242338fad0216042456c85c50d490a7614e916c87eb042c1fa45178942127457e4191817a3da2065c191127102f60aa80cb017a24a2065c155019602f44a044cfa16a44147fe8c2521a912561468e6d1c1d109e0d9880f277908662308c4082fb201473a8c848197109c05e8219160e002c0aa80e7019605f432a8c2312e212d426c87850eaa25ec4b98957092a25d210ccb07099e177c0aa897d12e2243c4bd821912e5133e0aa897909ee002a24ac411087b043430c843c8857134c236906c809301242b2842a884f02f40aa842688b7240c2f388fa884f25fc4b9849d0a2d0ffe1879301139d058624a8cb682370c5c00e40bd817a249408d80bd129d046e18080bd02c2251c25a8a751072254a081c0b30b124fac07340bd817a040c005811b07fe177c49b43ff823624f4498849d0c360b942678908823724ec173811b126612cc0c8c8371261046e2f5893b05ce128408d892705fe20cc25a892e8207002c05e8939020613dc49b4103832224cc259893d060a040a0c8c02308f624f425b892705fe040e2848839127502f60c8800b020617fc08180bd156a18441ff901b08b6341c4da43ff81660bd455a91b90a8a16f205ec1030c9a02f421383010206193405e83ff0c3a12d419388390c2e162407380b31ad605f4155890510ae25a230bc4b50602406c30b461d934a26b4259883887ff193405e830100a6032c80d83ff096a185e9e8883287ff193405e811b12ba26b4197cb971345040e1ff810311720ca4180832f124626ec172849d10650cbe197849d0c1f245c41e89a2865f0c04419930305ca169c48a410382060c04194883913a1040e0818c7d065d0ca625b84b5135d06460c8800b065217fe17b86ae8bbf177c05e4329865227441808839091b12d44d4445ba7a2406c180845b235612d44d6445b843e2b3a194c5ff084e1954073817d0196) (ReplayFast.packedGroup 6 0x8ec01382d5009101560158f688093002c11d80270056134c02487e702b50126269802b02b608ec01384d304e2012423380551685012611d802704e2134c024846d08560156480807922090126024823b004e0c549db85b518ea0d5426686a70c66030c13881b301c22ed40218900809308ec013827109a60154236842b220a012405293d102fe01e60d19032809308ec013827100924f440bf81a9035a3ff49608e4a809308ec013831505de0ce4138802b095a1a3c12c804903523ff202ac23b004e00ac02a914f014a02b410a40558476009c138802b00aa4f44056807901c20ffc0bf40ada7a202e40e680ad17a901e61db821501c645545da8043190e09a202ac23b004e0c541778339013e00ac07d84ad0d1e15e4125825b04b2326c1ba817d267e0f2402a80dd00f221c202ac09f0792038c0688055005105f6080851702fa3224056c31106122cf204fc1cb019a0ecc056809e842f270c628896883bb4f4431a9429282224320e6c5df02f906ce4368447075905fe54b8a6f152505f65248a1526b2291a061c5b70c7222ea058c871011901264f4804917461e144f3885b120d029627884f30b1901265358a8b151e22d44f14043989a1fb42f28c4c8057002c015823b004e134c02180d300920a8457683fb04f2029423286690c0217e416485ad102502961508ad28093010c11d802701a6085c0158321009202940bf821105a60b1421980912446095413540a5809200ac021823b004e034c190808b010e09e4058820d042a08ec013817f01860e1c73a80a517f5030e32e8237079d02c611d80270086034c10b832102fa08ec013802b0086034c14440498476009c01580430186034c07180b104f206cc23884d3042e2eb4232864d0476173c024930f266e133a0bfc6010bf216b42e640c38476009c0218321042e034c0be823b004e010c06980e3016209e401581b308e2134c2328bad0c0217e490985ad102607343ef8e39130e030c0bf41b381a6038c0588279042e0c8414481dd04ba0eb41d58be907aa17241088e7505a60b140d9425d852a19741e785cf046e33541ea848704ba0ea20eec0d30512085c190817d84220b4c1628cdd03ba477c5f4817c851318042fc825f8b5a0852024c295080e09640c280490cc109768f786ec82ff29941c08a7e8187134c061414d88fe4c32061c465207d010e0218ab50476009c0698795064200ac66491b910c2376401181252376359c5798601100a097410882c524b609ac32e8be9051222341ff910b1511010e11d8027005605fc11680c323f6053402140c38056142411d8027027605fc2dd847b09a60c844808873045a0a54944917101a634e482285a30816119433491b10c02030c358825f080e038495b809088170a24002840685132fa41d4825581c22ed20d9d22304d505fe12a823b004e00ac0d9866102fe3b24444417f8cc2034c32683210476352c8cc8279051218b410882d3058a0b24219817f06b20ffc26741b384aa08ec01384d3005606cc150850909fe119457980d30642222410881cd081603841d283db229e165227fc23b004e034c19091990232044c13c821110e20b4c16280e30867011489e440b92020ffe7118c7f276241c212ac23b004e00ac0d98af305421424190813b0cbe095412c824b23da4a0c882910720da3ff40ed81a914a506ce11d802715e606ca134d06d1ffa3bd48838e9903be20ea0d9c2690476009c26980d300560c841fd8279036619a456984648367142406181b90366038404793ea84f3034c19091990232044c3b5887104f10fee0448b5e87cb1f8c71742698476009c579823b004e034c190802b07f609a48cc866300920f92134c6690cc6112c024812504d10f9611d802704220b4c16283e487f708ec01380d306420fec11d9247004d0fee11d80270642034c01586010476009c10882d307cb18844804269a37609a20eed2d524b505f662f8152805700ac0054175864204ec0e28c3905ea0fec41f404382ea05f2015c02b096610b402181d527a213643c486db0f0a1f4c269846721da36c46d7823b004e034c77a81dd175a0ffc30882150b3e102c4d783e50ae226ea1ffc23b004e034c190858f0202044408b887111d9077602181d50476009c0698bad005610b432284b309a6119c9e88ef51b5e36c4876910d09b21e140ee80a507fe0f948b8876100ee10cc7d643cf95ba0f1e2f785ce86d7011494f420d86d608420bbcfa3086e4302021c23b004e034c11d8027008600ac21681770f2a13fc0be8645085a134c23385c482fb0a4c10641778476009c015842d0086134c0ba810108ce05dc55a817d088218443c28755183602945b841759646045c1498111039605d40144177801600ac21684d308ce08ec01384b3079e4f4426c84d308ce13fc05281dc808708ec01380d302ee1e5455a8155248608ec01391b90b6a00ac216825d0b6e19dc3f7832104220b1492d87090086002a0bbc23b004e034c11d8027078e00ac27f852b02aa2bcc0bb45c59f5a435421b910c82ef12cc21684d308ce11047d690d5014a1e1421b81770fa6500c4d743c7801608ec0138321248e08ec013802b085a0554295804395e60c8409d84d308ce0f1c6d9822d022e044457488710396038c43392b7176a010c061826a8a5700ac216823b004e134c23383cf0015)) (q (ReplayFast.packedGroup 6 0x47f215fc1cd02d2031c4ff8b1109420c340b480c717aa030458541cd839a092a148d4291611092e0158169129d06de24e8b1a82ff20e458b4169836e002c0b484f702fd06ce4708933134a20ac48c4169857e05a40db800b09f627420b4c2bf13a205fc148800b036e19f40118169049606cc35e42b792fa11dc4b941b780160adc0db8a75139d0ade0db800b14ea0adc4da800b14ea03d42f6848d04890ade0058a750523031c4bc4245893a0b8c5d188330f0e0adc387824484730a4446f41b7836e08e423b89b6847306dc25080c70f7a4d0430887cf0ed2136425884b512e213ac17e83010d5624bc2d989a8836f2754005823b018e0c744e1817f036e46dc11c8af305f506de0db82c9066226e449d834b06020d02164c0c7036e0c744e18b55236e0b22198c00b1f7e16244e8423984760a9c004859d064a04ec33b8ab501a609e431c86330f2a004411c844b06b211b44dc42c9924226b449d8969096a0c041648832863b02d44e841b7818e25f20bfcf69018f0c74063802b129d031e0bf800b036e133406384fb063a26fc4e78291136905fe015817f063a274415fc477136905fe18e894e81f70714178915b282e30d2063c31d018e009c4a740c7857e031c3b6800a818f11ac15f82f3095a06dc26688b904760c7418c89bf01f60d0c0048441259a1e14890817f1e323ff40638425051903ee15f846b05e603ec2c5857911720afc179831d126e23944e7891d13520c341fa91b301822594373932f10fa1c14480859f0cfd0afe18e8027129e0afc198831d032a26fa198c15506620c7447288a5139d0afe0aa831d0662128415f89368663274418ec02b055e055418e8c29066202d44a543318b664bec258889b0c2230a400580b50b9616042ba8bb311c221344b0431d816a0c7430b88e0863b02d430b89330b7a32b44d2419182720642128c29b04a1001606f800482bb0c340ae417f82fe4f24467816b11990b4e07a8972821f3144087813905c6178c1158496851316bc2e642818c4e4042125c00b016a02f4220816985c61e1c3c7870f0d7e507419882b7060205f449d80b302d108962c88fbe82d316440f9816922810776059859105f2450a05ac0b503ba092c25082250056107c065833311a5092e0e680b50056254a112c0b503ba00ac469895509ba12744a441dd816a02f45d680b5005605544a084b3016a002c05e8af3005608942e98953094213643c287d301a6255448581dd069215b411188f0844b055411280b500562502112c0b50056254405a80bd15e600ac4aa890b0ece0c14a0740b5816a0bac25084b309b2100c3c3421792f6186c4eb40b5885a02d40e6800b049623a409c810b0f4225f4112841f0a0231f449d812312d2085c490830d193e0d12112c1cd044a2752125c155016a0734259800b12fa2d545d6893b04960c044ea88331bb211cc23a8c7d12d20a04490424b839a089614889b8839b29d400540b5801602d40e682af13b20554474831127a2141a05ac0b509660b8c11289d927a2186a112c00b1172174c1128833093a0cd430789ba839b29d44be40b5849602d414481cd12fe1e8447542898512275c4dd829189662e8c24e82d285132bcc14482e909660a444bd897318462e8c169c5ed24e24e7a148c4b3060a1cec2b38832816b02d4125c2af13aa27648ce815511d102d605a897d13aa1cec4ec40b589a602d40ad41cd839a46743d0897a839b235c39d88e6816b12cc05a897f05c608944198151893a26ea05ac23b085a002c1c0815104960a2405a81cd12ad092e187829105a625ec41e824a85a7127439d8972852312cc26c85a10f1e0da44bd42898512243a0a8c291125102d618e84ad0b0a02cc05a81511a620f7416981c7091e219c004833c89ff187c4fb44eba83a44ac9a040e78b12039c24280b31f8112560cc84948177130c05d404180824ada242c4850c11074e25281d287f70c0c1fd4053815e014a21ac13d0869009e11d8026899f0c6c5db4497860e217223ec47d18750d7e2528776815304f45f540a78cf20d7a001c0a90006029a245c2071fe911ee23d89eb03be39ca23dcff909164192236d079211a1084799423984721ac2219c399035647e2215c2e902d64cb2205c22314b90fee188830d15c50d16115939885df44843e9876e85230a44065424b849626ba164c47308ea0a02148c9330e7624e2144c91f0e76248a138cb2b15bd09a61828a3484bb399411f8e90839b1cec0e6896684971cec4d5422586020c1449e41dd92aa2f3449f41cd979a28c41a241b3896612d44d2417f921205ac477417d8ac224da0b0c3b519fd030e24b8160815b0b1467d40a5815a257a024cc2d12e500ae00584d30476009c015804902b60bd40e2831517fa02cca0b8c60809301240054079a6062d3c5ea84eb191101561828838809301540528079009208ec01384b9094213643c391250f0a0b54061844f05224bac4eb892323ae26ea061d4250972128426c8787224a50a44af81dd015b179c4b340a580f20124a12823b004e0b5401580a5089e239c01588eb096e187446740a58942012411d802705aa00ac3158c29044a238203cc07900925094052844f0c69029603c8049284a08ec01380a5052212e49e884d90f0a4bac4ec40a580f20124a12863480f30124a12802b11d1012601584d302b6) (q (ReplayFast.packedGroup 6 0x9dc225890b00120a9c07a8f0083af0c740eb817d11820b8448a84c314ed075e18e84ab03ae1ec40e9c5e10a86242a0c8d1b7121a0c741818b67124205940c8817d108e130c48a4191a36e243413b890b122a130c4124151863a017432186111786243207fc14908a6243c18e845f08c624644888917122a042c07f93f08293245c229890f06060c740a884c70292247c5b381cd124105260a88453121e0c0c18e84e908fe126c2558921203619b40c8892317a205241368909121a242c084822b0286512a0c8c31d098e131411e8be10142242c3e3890d052a368c31892e682a3114c4878303063a246425f810b27e2104402e86e30dca18443b291250ee205440c8892304ca24340e99327121611ae07a87b283a7248480d84a503a61a0c48585e10cc9064618e8c0b01ee156c4848913122a0644490415188a6243c48c93f10dc6449418e891f05862784491855b124103fe07f815088a7056418e444189e2492a206c10b095d102655a8155004618440938343057e0c441738d070591101629285ce880306e470782b687eb02cc1ed9229285d0f6642a829087af0c6c31f858e878b0ebc251834d07fa0f12005c00b26f90e76005839c8567002c15941278016049a1c0c00b10290dde00593b286d3002c9b74359801629321a4c00b08090d160058b908687002c4e5433d8016103219ac00b12c50cce00589bc8663002c47143298016290a191c00b15650c76005891a8623002c4bb430f80162732185c00b104d0bce005899885d3002c4a642c9801626ca15fc00b13910ade00588fe855f002c20442918016269a142c00b1269092e00589c6848b23ac9f889c48473324c1bb83a6842f138424c41fd9e7a3d3c1c58f44817b15a42c1805901790776007800d00a603620e6c4ab09c906de33c867b0a0905fe9738da282d312ac43a416586464ab20a8c4bb08220d9c21d40358066144c01a41338d6a1d7a065c00b1311031e5b38984816b12a41ec407980f22fb484940798bc21e0c5f6909480af100402b90e5072e42ba02bc39b27e9015602a8a8d0bd2297a02ac5e70bda298a015c4bd10a1009e599800b8056009c02a80c712aa015c2d28079016a252c00588d302aa2bcc4298941154a512449f400b80aa032c4a08079018e255402b85a512a6009c005813312160bb418884b702ca1362099c0b3111d032e02a805712a6031ca22895480f301544a7405780aa031c4aa800b004e0774485894f016a174ca12894b12a2250418282e5128e4dd49e683d70e4e0bbc49f885311a50156065805700f204cc02a815106160554474856505d61ae498185690b3e172c472405580f2015c0658133096e009c5aa8055061605a4069817f16920a1493f417f80f2032c02b8133096e06da0b4c8e91072235a02ac4b712d201544ab41338266002ca128cf682a3055446a4133896e19bc013813308ea0544185822b02d20c840698c2305c64dfc93f87270b3e49120b4c0270016077446788d705d20f5c47385d311c90546099849d12bd04ce005802703ba12dc06384d90f1e1afc9bf8957121e4d6417482170ba625e2065c057018e23ac2298133018e276417584a100f2032c4b5413380ae01e4063896b11d60ca4229802700160774063892305d20bfc0a8883280af01e402b813327a20c4498194290b3e25a417586b9105a31e2099c00b095a009c0ee805700f23dac18a82f3284a04cc1a18009259a0ce42128ffd20da3d6488281a9115904ce4b288b5139d015e03c8133018e25ac02b89d88267009c00581dd0972031c4b5892302120ba453b81cc80f305fc0fe807902aa05a4474407982fe04cc9e8807883fb05fc09984b727a206de0db84d882ff002c0bf942519ee05fc00594250266145c03cc31100f2009a0bfc17f026612dc0138f6910a625d418289b116ba25d20bfc13302fe4eac0fe81550472239a0fec4dd233a159a0bfc0b5026611043c786bf26fe25e2099c17f018e002c09981cd92fe50944e94133818e009c005813313ae174c4e94133818e04cc4dd85ed065209120bfc0c7137611dc4ec40cb85fe0ca441940bd838a0c6c57385ad0636454a013c1cd0196009c05e817f096e07f49bf872f0ed22e8c49841fd819624a20bfc0cb02fd06de3c786bf26fe0ada065c02702aa032c01380bd096e07f45d18973036e268a0fec7850f1e1f4c35f8d4f26fe25c20e6c155004d04ce07a89ba8197009c0aa8151018e009c05e897f06020ca465e40278196234406580270266234c0b4c47711bd04ce09980cb004e177c18784b711a632f446b816911c906de2d38a0c8267032c06388ea819704cc0db80cb08ee24c20dbc1b702660cd418880cb097224ec65e8929055e24da0dbc13302ff031c49e413382fe04cc0138855128e11dc4d1417f804e04cc25080c702fe11dc4dd417f861a031c0bf4133836e21540e689ad0016134c09941cd818e17fa0dbc0c7061a05445ea80c1135d05fe5ea80c1163105a615788e882a30544063c02b049605a40638bad0179031e1258169016a07340bf80c7036e28245038a030ef212d40fe89fc836f092c05a81cd02fe031c25c8303107205a44a940c7849605a406389ff16222c342508779052105fe0b480cb02fe073450482bf060220e425a8a0282ff12e415f8301107212e415f8301039a05a40bf80c1036e) (ReplayFast.packedGroup 6 0x3b1c23b80d508e215fc2b9825109561a3c16282c110364d449938009260e221c0e4821101be06420c4cf071e163c141ac8ea281ab0044763857f0ae60944231881b26a24c9c0048477260e03540c48347110e07240c8c347033206d421393bd0cba04940c88eff1e0e3c0c78580351df907260ab80c4832337d46f48ded0f1637ea0c4d285036a00349de40d5a60e004476393270afe15cc1288427112606bc004846308ee038406a8887188a14bc0ab8123018a3bfc7858e5f0b2e3bea06ac0e108ee118c940807b0332004440d8ec726a215fc9938009000e4c1c3268157055202240918189084e063c32e88931cc631142978191021e21ac28e80d50a2a1e6c8af816f07be09720c8c27d026a1b5c89081b304e105fe7d28f9707163e72087c2650216043407d83fd1421005e1ca8f3a8023004423b84630cbe19642f09307264e173c2b4858526a2109c24a803d02ae043c145880114d629a453381c914d9004623b84630bee17f4940865f018e4c1c99384ab0b3e19d406b85cf0a0a15a42c29351084e120c24a805901fe0d1c0088091002e00640bf4011895619d4007801102ff0ed420d8216821f225421940ff94f6295c53c8a7f149e0cfc10f8959275629c2065cec7024d031e2fe8422807b064446c80c7131e032c01e89910992142c4b6810f13164c1c07f92fb043e24aa01ec10f02fe25b40e989591316064446c80c7131e032c01e898d264e4c1c07f8223055223d20e9c0c7131e032c01e898d264e250c0bf896d05c6064495888d8821f032c087819111b2031c4c780cb007a2634993894305c611e423b8986807b032c26e803d130e074c8ce8990807b262c0c888d903a6264426280c7131e032c9838149045225640bf896d05ca29dc08089850066250c17b81d70bf600f434883d7130620ac495422983a622d44c841d381961374063898f0196142c4b6864d0606074c4a182e3283a1e8439389870e2a46dc4ac82a7045604242dc8d370c224f1c0b2892a83a7031c4c780cb05ee229c4c289590c86261c13b898a82ff056406540c78196031c087c15912d9031e06381d2820f12f408340c78196031c4c6845f021e2564318815711b2131c1148991064e19f427484b708fe126c4a18be1052a1f1c0bf40c78452264418280c68453032c0878959175626340ab88d90606031a0e9c0cb130e1e5c26e410f89b2262c17f867d225e19b40c8810f018e2632087c8d90196302c49584c9021e261c274845f0c5211fc5e78c02821f042409c93f108f2043c24b821f0442250c3d98229122223d407782f503a51366065899109b213760ab88d889b319f489792b081770ebc05d41f786ca07dc21b8fa9071e3e8a26ac66d075e1c845fb44bfa10641f41c49088890b0ba419a83310e6e0afa217c0751ce90fbe2628a768673130c148418b866a062c142432385ce0bb41914329861204e438d81bd25150a5e1f7927683ef43ac881838f21a5015602a81f7153109961948395071e3e5207dc265085e2c9a05ec1590179039e89284d4817b049c05e80e70f320adc1ff8e6d0085039e14b831506720b1455d40bd81ce0c5417881c50a6e454c06e854522b630dc07d80bd2311039e0ac812701ce0d0a1c0c4ab024d07de33e8055151617c453040e782b207dc125889b061e1e641748297056e0c6c14c82bf01ce05242f482eb0cfa0554198848505e633142b783810fae1b8c29d448582d619f4242859d2009039e0e2815501ce12fc19844d597fe0b22269c6e1257512fe6628a288803266c529856f152907de0ac831b03ee084406f8400851f0c6c14744bb877e1d04912833c897315740bc85c285a70b4c4a044b7931e25b44c2823d132112be7a384af1ea912d61ad9351170d12ce155828c8923418c2489052895f0e2c79f44ad895a12bc87a8389217112be1c7838b215512b686590a1072a436a250d0d921920e5484f438da0ee41fc1c68e28814f1a3c8b280a717cd0af617a81f3057a07ba24ec29115ee0c3a246c127068511de263845f039909c61388a1c88eb3ec4727812b1ebd11ce54292c513cd0a1e425828688db030449444538746482a116c26b045a0aaa219d46b241a0d1a1a2d023206210dc7bb4341912a4832194cfa51f3e0e247cc42d99be637dc1ca8df884cb10bc0848a24848f098c01082aa83d70b6436441c988220f120b3c979139e059c4df411d89920b340e281c9023a4ab20b3c64d048e059c09383290f2e0d120b3c24703d625944e788e50c324fc48908b8d0e4e059a0f5c247139e23943d9830327e2448437487270fb64c044e9831f04ca07ac18ec94f01ea26d2132c84f13a1091e0ab824a820f185418287dc806703d42f6830305c613149bf92dd0d961ca439583410f6a184c083870f0d7600cc1238ba70a4210ca0ebc4ab0a85074e15093188323055c06541518bce129426a414981fe233c0ab831c81ff0c7407f8159121d03fe48b8149123e03fc48e41498606074c3088149124605440c8891882930c0c18e82c312320524485800905c603d41a08f590f6a11747a9839712210526161891906062d9c490891d063a12ac17b91650292075422e8913122a24449a8858683a70c741818b67124212ac326805d1232075c49184c525ba074c8bd41d78606247c48b8b6712420c9c8db890d0212064430881d70292))))) (q (q (q (ReplayFast.packedGroup 6 0x450c2bd8bcb0d1d005600a809d01a2200c066812702b207140058089001e00a421a80c7054e029c091845d0892008401e40a787020be406e8c370d1e029c9c2860a818f027406880cd005210d400a80ab1006049c17c8159038a002c0448225001e0e0433a8b5116a6083c06380a9024632c4155824704ce09641f240c7813a10d406681c500160224112800f024e0be42bd869303e2319406380d302450056055809d01a2200c06681c500160224112800f024e0e0417c8675001207745a98029002a03a424c83b50abe1a4c06381f08157138409340a785f20b2c11780a6812b13fc0858094813b0e0417c868f0022027405580d900ea00641c080890156049c11282f90cea0374270941722ca15ec1da8499237a106c22e818e8157003c1c082f9027e02ac0e381ef07061a3c12780a6813b004400c8089024e0e0417c8675059e035404e84e10d1e12648de841b088a064206ac01101b201d404481908033007c00c80d8818f123c1da80ed04c24972044c12705f222e406385292262022406a836281130e0417c8088818f0e0417c868e811302cc5c7401b82b2049a007c381024e0be49c3930b117245940ab801b253204dc641800f2261006e09382f90702031c21280ff02ae4c2c993800908ee015c07091a1003607bc14d8089010a048c3a2405780ae0eb401e401b824e11dc983932700120be41c080c7084a0564152815709ca459497680df000a1fd45e280db0222044c0cd801a822711cc75641119e4a3c6c75391571e55036e0939327260e0c72063c127264e22e41c082f922ca11dc985938702d24c1c06d80c7253204dc641913101ab055c007c00f001a4c4407140c7801204442a4866708c600f490580d5018d04460048017007a118c62740db824e4c9c1c080db0cce1524004880f18960d8c00b803c81b711dc9938463001200f425a8017241606e200bc31d002d035670788ac81a711240c840cf86ce00f2056c59d115a015479b40818a7e020473881db1d1102060ec81df1fd9010620a85ee80430e347138e25072241d2005c32101a6055c1258155004246548cc811902260204438827901c602b466382972882011c020803d0b02002c91884be8017092c0058d4b04bd002e152800b1e6239847978f2d0e863aa2056c0e301160832040c15702aa034c010919504961024246832123b63314191831106d20cb4201872880db020401e4027875601b2010c157091a0c84069802102a612c43ca8155111230742cf81c506460c4493f830e804305540ab824b024e0c840fc802708ce11943268bad070e033c09280ad2376038460e81c501b6008400582a51be23c7406a8f3481b706e41fc82a1277a173a067c117019e036c0ab802702221194069832103220f240e5821081b7055c125802701a611941d280e3026e173a013c1570496009c01e92c3287a1ff405bc40506c101b6a1f803c804f055c12580270c9a2eb403680ad01c2036c1d540ad824a46ec0aa8157024e034c19081f9164a084401081c500160a940c08f211e263cd41f58e6080db055c1258321111230742d881cb1972219a013c15701a60c840138111183a072c43383c906d6101c1fc82b6804f055c093824b01a60c849248125237601b40138f33156a0dec056800a80db05541558889011e0eac03b8e74804f009c95e40218642034c924802105c20b14409859f093a0c42010c2bf01a60c8409d91ed00da084416d802080db0a543ef9314804304ec19082df0396053c8f6824b02ea034c09280b701a60c8410882c524924b0c446803d01c601b4010943e80db01b40c840b7834a02dc0718ea501d605820d2c1a501c62ed413585f9079d069656e85cf07aa26040108c9283230ea40c7c347007906261a6803c82ff0c041af410f88be001c30640ff88fe50ca012c4c7004903560d2855707c1031e16c80c71e7a0e6c7a040c787320e5c7a740c580de277c08689e480df042c0848a6c802f005c0fe4007800e1732008c157024d001e00381268017002c17440078022173c2bf8585018a17dc003887b1895001e00884ab0b9e031434488770cce15fc00380df0b0a13942658477264e4a041ad800900de031c443827d092207dc1a290cf21823b8c113909c818f12bc01e406f82462254037829b01210316008800701be156c255868f0cc20b04162854504223112003c5cf002215cc2bf84ab09ca132c23b9327000e4a04004943f110e031c330862f0246031478440c7a64e0044003847709564a04a1f88870012173c27284cb0ab64c1c2cf80c701aa0aa40da8123018a4ef41dc818881ab4cc406a80ff0aaa3c3c78b81a51bd503567948f231e222e6c6f740078b9e15fc255801109ca121c983932707560eb443d8be50bee46c43129227000e0a92008c46308ee4a0401e80d508c6004440d8ec726a211dc1a3815706820354231801110363b1c9a88157264e4c1c998818f0ae615fc00484770322005c13e817f0216043c31784ad086e128411f8a0107fa280a0c8c17f10d6220c32e84ad03fa22b413e81a9086e430a06ac4ab00221a3c16282c108c6206c76393510ae615fc23b825101aa16b40c892610391005e00b8f4907123d020e4c46308e205fc1a3815701f6072444183fd021e269200bc38f002d0726044865d046e2b54108417f84ca05fa0c8c4630022) (ReplayFast.packedGroup 6 0x37e40738df481e7047c0798117022638b208fd0771c52047484340f39c4a035483d40f191ce05fc468403f807e1a9a05ec39f06b902ee17281488157127c18e401d81760a440058285003a0c3c2d380130622049c1a182e715ed0076125801d0292195415f80130622002c1428301024e0d0c5b382c8803b004c188801d061e02ec0058285107a0a4200ec1270686007419a8013062202ac14291b700160ccc3cb8330815702ac19880130622087c093834310920a42055c1270686007419a80130622134490082bf01561f2205dc01302b50076246801306220b9400e83310672028200ec0130622002c142821f05fe0b9400e82bf065602ae394912501750076009831100160a1410f82ff05ca0cec19582f30e4e085c3e9819a802702f419a8127068602ac0a48013050a002c198801d057e042407887c7017503c618491210672051a05dd1d7059100760098285003a0b54174401d8176007414840bb817a0cd411d8013050a002c1988315024e0d0c05581a5057e12141998723061e30a4125401d80260a140058331098602f419a822b00260a14005833106120ddc18a8127068602ac0d281490cda0c2c084884d236a0ca437186e50dd21c3435687190fb606f40e181c104ea1504109801d0b3e0adc99d82a3061e008c2f9401d845605ac215818d0482047c07980f10d69004e05e833500260ba411580ab02920c1c09383430cda05541bb8331272e1b8c0a0401380260afc00e815506620ddc0558149037e02f419a8307024e0d0c0d2866d06320c3c6de86e30dce1ab438282910182169c10591ae802719340aa80128157055405e833501560afc19888b5061e02ec1138284817702ac009c0bd00260cc2055c0ab0176092a055c0bd02aa08941988377024e0d0c336833505d208ac17581b1050a0c1c0ae830f045202ac6de82b70dc61b9415186ad0e3209d41028a9d1da508a619a8331044a36f498482b882bb06c414282e9017a0cd416b802302aa0adc199815d066106c60d8830f044f34f412541b180160cc418a8e0a8317421c83b80db20fd02f605e824a828346cc14840bd817a089c15f40bd862600740aa80bd06620a1414891b30dc644942e782e9000e0d0c2b48a510591004e1868141057e0cd411288b5061e0c6414880c1098646cc37386e50e0a1c6400982b7053a0ba4242884d1fd20cca009c33503f2062c3fb80130361089e093834302aa0cc405e828507b20c3c227829105d246cc2f486e3224a090c8e14225866a04241984217864a092c3e1828109ea0f1a107c2c1248d050e28980390285025e2818097195d083618d81c522b907f6263845f282502b600480ac82ef05dc87541f79de63adc21b8ee283e31734541866719d6035c0c741ef89ae03320f5c4db0b56201a0efc0ff098e09ec9a841dd8eb6053203fc06507d2074c03f41d780ce09cc3dd41d3a3c6053a006c00d06c1073e72190f10222431a0e5cbe9144226048b5411b8396099a05dc29f003a02ec2e785770596348c3348667031e173205dc2f1003a0b349788159053e0aec08d8a8105aa17342cf82c9061e0cd405d833f08c20cca05dc2f306620a4414282b30175072e0748cd4839317342318a830b9e15740c78666838f117428c41a585da05220cdc30f1a9e0a420cac7bf0ab1063e2ea82b0807f00fc3544181934626ac5b389ac82fb2b544454175a0aa40940cd8fea82e34084826819b1fcd05a6110835e81070e1c0414161870e15320a9c3870aa1053e1c38348829b0e1c19e4143870e0d4a09fc38706a104ee1c38370824b0e1c1b7407f870e0db201ec07f007904761cc803c82330ff401e4117872e00f2089c395007901f603e803c82230e4c01e40f9872200f2073c38f0079036e1c5803c81b30e2401e40d5873600f2029c053219d034e18f828681a30e5425d40cd83ae049a063d327024d02ae1838142815306dc434409d8666055c4704085937e008e04e845f099a139404e81cf08be1334314847f0952300c22a8077247a0274314845f0cc21bf40118bab010a06540129207054a4a64053c08f075902760ca831100460cc41818085091a0ba4a0e80e70e5100661dc801901f102160118085032a056a042c4cd0c522eac22f8023010a11f4272408588be13345df8629032a117c9a4826d268e0b340e79327013a19843338601010a462488d817d12f102769a382cd05820b2c22f826d039e4c9c04e826b04c618041509189223641940218400813b117c3148667010b096433040539f5210dc881401799660a9a00ac14d1a620f7422c83b10c6d003e093805311724c1c33a82f90702003c00a80e109c21a3c8b2857b133648540ac809d03de01148d080a7007a11a405486f7015602140b88017015f4d5c8be40ab807a0244038888307fa26a2053c0a7024d027633a82f90702049c983800f002a038402984e111721a3c8b292150bc215a4a0b8159023a0274053c45d02cd02760f5840f038a16fc40f899b007a11a422289a9078a0ff457d8b850b4e322a044c9370bfe2392029c12707021394263805280431fcc7c740158112015c1c0812705f219d400a80e309c2459434785690132016424c91bd0886014c60a802080a7049c9838159001e059a010c4450b25005600a80ab013a034440180cd038a0224112800f07020be40578053186e)) (q (ReplayFast.packedGroup 6 0x1d4086810b11a90036120824700b6020407990f71c8a047400690ac81e702ac00680628157045c0898e4e80c738d406a90ba80b7016c12080790cba007408f405b8482016c079824708a6018a042c40d166a042451d4081848e114a031c241023e016e120815900c617049f486b30156016a031c06302b2090405b804700f1018e0ac82412452056c8ea8525007a50bc070824102920214031808082b70564120807882b3091c120800c828f0c5c091411b92a603d44dc40f9a5aa046a03ec24b048608da02dc07d00b63d2407c8f4e80b701f402d80d51e8903f607e8c6e823f051c08f80d9022643720a3d0ad01b7036c87b40fd81fa06c408980e71fc5044611f803e80f3044403c814701f2393a088d0f7219a0444722414781ce01e208fd0ad0233428c07390ba819f0aac067818a80db046403640cf8556033a08cc29d01b2044c82a40fd835206c206dc0db2199033e06780d902264202067d07b01ce41d2057c243048201862e7804c806f00dc0308e3b1c82039c726406180c2035407c90d680c343bc08890c4806f00dc0ac90f8806f033c01b8db7015e046481a8061034241ba030d03500c20084a358aab1f5e445403386fb22be0034125843f025648ec9148f5b1d363ffc5f9802d0a1a13c40b780fd22f9046601b90b6819f00dc21c90b6815f393401bc0cf1c66008421c800d2452381c28a84491bfa111c88a843f048e092c2168bd300c248ec6f380371c2a067403386fb22be05bc11d80d31ca21e4405740d38c9e06ea067c0d521f100361bf837d09e2003205ec047017901f608f8df6803b0e9402391d5261e13c493b85cf003a00f2036c29720b9016e08880e71bed00f602d80e1032214b402d80dd01c2453c067803d01f2039c727403d9fea073c722806d007a0444774905d00fa43ba067c0791c6e3fd40e79051218a3b84036803d00fb080c2984079a1ba035471e405ba29e016c1ed85290a5a0fd403e808d00f2437c86e905921c23fcc74581a902d901e60738079221e41c480181db158902360658ff5040e43f40de8ac880f3039c03c407d8042091c0a480810916039c0318b7900f30f9c8884063819e26a202dc157229e016c8bf819101be0854044405b933607cc0a489a90232122a010c06324520084031804701c24c3c02d40778466034a02dc1f300b501d6151896080b711ec0a4404d8026059a010c06300b6038c0b2804d00260a1c1e6922907ee0d84278802702b645f40da837d244601dc01d844d004201d401182ad028e0aaa03ac05b00c6038c026802706c213c48be922300ee1cfc143922907ee13cc0da837d079a056c0b2803b089a01d49e780b30026453c10a8ecf055d01d6009827d01ee070c15580791c1e240a02dc0272556016c06e8e1d1c92018c708922904020ac202dc05b01aa01b406e80272556018c914906322023a54816821b1fed016e036807d01ba009c955905b1d1a43a4813805b21ce360406e8075011a018c0ef8ba882cb08ac94e406380ae018c249805700c6037c77681131db9018e02b816500e206bc1478063008a02440cc81930516024c29e923d2202044c858419381c2015a031c28f035e0aec0ff805700c60a442a582b90a5e064c37d915f03b2038414541d983b20f7c85742b980ae49dc0b241af851e0ae402b816524ee02e482d90e5034607fc2a3821521d2218c52e9085035e04a20ddc5d103750a3e813901f022640b20ecc52103b20a3a15cc05702ca01c415c42bba0c6044c825429185223fda15cd23d0b990ade024897c856702ec19641b5a4ee06d2158cde51c0a0fac72342af95c2102c55042a98482090c47389b713aa26744bd89ab05ba2702151c10d02122382150c07b2706035423a429f851a02b214ed049209a039c8234297a0a2036c824429182263f92147c3bf10690a2e74281131d290a1e1ad85c106ba13c42738026850b05349128c0e82cb0594852909d01ce42ba0b2c1652182036c872416581b2044c867401d82ca0072140d1690039077e0ef801c83e307c400e41cb839600720f5c1eb0039071e0e3801c8393072400e4195832a00720fec1fd0039043e087801c84fb20bc00e42799442007213ac80d003903fe07f801c84e7146400e4025804a0072138c477003907360e6801c816b02d400e426d89060072133ca830039099645e801c84c722fc00e42618ab2007212fd2ad003903de07b801c84bb2e9400e42598ab60072129cbbf003909465e1801c849f45ac00e424b898e0072123c45f0039090e22e801c8483118c00e423f8992007211bc4e5003908b6271801c845712a400e422989c200720ebc01d022a075a113c5530039055e0ab801c844b01c473a4219851a4bb470740c988c2032410c421788261d6c157421385ce0fba105c2e7060a0cb493f872908de343a102cb6711bd0586943816083a7074c09241e58a4a320a0ebc41708ad070e2e4828f0b85056e0ad8bc883830a5497541b9858e0b1416081b504a606e20dfc3d303c906f656785e7159903f611d80fc837715040eb4165901a05946774159822e394a009c159002506c60b880d902e9066e50e8109163d06362e6842f032105fe04781ba82d725c423688d682bb08b4156415b9afe03546cf4155935a23a4415893a828f4d3c2c74141a15a391408e90f6824f42f41e090ac823f) (ReplayFast.packedGroup 6 0x251a008c01100ba004c53a864d007e25c2008c011002625c2008c01100ba193401f401193460d3c1c0809700fa006c24f897100ba00444c988dd0292062445a8033209e41f44ae894704460a4c47c409780ba0d3c00989a502b225c2024c01302ae008400b805d0c9a025c13989710092060204bc9a50042005c4d7815700ba467446e405d935601560068007004101261818268807f0c140c04025938623a42e389d880330384045817d0791005e00b800902ae004c2e78007004a090c00c825102460a9c5698219115a031478040198b9a16bc06b85cf0ad2016411f80170026107c3508019045616042c485850bde02a417d85dd0185006601f802502ae173c20f8019074a149409b80ef06c500fe00b80130b9e08fc00382a7055a07ac29383f88033009412180170b9e0064047817f03da012200cc025000e173c00b81570b9a16bc11680190486035c0048219015a22b40518f01049a0312012c5cd0b5e08fc0ab80170026173c20f800701ee096411b80ff004a015c8db808f25da0a9c14f401982ae173c20f83850032090c03e80f701fe0e9a00cc41f000e005c00993b915a60e1411f800902ae173c039812303d61f942bf8523092a015200bc1570026001c01f808f00ba2b4c00b803f011e006402ec23f03d60a4c62340198b9e0a240f78013083e001c00c897b13f205240c088e7105624e200cc0190486004c20f805d036625d202ec0190486173c01f828903de15a402c808f083e026405d809b164a04dc02e85ef0372032404b409b803200fc2e7828903de026405d82430b9a15a402c808f000e026c0dc811101930bf405f80c199e623a205fc79704090266121812301ae0a242e7856900b2023c11f8013083e0ad44ab861901320ee40c6852523060d8c1e580a91f7102662e7856900b208fc0098677164a02641168499081e22bc46b403f800e004c2e7803f0a46149c0608611083e00640fa85830b9a167c2bf80c90552052408d80be8183094412f82ab280102fe4b888f30292235c104892880bb17340c88049281a39d201fc5cf0ad2016411f80190486004c20f8677000e07ac15585cd0b5616bc0f78505046200fc12f82c101f2175c02e80bf01c608b45de40bf8ad201641dc818d00df09ec1b1405d84be0bf412192150746037c070841f000e004c15581230b9e02e408780fb00ba02fc16880c1021601bc0868b1e821f16245da810e807f17342d585af0a0a08c42e781ef047e07ac00380130556006412181230ad2016433b86a1031e176c01f82f50b3608b413d80a90132012406f83a3176a02e4087c28d018901260c680e2807f08fc01f8f6519a1006611f82370b9e006402491b9181216bc012410d84422b62060c8df13e2282c4ef8169143102fe08681090336237c5b38a3e80bb1e344548a3c8093004c11f8237083e173c07b80ff0032160c0f5800700ae023c21e4019847e08dc12c80f70b9e001c90c8179003209d4128825f156a47dc16582c1004a149c23e826a803308fc11b849b01ee096400985cf083e001c308815701fe02fc08780190292239c49c89ab12f60c0c02e821f018227041e891b712cd006620f85cf01ee055c12c80072432004c0a4811b12fa05ac0248f5700323bc208dc15102a9043e4b98995137224c419d8148817f02fc06440ff83ca460c09b80ef8772038a064c8df083e25cc49889a31056052205fc0ef01ee486420f8149017e307c064821f02a224ea064c97d12de235c4b880490272130c859841d09a902fe4bd88e7127220ac4d5405580aa22b47ae8eab1ea20d647a540b99f1239a47c68f8b0e863aca053c95d135a0cbc4b84007800e09941368023001a173c012ccb92306324a003c0a7017e0a6c2e7856900b217342cf8157014e032400680ff000e0a540a285e10a46196c0b2827d03fa01f4087802523ee0d9424d800902b608d4080827f038a07a4267821105c202e406f811b12fa25fc26988d68237046c1058687134223ac4d787c7075e130c3f5411b93b223a4482811b060a04b470081a1029505962e780a7052a17342cf856902ae0324003816502da082c4dc88e912a611ac4e1416d938a27644dd818312a905964be894112e6060c4ba4145814e035c006825d0c6218bc202879281930a6405fc5cf04ce148c0e440a7817e01f4240827d000e003400985cf02ae173406b85690b3e032405384f10a4a148c2938ceb00ae08e412e84b900f6037c047808b01c2184410782a511162d4c5fc80ef028a25f44bf8165275e235a0a2cae5028a23ac0b691bf021225aa0b6c4c3135d051610581450d3a230c2608a32814f17340ab85cf04fa001c05391f6828b1f6c37488e91b7a25a205fc007031618442e781570b9a15a42cf816d15ca05144e280bf11d505b62e6859f0b9e15a40ab8013000e25f44bf816d02c9062e0ab818b033a001c2e785cd0ad2167c0a2c20b028a25a20cec0130b9a167c0b689568317062c009897e831709742f080070b9e15a40b9818b0dc609120c5d12513b21a1c25289ba828b270c0a288e882db05b450e833f11bd05b60a28974814f00340f88c7d01ae17342e7801301fe219412e8227004a151c9038c9506c6029c15241658416255a0adcc730b99056605d810681e707bc1404081801a073203ad0cd21ba044c85140678a66153c8f2806680b7))) (q (q (ReplayFast.packedGroup 6 0x76c77288351d1500c674e910f1dee400c04981e30c0d000e0108035006201e400180371c8a044c71a8079001a11a4914842d088e395c8be84071c321e440698e54806f00d408e80d5215a2aac87f803706e643f201bc0d5023a42b49148ff503560034234842d01a640aa001c03100f2008401a84f10006047406a90ad17e60a82001c0790a9213f401d8e4517ba386472b81131c6a00dc72a85110c9e019c001917f080d00de27884fd001a4d5c302846906b60e0414083cb088900c672790f7022e018c01886b3054100c608b80630042003401a84691b8a01e401d824b088e10fc91d9229222609ec74e9003006e40dc28d81e3006100d67d3804b008600d47cd8fb101aa039c6ff8fa1017a3eb2021c04b076e00d47cd8fb101aa039c6ff8fa11f5a4854917806b001a49d40218fb71f7206647da85110c9e14e42e8854f0b9a1e6c3ce88c9042e2e52026c0650099012e01a8f9b00963eb201fc03f00ae08941d34035806a3ec40688e6a809b0fa40e9403581c23e1c6ff8fb1006a3dea025c04b06aa0e7c1d28c7b1bfe08a47d08fb1193a3284026923b00de39ac7d988991f0d01361cf8fa100960edc7d383a51bfe017c0268f0d005e013c20c800101060774363404f891e3ec41cf8fa10a6a012c1db8fa7045208b41218c9d266a106c7dc91bd1f6e144432781610299012e1d28dff073e3e840258fb0809b0e7c7d08fb100960edc1cf8fa11f6214d47d3804d1f66143c5cd814d1ede1d743cf8153033216a47c9404d80a208a464e8ca101d209ea025d29517363dba021c23f245e49d4351403f8496090c129403da1f2437c073910e8057157401f402980aa0b9c473803d11c1001600288e111d600f4182812f005603042f080cd11a500960108013002e0094014827311ae00144758107013900f630a8d068053004c46b88e90052237c012830516cd00a6010801711d5009602a88e6800b02ec1a787d4800300041ff4003800200a403c400182ae000403d80050016000c00380170086012c009802511be0fec0858cbb17310096008807d13f600f472c859f004a02fc1738af713ad012e00280030016001c0218013002e26c4022c09700f9010e2c28060807b01c40cc809719e6276c07888e8800700a4002801b0016000c82d83b7029a1d5c8e3906320a6037c2778ed48007037c00080050016006c014807b0006013413185bf205e0e744fb8b03012a04c2001c3b71dce05343ac86cd0332004c0018149043a0aba001c3b703a202cc0018e5a80370014021400b804200342344005800206640148005001a090c00980e10016006c37791d5245200f46778c110965006e121811e8017066463e85cf176a1bbc07e806c800b092c1294001800a004c00083a500150006002800100420d542d680df04290006009800501be002c00082148017037c0238199004202440068791244648a4107815d051900060058199000a027c00083c8801708ac0148005008e027c1d283550792021c02e8861008a01341158029000a011c04f83a506aa0f24043805d10c2011400581231d92006c009804f090e020406f804b02ee014c0fb808503460d647ba404f845600a40028047013e0e941aa83c90332021c02e8861008a002c0918ec90026016c0278ebc80b7048c0cc828d054a013e117885f01d90116125841703ae4d8c11386232299006e0cc8005013e0f24005801b0246000618d8001074a152a000c0011d7a342c5f4401b81be002c00283a5005201140af8355033207e41db809b063602645f480b3009e14bc02d80a3003604ec03f87470df2029a02dc05b1f01029e19b81971d99028e02d8f7e813700141d2802902be06641db8211038a2fa404ccfdd18de31c403f8175033e402a022c00506aa218411585450a0a45e41d88ec2800b004c0cc8005005201141d3800d0556090c0058123079e038406f8085017100160cc8045010e017404f83c901160c6c119800509f250c204bc9c114822d9c4e1407d92ea25fc4bd82c311ad01c60d2901b12f900160228029074e090c1db8c6f00e20012022c199005201b407e804501220954010800d002608340674043802600340b34029808600a420383a30a9501c61428171033e06a4804404f845614142be943a80530664014806b07fd012e4ba869713a60a0c51d40298332010c038807d09e20dd41bc804f009615a44c083bb049e123c1d9802900ae4b041e492ed02ae08bc076866b04fe048a014c19909e20dd41bc804b009e151c0068029180e18242e680cd088100a60cc8981049e0ecc24785690776004c15682ab02f619ac13f92910051012e02783db04f2309c02581930dea0ecc0c38185001a00a412481e701da09fc0a382aa80fb0664021807d0a0a149c1ed819307460ffa03ec22b0762137c4c0824e80e3010c0cc807d1c1e01c4244825280fb010c1d18e0e80e3072c1d080b480870664021867307fd01ae038927880bb04f40584049836e0d5401d403f8a46063a00dc06b00d23dc2008c013002226bc00d803f03aa012400b805d0c9a11a48db80a6807f012400b805d0c9a11a48db801b0206107c00482a7128e268c07a8971125e052410f8f208037004402e864d12e226bc20f892f0602060400b804900ba1934234805d002e0e0432691b704ee2a4400482a71326268c0c48f2d01ea) (ReplayFast.packedGroup 6 0x9cc4ea801100270ebc2b588c4801b0014337800b00121e8c008400b800600240038017000a0004009896f12fe25ec45a919d12ae25d4125824304e625f44b884a710aa0ebc494856b0f8e4ca49c4814880130014009800312f20c0c00489cf02ce090c005825913a22d9c4da400b8006004c00481670486092c4bc8001139e0014181899b13a626a41d789b509462d9c2b589d1001e1c9c1594009802625e4004894f001a274c005827113a208f44da400b802625e4004894f05c6002c002400d8012253c0098979000a008c4df846b136900260098979000a031c4e882e70012002e67989be801300040098979018e2744002899b0272008c00489d3081e13144278563135100260098979018e274400680050496008c46589d2800b055c472801302ae235c46f8003002e001c01288e704860012000c0010012004c005858512f1002e009800102ae235c0048569000625f400a801912f6006c00b858912fe01c48ce868112ea1f1c1258243004244845f08c57091e105c005816a8037000400989788033000400980190005005600080130006005400cc00712f100560008013056d00060138009003216140018007002e15a40008015003e179c014801a803f007c4e1402995fe179c3e38845138100060018019000e00242c280270bc2162405d815704860084012808f0022130c050802908b600040524029920a25a4000c1fb0001009e00480030032005c2c28157004e009446f88eb11d2090c0144027801215a40018019002e001c2c28589029202ec0098157004e27544dc89d905860114442824300421c9c04793d302520bbc00840278f4a472200cc15711ca0c0c4da8027139e2d9c4e8800f003202ec0a489d31352058c1418936804f055c47280090ad208ac006826113a6131401389bf04e22744173823d15fe0224050894f0f8e07044b24027a7e211ac371894f224a031c57f89d0803300242c280130006098c00c82588043000c121824b001215a402c800300ae4a6c0248040803f055c4ea88e90586276200dc15711cd00262e78009001a004c00180198486059a00ac01302ae237c4b98015136100262e78009136900563cb89b88013173c0ab88e5001212942e789d100320d2c00484a5002a006c2e7801302ce032c06385e1137e4fc43718765063a10a200dc01302ae235c4be897504b225fc2fa82c30dc625ec3b280cb018e17841698428802b173c0098979001212942e78015003d00262e7815711ca0024010801a802b005412c85cf13a10086001801906ae0d540ca80158b9e055c4e98089002a259408492b1042602ec00789d0803b05cc00780ba8013173c4df801d003600842618139000600641aa85cf0026055c9f8841108d6042c37186e50ee210ec1b2800907d20f8c38f866f191e30fc091807324a2059c4e9894f052a31b403b40218b9e007e0ab88e4803b173c4d4401b8026173c4bc4015813e000c00c835506ae005408a80e101ba4a6c0db801a802b08ac8f383dd022a005431f93528037092c00180e1079a314c0df401983260f6a005c01900050026004800b1c89002603d80270006090c00490cd00be01ec0c88157006a418487b8123003a06b41378e93205600b400d401d800604dc0574009a1120024830401ba54248aa004c009034e3fd40d6812b25523d3a004c009282a00bc9548f52801304ac8668f530006017c04186c522be002411d825b04ae3fd443f816f0a3e43ca001c00b0006050405580628007000c005807880070084a3280028017002c876800b220a002c010808b02ae037c00d91bb020200740708013003e00ec1d0802b002e1734012859f08a22ce40e6897f02e629dc261801080570c7401589a907da42fc0688ea080570084228803f046e00c41c085992312149c15e401f808e0d641d08f4c803b002c06f8ef48017007401e800b003a43dc1d290ad1b3a366401582430116021c047815701c208b411481211d26007c075804b078612641db934d21f10076070802b003a002c1d28243010e055c06f8121006e039403283e906b242ec74e8039077e024c0268043029d00ae06f802a8063173c4cd804f077e00c485d404f9d0e0ef474f40479e863d7c0688e668057007401a806900160e94045808f00f603840238d9b1b2e43dc8568eeb1d2614d402583c321f2013c3a3873d024a04ec0a183f107e610dc2188a7d21f643fc36f802b21fa108409a404fa1ee418437c8bef2055012e04980390a26418409f87390e7a1b3c35b875317760f7c0e890f9266e3fd2023c069006e0fa41ac90bb1d3a00e41df809300fe01340a78105008713b409940379dee39740688ede803b002c1d183a5219a428c86e80d1006d002e001946b00160d2c00e80d900e9002e00e800328d6002c08c401d808600748564043800651ac06d401d8006002e005844b003900f606f8eea80373bd400d910500770d6486a403781c23a2a00dc0030742038400d403187b6266c09380d1078643e200dd0ed216a44140688e988007000c06f8003003649d42e68003003649d40f08215126d006e08f8003008e00840069215007600dc2e091d524521bbc05b83f5076e143427a80df01c2006c04680e7006100ee010922f003900de0109215008e416487190dd0a2217048ea92290dde02dc1db84f51fe600f406f80e10036)) (q (ReplayFast.packedGroup 2 0x2c002830316ce003c45a8033000d003e0008003132e071c4cf40078946002c004800502ae000c0088855075e001c00781c7129606cc56e80f2800f002c0018009000e005c002801f12d224ec12582430ad61c9c44293890175003600580030012001c00b8005000226744eb89b7094600344e0824b0486) (q (ReplayFast.packedGroup 1 0x60058001001a000c0048017000a001c4d889bb132a092c1218273137200442538012800f002c00283030006002400b8b67000e27640e389c4800f) (ReplayFast.packedGroup 0 0xb0006002400b8005001a0004679919d0039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31524 : (runProg 6 (evenMask 217) (s31524,get4 s31524 0) p31524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4144 u14 14) u78 78),(R Z7555 u116 116),(R u1 Z3 1)⟩,⟨Z1155,Z5238,Z1155,Z1155⟩,⟨Z2035,Z6068,Z2035,Z2035⟩,⟨Z2987,(R Z6794 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z161 12),Z4330,(R (R Z7699 u28 28) u116 116),(R u12 Z161 12)⟩,⟨Z1393,(R Z5386 u56 56),Z1393,Z1393⟩,⟨(R u109 Z2315 109),(R Z6248 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3180 u64 64),(R (R Z6975 u44 44) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z512,(R (R (R Z5084 u14 14) u56 56) u78 78),(R (R Z7819 u44 44) u116 116),Z512⟩,⟨(R u29 Z1555 29),Z5574,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R Z7177 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z930,(R (R Z5148 u14 14) u78 78),Z930,Z930⟩,⟨(R Z1814 u103 103),(R Z5837 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2772,(R (R Z6604 u44 44) u104 104),Z2772,Z2772⟩,⟨Z3741,(R (R Z7335 u88 88) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4166 u14 14) u78 78),(R (R Z7591 u83 83) u116 116),(R u65 Z29 65)⟩,⟨Z1206,Z5271,Z1206,Z1206⟩,⟨Z2156,Z6101,Z2156,Z2156⟩,⟨Z3026,(R Z6826 u88 88),Z3026,Z3026⟩⟩,⟨⟨Z247,Z4418,Z7739,Z247⟩,⟨Z1454,(R Z5427 u56 56),Z1454,Z1454⟩,⟨(R u45 Z2332 45),(R (R Z6292 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3255,(R (R Z7033 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5100 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5659 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R (R Z6508 u28 28) u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3594,(R (R Z7227 u28 28) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z995,(R (R Z5164 u14 14) u78 78),Z995,Z995⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨Z2801,(R (R Z6632 u44 44) u116 116),Z2801,Z2801⟩,⟨Z3800,(R (R Z7369 u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4186 u14 14) u78 78),(R (R (R Z7637 u28 28) u88 88) u116 116),(R u65 Z62 65)⟩,⟨(R Z1328 u28 28),Z5302,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2218,(R Z6146 u116 116),Z2218,Z2218⟩,⟨Z3046,(R Z6858 u104 104),Z3046,Z3046⟩⟩,⟨⟨Z320,(R Z4647 u103 103),(R (R Z7769 u44 44) u104 104),Z320⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),(R (R Z6402 u83 83) u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3341,(R Z7088 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z724,(R (R Z5116 u14 14) u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5725 u103 103) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6538 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,(R Z7251 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1940,Z5996,Z1940,Z1940⟩,⟨(R Z2838 u103 103),(R Z6666 u116 116),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3864,(R Z7492 u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4254,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u1 Z99 1)⟩,⟨Z1353,Z5349,Z1353,Z1353⟩,⟨Z2276,Z6196,Z2276,Z2276⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z6906 u28 28),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5067 u14 14) u78 78),(R (R Z7793 u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1500,(R Z5538 u56 56),Z1500,Z1500⟩,⟨(R u80 Z2468 80),(R Z6434 u83 83),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3460,(R Z7137 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5132 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5794 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2714 113),(R Z6572 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3703,(R (R Z7291 u64 64) u128 128),Z3703,Z3703⟩⟩,⟨⟨Z1112,Z5198,Z1112,Z1112⟩,⟨(R Z1976 u104 104),Z6030,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,(R (R Z6712 u64 64) u128 128),Z2946,Z2946⟩,⟨(R (R Z4123 u14 14) u78 78),(R (R Z7516 u28 28) u116 116),(R (R Z4123 u14 14) u78 78),(R (R Z4123 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4150 u14 14) u78 78),(R (R Z7568 u83 83) u88 88),(R u1 Z12 1)⟩,⟨Z1172,Z5245,Z1172,Z1172⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6076 u44 44),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R Z2995 u106 106),Z6803,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4354 u56 56),(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),(R u72 Z179 72)⟩,⟨Z1409,(R (R Z5399 u56 56) u106 106),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6258,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3202,Z7004,Z3202,Z3202⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5088 u14 14) u78 78),(R (R (R Z7829 u44 44) u64 64) u128 128),(R u12 Z518 12)⟩,⟨(R u29 Z1565 29),Z5587,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R Z6476 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3545,(R Z7181 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z934,(R (R Z5152 u14 14) u78 78),Z934,Z934⟩,⟨Z1819,(R Z5852 u106 106),Z1819,Z1819⟩,⟨Z2776,(R Z6612 u104 104),Z2776,Z2776⟩,⟨Z3760,(R Z7343 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4170 u14 14) u78 78),(R (R (R Z7606 u83 83) u104 104) u116 116),(R u65 Z34 65)⟩,⟨Z1254,Z5283,Z1254,Z1254⟩,⟨(R Z2160 u44 44),(R Z6120 u83 83),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3031,(R (R Z6831 u28 28) u104 104),Z3031,Z3031⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4462,(R Z7744 u104 104),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1463 u76 76),Z5437,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2357 109),(R Z6356 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3261 u128 128),(R Z7042 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z564,(R (R Z5104 u14 14) u78 78),Z564,Z564⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5680 u103 103) u106 106),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2556 113),(R Z6516 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,(R (R Z7232 u88 88) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z1002,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103),Z1002,Z1002⟩,⟨(R (R Z1867 u104 104) u116 116),Z5968,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2810 u56 56),(R Z6640 u44 44),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3816,(R (R Z7377 u44 44) u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4194,(R (R Z7644 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1335,(R Z5309 u56 56),Z1335,Z1335⟩,⟨Z2224,Z6156,Z2224,Z2224⟩,⟨Z3050,(R Z6865 u44 44),Z3050,Z3050⟩⟩,⟨⟨(R Z325 u8 8),(R Z4709 u56 56),(R Z7773 u104 104),(R Z325 u8 8)⟩,⟨(R u93 Z1488 93),(R (R Z5490 u56 56) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6410 u83 83),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,Z7093,Z3357,Z3357⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5120 u14 14) u78 78) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6544 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3656,(R Z7259 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5184 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,(R Z6002 u44 44),Z1948,Z1948⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z6674,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨Z3874,(R Z7497 u83 83),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4266,(R (R Z7670 u44 44) u88 88),(R u1 Z103 1)⟩,⟨Z1357,(R Z5355 u103 103),Z1357,Z1357⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6202 u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R Z3104 u116 116) u128 128),(R Z6921 u28 28),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5071 u14 14) u78 78),(R (R Z7799 u44 44) u104 104),(R u65 Z441 65)⟩,⟨(R u29 Z1505 29),(R Z5551 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R Z6442 u83 83),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3465,(R (R Z7146 u104 104) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z883,(R (R Z5136 u14 14) u78 78),Z883,Z883⟩,⟨Z1782,(R Z5812 u56 56),Z1782,Z1782⟩,⟨Z2734,(R Z6580 u116 116),Z2734,Z2734⟩,⟨Z3713,Z7311,Z3713,Z3713⟩⟩,⟨⟨Z1128,Z5207,Z1128,Z1128⟩,⟨Z1984,Z6038,Z1984,Z1984⟩,⟨Z2959,Z6748,Z2959,Z2959⟩,⟨(R (R Z4130 u14 14) u78 78),(R Z7532 u44 44),(R (R Z4130 u14 14) u78 78),(R (R Z4130 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4155 u14 14) u78 78),(R (R (R Z7572 u83 83) u88 88) u116 116),(R u65 Z21 65)⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z5250 u103 103),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u45 Z2084 45),Z6084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R (R Z6811 u44 44) u83 83),Z2999,Z2999⟩⟩,⟨⟨(R Z191 u76 76),Z4370,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1440,(R Z5404 u56 56),Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z6270 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u128 128),(R Z7013 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z550,(R (R Z5092 u14 14) u78 78),(R (R (R Z7839 u64 64) u116 116) u128 128),Z550⟩,⟨(R u29 Z1569 29),Z5606,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),(R Z6484 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3568,(R Z7203 u88 88),Z3568,Z3568⟩⟩,⟨⟨Z958,(R (R Z5156 u14 14) u78 78),Z958,Z958⟩,⟨Z1825,(R Z5864 u56 56),Z1825,Z1825⟩,⟨Z2780,(R Z6620 u104 104),Z2780,Z2780⟩,⟨Z3765,(R Z7351 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4175 u14 14) u56 56) u78 78),(R (R Z7616 u44 44) u83 83),(R u1 Z38 1)⟩,⟨(R u93 Z1287 93),(R Z5289 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨Z3035,(R Z6841 u44 44),Z3035,Z3035⟩⟩,⟨⟨(R u72 Z286 72),Z4532,(R Z7750 u44 44),(R u72 Z286 72)⟩,⟨(R u29 Z1469 29),(R Z5456 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z6374 u44 44),Z2382,Z2382⟩,⟨Z3319,(R Z7056 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R Z5108 u14 14) u78 78) u106 106),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5691 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6526 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R (R Z7240 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R (R (R Z5172 u14 14) u78 78) u106 106),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u109 Z1905 109),(R Z5982 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2820,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2820,Z2820⟩,⟨Z3830,(R (R (R Z7387 u64 64) u116 116) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4212,(R (R Z7652 u88 88) u104 104),(R u65 Z70 65)⟩,⟨Z1343,Z5318,Z1343,Z1343⟩,⟨Z2233,(R Z6182 u83 83),Z2233,Z2233⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6875,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5059 u14 14) u78 78),(R Z7778 u44 44),(R u72 Z332 72)⟩,⟨(R u93 Z1492 93),Z5507,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),(R (R Z6418 u83 83) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3382,(R (R (R Z7106 u64 64) u83 83) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5124 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1735,(R Z5754 u106 106),Z1735,Z1735⟩,⟨(R Z2651 u56 56),Z6552,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3680,(R Z7269 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z1095,(R (R (R Z5188 u14 14) u56 56) u78 78),Z1095,Z1095⟩,⟨Z1967,Z6010,Z1967,Z1967⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3879,(R (R Z7501 u28 28) u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4302,(R (R (R (R Z7677 u64 64) u88 88) u116 116) u128 128),(R u65 Z118 65)⟩,⟨Z1375,Z5363,Z1375,Z1375⟩,⟨(R u45 Z2298 45),Z6214,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6950,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5075 u14 14) u78 78),(R (R Z7804 u104 104) u116 116),(R u12 Z462 12)⟩,⟨(R u93 Z1528 93),Z5557,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z6452 u28 28) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R Z7155 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z920,(R (R (R Z5140 u14 14) u78 78) u103 103),Z920,Z920⟩,⟨Z1789,(R (R (R Z5819 u56 56) u103 103) u106 106),Z1789,Z1789⟩,⟨(R Z2757 u56 56),Z6588,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3719,(R (R Z7320 u83 83) u88 88),Z3719,Z3719⟩⟩,⟨⟨(R Z1143 u88 88),Z5223,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1995,(R Z6052 u83 83),Z1995,Z1995⟩,⟨Z2965,(R Z6753 u28 28),Z2965,Z2965⟩,⟨(R (R Z4135 u14 14) u78 78),Z7537,(R (R Z4135 u14 14) u78 78),(R (R Z4135 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R (R Z7580 u28 28) u83 83) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5256,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u109 Z2128 109),Z6092,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3009,(R (R (R Z6817 u64 64) u83 83) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z227 65),(R Z4390 u103 103),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1446,Z5415,Z1446,Z1446⟩,⟨(R u109 Z2328 109),Z6286,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7021 u44 44) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z556,(R (R Z5096 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1583 93),(R Z5631 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),(R Z6494 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R (R Z7214 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z989,(R (R Z5160 u14 14) u78 78),Z989,Z989⟩,⟨Z1834,Z5899,Z1834,Z1834⟩,⟨Z2784,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2784,Z2784⟩,⟨Z3793,(R Z7356 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4180 u14 14) u78 78),(R (R (R Z7629 u64 64) u83 83) u128 128),(R u1 Z42 1)⟩,⟨Z1304,Z5298,Z1304,Z1304⟩,⟨(R Z2210 u44 44),(R Z6138 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3042,(R Z6849 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z300,(R Z4590 u103 103),(R Z7757 u116 116),Z300⟩,⟨(R u29 Z1475 29),(R Z5473 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),Z6386,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R Z7082 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5112 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5699,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2586 49),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z1040 u83 83) u88 88) u116 116),(R (R (R Z5176 u14 14) u78 78) u106 106),(R (R (R Z1040 u83 83) u88 88) u116 116),(R (R (R Z1040 u83 83) u88 88) u116 116)⟩,⟨Z1930,Z5990,Z1930,Z1930⟩,⟨(R Z2834 u103 103),(R Z6658 u116 116),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3854,(R (R Z7397 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4232,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u1 Z89 1)⟩,⟨Z1348,Z5331,Z1348,Z1348⟩,⟨Z2238,(R Z6187 u88 88),Z2238,Z2238⟩,⟨Z3081,Z6887,Z3081,Z3081⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5063 u14 14) u78 78),(R Z7784 u116 116),(R Z352 u103 103)⟩,⟨(R u93 Z1496 93),Z5526,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6426 u83 83) u116 116),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3433,(R Z7116 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5128 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1757,(R Z5775 u56 56),Z1757,Z1757⟩,⟨(R u49 Z2682 49),Z6564,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3690,(R (R (R Z7277 u44 44) u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨Z1107,(R (R Z5192 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1972 u104 104),Z6020,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2928 113),Z6702,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3883,(R (R Z7506 u88 88) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4316,(R (R Z7690 u28 28) u44 44),(R Z139 u83 83)⟩,⟨(R Z1384 u28 28),(R Z5375 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2310 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6959 u83 83) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z5080 u14 14) u78 78) u103 103),(R (R (R Z7811 u64 64) u104 104) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1535 93),(R Z5565 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6460 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R (R Z7169 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z925,(R (R (R Z5144 u14 14) u56 56) u78 78),Z925,Z925⟩,⟨Z1801,(R (R Z5824 u56 56) u103 103),Z1801,Z1801⟩,⟨Z2768,(R (R Z6598 u64 64) u128 128),Z2768,Z2768⟩,⟨Z3735,(R Z7330 u83 83),Z3735,Z3735⟩⟩,⟨⟨Z1148,Z5232,Z1148,Z1148⟩,⟨Z2001,(R Z6060 u28 28),Z2001,Z2001⟩,⟨Z2976,(R Z6758 u116 116),Z2976,Z2976⟩,⟨(R (R Z4140 u14 14) u78 78),(R Z7547 u44 44),(R (R Z4140 u14 14) u78 78),(R (R Z4140 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4146 u14 14) u78 78),(R (R (R Z7556 u64 64) u116 116) u128 128),(R u1 Z4 1)⟩,⟨Z1158,(R Z5239 u103 103),Z1158,Z1158⟩,⟨Z2041,(R Z6070 u104 104),Z2041,Z2041⟩,⟨Z2990,(R Z6795 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R Z164 u8 8),Z4334,(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z164 u8 8)⟩,⟨Z1396,Z5389,Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R Z6251 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5085 u14 14) u78 78),(R (R Z7821 u44 44) u116 116),(R u12 Z513 12)⟩,⟨(R u29 Z1556 29),(R Z5583 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3531,Z7178,Z3531,Z3531⟩⟩,⟨⟨Z931,(R (R (R Z5149 u14 14) u78 78) u103 103),Z931,Z931⟩,⟨Z1815,(R Z5846 u106 106),Z1815,Z1815⟩,⟨Z2773,(R (R Z6606 u104 104) u116 116),Z2773,Z2773⟩,⟨Z3756,(R (R Z7336 u44 44) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4167 u14 14) u78 78),(R (R Z7598 u44 44) u83 83),(R u65 Z30 65)⟩,⟨Z1212,(R Z5277 u103 103),Z1212,Z1212⟩,⟨(R Z2157 u44 44),Z6106,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3028,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4422,(R (R Z7740 u64 64) u128 128),(R (R Z269 u8 8) u14 14)⟩,⟨Z1457,Z5430,Z1457,Z1457⟩,⟨(R u45 Z2334 45),(R Z6350 u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3258 u128 128),Z7037,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5101 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1594 93),Z5666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R (R Z6510 u28 28) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,(R Z7229 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z996,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z996,Z996⟩,⟨Z1853,Z5956,Z1853,Z1853⟩,⟨Z2803,(R Z6634 u44 44),Z2803,Z2803⟩,⟨Z3806,(R (R Z7370 u44 44) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4187 u14 14) u78 78),(R (R Z7641 u28 28) u88 88),(R u65 Z63 65)⟩,⟨(R Z1329 u28 28),(R Z5303 u56 56),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2219,(R Z6148 u116 116),Z2219,Z2219⟩,⟨Z3047,(R Z6859 u104 104),Z3047,Z3047⟩⟩,⟨⟨(R Z321 u8 8),(R Z4662 u106 106),(R (R Z7770 u104 104) u116 116),(R Z321 u8 8)⟩,⟨(R u93 Z1485 93),(R Z5483 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),(R (R Z6404 u83 83) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3351,(R Z7089 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5117 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5726 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6540 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3645,(R (R Z7256 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1943,(R Z5998 u104 104),Z1943,Z1943⟩,⟨(R Z2839 u103 103),(R Z6668 u116 116),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3866,(R (R Z7494 u44 44) u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4256,(R (R (R Z7667 u44 44) u88 88) u116 116),(R u1 Z100 1)⟩,⟨Z1354,Z5350,Z1354,Z1354⟩,⟨Z2285,Z6197,Z2285,Z2285⟩,⟨(R (R Z3100 u116 116) u128 128),Z6907,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5068 u14 14) u78 78),(R (R Z7795 u64 64) u128 128),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1501 29),Z5541,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),(R Z6436 u83 83),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3462,(R Z7138 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5133 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5795 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2719 113),(R Z6573 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3707,(R Z7307 u83 83),Z3707,Z3707⟩⟩,⟨⟨Z1114,(R Z5201 u106 106),Z1114,Z1114⟩,⟨Z1978,Z6032,Z1978,Z1978⟩,⟨Z2947,(R Z6719 u88 88),Z2947,Z2947⟩,⟨(R (R Z4124 u14 14) u78 78),Z7522,(R (R Z4124 u14 14) u78 78),(R (R Z4124 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4151 u14 14) u78 78),(R (R Z7569 u83 83) u88 88),(R u1 Z18 1)⟩,⟨Z1174,Z5247,Z1174,Z1174⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6078 u116 116),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2996 u106 106),(R (R Z6805 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u72 Z180 72),Z4358,(R (R (R Z7712 u28 28) u44 44) u116 116),(R u72 Z180 72)⟩,⟨(R Z1410 u83 83),(R Z5400 u106 106),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2320 109),Z6260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),(R (R Z7008 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5089 u14 14) u78 78),(R (R (R Z7831 u44 44) u64 64) u128 128),(R u12 Z519 12)⟩,⟨(R u29 Z1566 29),(R Z5600 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),(R Z6478 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,(R Z7182 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z941,(R (R (R Z5153 u14 14) u56 56) u78 78),Z941,Z941⟩,⟨Z1821,Z5854,Z1821,Z1821⟩,⟨Z2777,(R Z6614 u104 104),Z2777,Z2777⟩,⟨Z3762,(R Z7344 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4171 u14 14) u78 78),(R (R (R (R Z7611 u64 64) u83 83) u104 104) u128 128),Z35⟩,⟨(R u29 Z1255 29),Z5284,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2162 u44 44),(R Z6122 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3032,(R (R Z6832 u28 28) u44 44),Z3032,Z3032⟩⟩,⟨⟨(R u72 Z276 72),Z4472,(R Z7746 u104 104),(R u72 Z276 72)⟩,⟨(R Z1464 u76 76),Z5441,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2358 109),Z6362,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,Z7050,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5105 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5681 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6518 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3616,(R Z7234 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z1005,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1005,Z1005⟩,⟨(R (R Z1869 u104 104) u116 116),Z5974,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2815,(R Z6644 u44 44),Z2815,Z2815⟩,⟨Z3820,(R Z7380 u44 44),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4198,(R (R Z7645 u44 44) u88 88),(R u65 Z67 65)⟩,⟨Z1337,Z5312,Z1337,Z1337⟩,⟨Z2225,Z6164,Z2225,Z2225⟩,⟨Z3051,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z328 72),Z4722,(R Z7774 u104 104),(R u72 Z328 72)⟩,⟨(R u93 Z1489 93),Z5496,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z6412 u83 83),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R (R Z7094 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z750,(R (R Z5121 u14 14) u78 78),Z750,Z750⟩,⟨Z1712,Z5742,Z1712,Z1712⟩,⟨(R (R Z2626 u83 83) u116 116),(R Z6546 u116 116),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,⟨Z3672,Z7262,Z3672,Z3672⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,(R Z6004 u44 44),Z1956,Z1956⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6676,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨Z3875,(R Z7498 u83 83),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4276,(R (R Z7671 u44 44) u88 88),(R u1 Z104 1)⟩,⟨Z1358,(R Z5356 u106 106),Z1358,Z1358⟩,⟨(R Z2293 u76 76),(R Z6209 u116 116),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3105,(R (R Z6931 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5072 u14 14) u78 78),(R (R Z7801 u44 44) u104 104),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R Z5552 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z6444 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z894,(R (R Z5137 u14 14) u78 78),Z894,Z894⟩,⟨Z1783,(R Z5813 u56 56),Z1783,Z1783⟩,⟨Z2743,Z6582,Z2743,Z2743⟩,⟨Z3715,(R Z7314 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z1139,Z5208,Z1139,Z1139⟩,⟨Z1986,Z6040,Z1986,Z1986⟩,⟨Z2961,Z6750,Z2961,Z2961⟩,⟨(R (R Z4131 u14 14) u78 78),(R Z7533 u116 116),(R (R Z4131 u14 14) u78 78),(R (R Z4131 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4156 u14 14) u78 78),(R (R Z7575 u83 83) u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z5251 u106 106),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2107,Z6086,Z2107,Z2107⟩,⟨Z3004,(R (R Z6812 u83 83) u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z195 1),Z4374,(R (R Z7720 u28 28) u116 116),(R u1 Z195 1)⟩,⟨Z1441,(R Z5412 u56 56),Z1441,Z1441⟩,⟨(R u109 Z2324 109),Z6274,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z551,(R (R Z5093 u14 14) u78 78),(R (R (R Z7842 u64 64) u116 116) u128 128),Z551⟩,⟨(R u93 Z1580 93),(R Z5617 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z6486 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3569,(R Z7204 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z959,(R (R (R Z5157 u14 14) u78 78) u103 103),Z959,Z959⟩,⟨Z1828,Z5867,Z1828,Z1828⟩,⟨Z2781,(R Z6622 u104 104),Z2781,Z2781⟩,⟨Z3767,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4176 u14 14) u56 56) u78 78),(R (R (R (R Z7617 u44 44) u64 64) u83 83) u128 128),(R u1 Z39 1)⟩,⟨(R u93 Z1292 93),(R Z5290 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,Z6132,Z2205,Z2205⟩,⟨Z3037,Z6843,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z289 72),Z4556,(R Z7751 u44 44),(R u72 Z289 72)⟩,⟨(R u29 Z1471 29),Z5459,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),(R Z6378 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R Z7057 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5109 u14 14) u78 78),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5693,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6528 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,(R (R Z7241 u28 28) u44 44),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z1037 u83 83) u88 88) u116 116),(R (R (R Z5173 u14 14) u78 78) u106 106),(R (R (R Z1037 u83 83) u88 88) u116 116),(R (R (R Z1037 u83 83) u88 88) u116 116)⟩,⟨(R u109 Z1906 109),(R Z5984 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2822,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2822,Z2822⟩,⟨Z3843,(R (R Z7391 u64 64) u128 128),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4220,(R (R Z7653 u44 44) u88 88),(R u65 Z71 65)⟩,⟨Z1344,(R Z5323 u56 56),Z1344,Z1344⟩,⟨Z2235,(R Z6184 u83 83),Z2235,Z2235⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R Z6877 u64 64) u128 128),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5060 u14 14) u78 78),(R Z7780 u44 44),(R u72 Z334 72)⟩,⟨(R u93 Z1493 93),Z5512,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R Z6420 u83 83) u104 104),Z2435,Z2435⟩,⟨Z3384,(R (R Z7107 u28 28) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z776,(R (R Z5125 u14 14) u78 78),Z776,Z776⟩,⟨Z1736,(R Z5757 u56 56),Z1736,Z1736⟩,⟨Z2652,Z6554,Z2652,Z2652⟩,⟨Z3682,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3682,Z3682⟩⟩,⟨⟨Z1096,(R (R (R Z5189 u14 14) u56 56) u78 78),Z1096,Z1096⟩,⟨Z1968,Z6012,Z1968,Z1968⟩,⟨(R u49 Z2907 49),Z6694,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3880,(R Z7502 u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4306,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u65 Z125 65)⟩,⟨Z1380,Z5370,Z1380,Z1380⟩,⟨(R u45 Z2300 45),Z6216,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6952 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z5077 u14 14) u78 78),(R (R Z7805 u104 104) u116 116),(R u12 Z473 12)⟩,⟨(R u93 Z1530 93),Z5558,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z6454 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R Z7156 u44 44),Z3493,Z3493⟩⟩,⟨⟨Z921,(R (R (R Z5141 u14 14) u78 78) u106 106),Z921,Z921⟩,⟨Z1791,(R (R Z5820 u103 103) u106 106),Z1791,Z1791⟩,⟨Z2762,Z6592,Z2762,Z2762⟩,⟨Z3722,(R (R Z7321 u28 28) u83 83),Z3722,Z3722⟩⟩,⟨⟨(R Z1144 u88 88),Z5226,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,(R Z6054 u88 88),Z1996,Z1996⟩,⟨Z2968,Z6754,Z2968,Z2968⟩,⟨(R (R Z4136 u14 14) u78 78),(R (R Z7538 u64 64) u128 128),(R (R Z4136 u14 14) u78 78),(R (R Z4136 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4162 u14 14) u78 78) u106 106),(R (R (R Z7582 u28 28) u83 83) u116 116),(R u65 Z26 65)⟩,⟨(R Z1200 u83 83),Z5257,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R Z2133 u106 106),Z6094,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3011,(R (R Z6818 u28 28) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z232 65),(R Z4392 u103 103),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1448,Z5422,Z1448,Z1448⟩,⟨Z2329,Z6288,Z2329,Z2329⟩,⟨(R Z3235 u64 64),(R Z7022 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z557,(R (R Z5097 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1590 93),(R Z5636 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z6496 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R (R Z7215 u83 83) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z990,(R (R (R Z5161 u14 14) u56 56) u78 78),Z990,Z990⟩,⟨Z1837,(R Z5907 u88 88),Z1837,Z1837⟩,⟨Z2785,(R (R (R Z6627 u64 64) u104 104) u128 128),Z2785,Z2785⟩,⟨Z3794,(R (R Z7361 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4182 u14 14) u78 78),(R (R Z7633 u28 28) u88 88),(R u1 Z43 1)⟩,⟨Z1307,(R Z5299 u56 56),Z1307,Z1307⟩,⟨(R Z2211 u44 44),(R Z6140 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3043,Z6851,Z3043,Z3043⟩⟩,⟨⟨Z314,(R Z4596 u106 106),(R (R (R Z7758 u64 64) u116 116) u128 128),Z314⟩,⟨(R u29 Z1476 29),(R Z5477 u56 56),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2393 45),Z6394,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3333,(R Z7083 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5113 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5701,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6533,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,Z7248,Z3639,Z3639⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R (R Z5177 u14 14) u78 78) u106 106),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1931,Z5992,Z1931,Z1931⟩,⟨Z2835,(R Z6660 u116 116),Z2835,Z2835⟩,⟨Z3857,(R (R Z7489 u83 83) u88 88),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4242,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u1 Z90 1)⟩,⟨Z1349,(R Z5332 u103 103),Z1349,Z1349⟩,⟨Z2241,(R Z6189 u28 28),Z2241,Z2241⟩,⟨Z3082,(R Z6894 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5064 u14 14) u78 78),(R Z7785 u116 116),(R u72 Z380 72)⟩,⟨(R u93 Z1497 93),(R Z5528 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6428 u83 83) u116 116),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3434,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5129 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1759 u106 106),(R (R Z5789 u103 103) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2705,(R (R Z6566 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3691,(R Z7278 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z1108,Z5193,Z1108,Z1108⟩,⟨(R Z1973 u104 104),Z6024,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3885,(R Z7509 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4318,(R (R Z7691 u28 28) u116 116),Z141⟩,⟨(R Z1385 u28 28),Z5376,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),(R Z6242 u83 83),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6971 u28 28) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z5081 u14 14) u78 78) u106 106),(R (R (R Z7814 u64 64) u104 104) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1552 u78 78),(R (R Z5568 u56 56) u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z7174,Z3500,Z3500⟩⟩,⟨⟨Z926,(R (R Z5145 u14 14) u78 78),Z926,Z926⟩,⟨Z1811,(R Z5826 u103 103),Z1811,Z1811⟩,⟨Z2769,(R (R Z6599 u64 64) u128 128),Z2769,Z2769⟩,⟨Z3737,(R (R (R Z7331 u64 64) u83 83) u128 128),Z3737,Z3737⟩⟩,⟨⟨Z1149,Z5234,Z1149,Z1149⟩,⟨Z2003,Z6062,Z2003,Z2003⟩,⟨Z2979,Z6762,Z2979,Z2979⟩,⟨(R (R Z4141 u14 14) u78 78),(R Z7548 u44 44),(R (R Z4141 u14 14) u78 78),(R (R Z4141 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4147 u14 14) u78 78),(R (R Z7565 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z1160,(R Z5240 u106 106),Z1160,Z1160⟩,⟨(R Z2052 u8 8),(R Z6072 u104 104),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2993 u106 106),(R Z6799 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u72 Z173 72),Z4336,(R (R (R Z7705 u28 28) u44 44) u104 104),(R u72 Z173 72)⟩,⟨(R Z1407 u83 83),(R (R Z5393 u56 56) u103 103),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2317 109),Z6254,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3182 u64 64),(R Z6994 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z5086 u14 14) u78 78),(R (R (R (R Z7822 u44 44) u64 64) u116 116) u128 128),(R u12 Z516 12)⟩,⟨(R u29 Z1557 29),Z5585,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R (R Z6472 u88 88) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,Z7179,Z3540,Z3540⟩⟩,⟨⟨Z932,(R (R (R Z5150 u14 14) u78 78) u106 106),Z932,Z932⟩,⟨(R Z1817 u103 103),(R (R Z5849 u56 56) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2774,(R (R Z6608 u104 104) u116 116),Z2774,Z2774⟩,⟨Z3758,(R Z7341 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4168 u14 14) u78 78),(R (R Z7599 u83 83) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5279,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2158 u44 44),Z6114,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3029,(R Z6829 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R Z270 u8 8),(R Z4442 u106 106),(R (R Z7741 u44 44) u104 104),(R Z270 u8 8)⟩,⟨(R Z1460 u76 76),Z5432,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2335 45),(R Z6352 u83 83),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3259 u128 128),Z7039,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5102 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1595 93),(R Z5672 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),(R (R Z6512 u28 28) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,(R (R Z7230 u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z999,(R (R (R Z5166 u14 14) u78 78) u103 103),Z999,Z999⟩,⟨Z1859,Z5960,Z1859,Z1859⟩,⟨Z2804,(R Z6636 u44 44),Z2804,Z2804⟩,⟨Z3811,(R (R Z7371 u104 104) u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4188 u14 14) u78 78),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u65 Z64 65)⟩,⟨(R Z1330 u28 28),Z5306,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2220,Z6150,Z2220,Z2220⟩,⟨Z3048,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R Z322 u8 8),(R Z4666 u106 106),(R Z7771 u104 104),(R Z322 u8 8)⟩,⟨(R u93 Z1486 93),(R (R Z5484 u56 56) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R (R Z6406 u28 28) u83 83),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,Z7090,Z3352,Z3352⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5118 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5729 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6541 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,(R Z7257 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,(R Z6000 u104 104),Z1945,Z1945⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z6670 u64 64) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩,⟨Z3868,(R (R Z7495 u83 83) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4258,(R (R Z7668 u44 44) u88 88),(R u1 Z101 1)⟩,⟨Z1355,Z5353,Z1355,Z1355⟩,⟨(R (R Z2290 u76 76) u106 106),Z6198,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3101 u128 128),(R Z6909 u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z406,(R (R (R Z5069 u14 14) u56 56) u78 78),(R (R (R Z7797 u44 44) u104 104) u116 116),Z406⟩,⟨(R u29 Z1502 29),Z5542,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6438 u83 83),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3463,(R (R Z7144 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5134 u14 14) u56 56) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5796 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R Z6574 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3708,(R Z7308 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z1120,Z5202,Z1120,Z1120⟩,⟨Z1981,Z6034,Z1981,Z1981⟩,⟨Z2953,(R Z6724 u44 44),Z2953,Z2953⟩,⟨(R (R Z4126 u14 14) u78 78),(R Z7524 u44 44),(R (R Z4126 u14 14) u78 78),(R (R Z4126 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4152 u14 14) u78 78),(R (R (R Z7570 u83 83) u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z1190,Z5248,Z1190,Z1190⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6080 u116 116),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2997 u106 106),(R (R Z6806 u83 83) u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z183,Z4362,(R (R Z7715 u28 28) u44 44),Z183⟩,⟨(R Z1411 u83 83),(R Z5401 u106 106),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2321 109),(R Z6262 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u128 128),(R (R Z7009 u44 44) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5090 u14 14) u78 78),(R (R (R Z7832 u44 44) u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u29 Z1567 29),Z5602,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R Z6480 u88 88),Z2522,Z2522⟩,⟨Z3563,(R (R Z7187 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z944,(R (R Z5154 u14 14) u78 78),Z944,Z944⟩,⟨Z1822,Z5856,Z1822,Z1822⟩,⟨Z2778,(R Z6616 u104 104),Z2778,Z2778⟩,⟨Z3763,(R (R Z7345 u28 28) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4172 u14 14) u78 78),(R (R (R Z7612 u44 44) u83 83) u116 116),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),(R Z5286 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z6124 u88 88),Z2189,Z2189⟩,⟨Z3033,(R (R Z6833 u28 28) u116 116),Z3033,Z3033⟩⟩,⟨⟨(R u72 Z277 72),Z4520,(R (R (R Z7747 u64 64) u104 104) u128 128),(R u72 Z277 72)⟩,⟨(R Z1465 u76 76),(R Z5446 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2363 109),Z6366,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,(R (R Z7052 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5106 u14 14) u78 78),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5685 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6520 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3617,(R Z7238 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z1008,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1008,Z1008⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5978 u83 83),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2817,(R Z6648 u44 44),Z2817,Z2817⟩,⟨Z3821,(R (R (R Z7382 u44 44) u64 64) u128 128),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4199,(R (R Z7646 u88 88) u116 116),(R u65 Z68 65)⟩,⟨Z1341,Z5313,Z1341,Z1341⟩,⟨Z2229,(R (R Z6166 u64 64) u128 128),Z2229,Z2229⟩,⟨Z3052,(R Z6869 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5057 u14 14) u78 78),(R (R (R Z7775 u64 64) u104 104) u128 128),(R u72 Z329 72)⟩,⟨(R u93 Z1490 93),(R Z5503 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z6414 u83 83),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3373,(R (R Z7095 u83 83) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5122 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1723,Z5751,Z1723,Z1723⟩,⟨(R Z2649 u56 56),(R Z6548 u116 116),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3674,(R (R Z7264 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,(R Z6006 u116 116),Z1957,Z1957⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),Z6680,(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩,⟨Z3876,(R Z7499 u83 83),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4282 u103 103),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u65 Z115 65)⟩,⟨Z1359,Z5357,Z1359,Z1359⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6210 u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6946 u83 83),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z455,(R (R Z5073 u14 14) u78 78),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),Z455⟩,⟨(R u29 Z1509 29),(R Z5555 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),(R (R (R Z6448 u64 64) u83 83) u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3488,(R (R Z7152 u44 44) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z906,(R (R Z5138 u14 14) u78 78),Z906,Z906⟩,⟨Z1787,Z5816,Z1787,Z1787⟩,⟨Z2752,Z6584,Z2752,Z2752⟩,⟨Z3716,Z7318,Z3716,Z3716⟩⟩,⟨⟨Z1140,Z5210,Z1140,Z1140⟩,⟨Z1987,Z6046,Z1987,Z1987⟩,⟨Z2962,(R Z6751 u83 83),Z2962,Z2962⟩,⟨(R (R Z4132 u14 14) u78 78),Z7534,(R (R Z4132 u14 14) u78 78),(R (R Z4132 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R (R Z7576 u83 83) u88 88),(R u65 Z23 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5254 u56 56),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u109 Z2121 109),Z6088,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3005,(R Z6813 u83 83),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z221 65),Z4380,(R (R Z7721 u28 28) u116 116),(R u65 Z221 65)⟩,⟨Z1443,(R Z5413 u56 56),Z1443,Z1443⟩,⟨(R u109 Z2325 109),Z6278,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R (R Z7016 u44 44) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z554,(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R Z7848 u64 64) u128 128),Z554⟩,⟨(R u93 Z1581 93),Z5619,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z6488 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,Z7206,Z3572,Z3572⟩⟩,⟨⟨Z960,(R (R (R Z5158 u14 14) u78 78) u106 106),Z960,Z960⟩,⟨Z1830,(R Z5870 u56 56),Z1830,Z1830⟩,⟨Z2782,(R Z6624 u104 104),Z2782,Z2782⟩,⟨Z3771,Z7353,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4178 u14 14) u78 78),(R (R Z7618 u83 83) u116 116),(R u1 Z40 1)⟩,⟨(R u93 Z1293 93),(R Z5291 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2206,Z6134,Z2206,Z2206⟩,⟨Z3038,(R (R Z6847 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z292,(R Z4558 u103 103),(R (R (R Z7753 u44 44) u64 64) u128 128),Z292⟩,⟨(R u29 Z1472 29),Z5464,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2384 45),(R Z6380 u116 116),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3327,Z7059,Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z5110 u14 14) u78 78),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1638 80),(R Z5694 u56 56),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2578 49),(R (R (R Z6530 u28 28) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R (R Z7242 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z1038 u83 83) u88 88) u116 116),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u106 106),(R (R (R Z1038 u83 83) u88 88) u116 116),(R (R (R Z1038 u83 83) u88 88) u116 116)⟩,⟨(R Z1920 u103 103),(R Z5988 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,(R Z6654 u116 116),Z2828,Z2828⟩,⟨Z3847,(R (R Z7394 u64 64) u128 128),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z87,(R Z4224 u103 103),(R (R Z7654 u88 88) u116 116),Z87⟩,⟨Z1346,Z5329,Z1346,Z1346⟩,⟨Z2236,(R Z6185 u88 88),Z2236,Z2236⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z6882 u64 64) u128 128),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z340,(R (R Z5061 u14 14) u78 78),(R (R (R Z7781 u44 44) u64 64) u128 128),Z340⟩,⟨(R u93 Z1494 93),Z5523,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6422 u44 44) u83 83),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3385,(R (R Z7111 u44 44) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5126 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1750,Z5759,Z1750,Z1750⟩,⟨(R Z2653 u56 56),Z6556,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3684,(R (R Z7272 u44 44) u116 116),Z3684,Z3684⟩⟩,⟨⟨Z1101,(R (R Z5190 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1969,Z6014,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3881,(R Z7503 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4310,(R Z7688 u28 28),(R u65 Z127 65)⟩,⟨(R Z1381 u28 28),Z5373,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2301 45),Z6220,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6953 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5078 u14 14) u78 78),(R (R Z7806 u104 104) u116 116),(R u12 Z475 12)⟩,⟨(R u93 Z1531 93),(R Z5560 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6456 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z923,(R (R Z5142 u14 14) u78 78),Z923,Z923⟩,⟨Z1799,(R (R Z5822 u103 103) u106 106),Z1799,Z1799⟩,⟨Z2763,Z6594,Z2763,Z2763⟩,⟨Z3724,(R Z7323 u83 83),Z3724,Z3724⟩⟩,⟨⟨(R Z1145 u88 88),Z5229,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1998,(R Z6056 u88 88),Z1998,Z1998⟩,⟨Z2970,Z6755,Z2970,Z2970⟩,⟨(R (R Z4138 u14 14) u78 78),(R (R (R Z7545 u64 64) u104 104) u128 128),(R (R Z4138 u14 14) u78 78),(R (R Z4138 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4163 u14 14) u78 78) u106 106),(R (R (R (R Z7587 u28 28) u64 64) u83 83) u128 128),(R u65 Z27 65)⟩,⟨Z1202,Z5262,Z1202,Z1202⟩,⟨Z2145,Z6096,Z2145,Z2145⟩,⟨Z3018,(R (R Z6822 u44 44) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R Z4395 u106 106),(R Z7734 u44 44),(R u65 Z233 65)⟩,⟨Z1450,(R Z5423 u103 103),Z1450,Z1450⟩,⟨(R u45 Z2330 45),(R (R Z6290 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,(R (R (R Z7026 u64 64) u116 116) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z558,(R (R (R Z5098 u14 14) u56 56) u78 78),Z558,Z558⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R Z6500 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R (R Z7216 u28 28) u83 83),Z3591,Z3591⟩⟩,⟨⟨Z992,(R (R Z5162 u14 14) u78 78),Z992,Z992⟩,⟨(R Z1840 u44 44),Z5935,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2786,(R (R (R Z6628 u64 64) u104 104) u128 128),Z2786,Z2786⟩,⟨Z3795,(R Z7362 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4183 u14 14) u78 78),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1324,Z5300,Z1324,Z1324⟩,⟨(R Z2212 u44 44),(R Z6142 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3044,(R (R Z6855 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z315,(R (R Z4623 u103 103) u106 106),(R (R Z7762 u64 64) u128 128),Z315⟩,⟨(R u29 Z1477 29),Z5478,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7085,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5114 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5704 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6534,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R Z7249 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z1042,(R (R Z5178 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1936,Z5993,Z1936,Z1936⟩,⟨(R Z2836 u103 103),(R Z6662 u116 116),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3860,(R (R Z7490 u28 28) u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4247,(R (R (R Z7661 u88 88) u104 104) u116 116),(R u1 Z91 1)⟩,⟨Z1350,(R Z5336 u56 56),Z1350,Z1350⟩,⟨Z2273,(R Z6191 u28 28),Z2273,Z2273⟩,⟨Z3088,(R (R Z6900 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5065 u14 14) u78 78) u103 103),(R (R (R Z7786 u64 64) u116 116) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1498 93),Z5531,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6430 u83 83),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3437,(R Z7130 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u106 106),(R (R Z5792 u56 56) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2708 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3694,(R Z7280 u116 116),Z3694,Z3694⟩⟩,⟨⟨Z1109,Z5194,Z1109,Z1109⟩,⟨(R Z1974 u104 104),(R (R Z6026 u64 64) u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3886,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4322,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u12 Z150 12)⟩,⟨Z1390,(R Z5378 u56 56),Z1390,Z1390⟩,⟨(R u109 Z2313 109),(R Z6244 u83 83),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z6973 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5082 u14 14) u78 78),(R (R (R Z7816 u64 64) u104 104) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨Z1553,(R Z5570 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7175 u83 83),Z3501,Z3501⟩⟩,⟨⟨Z927,(R (R Z5146 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1812 u103 103),(R (R Z5834 u56 56) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2770,(R (R Z6600 u64 64) u128 128),Z2770,Z2770⟩,⟨Z3738,(R (R Z7332 u28 28) u88 88),Z3738,Z3738⟩⟩,⟨⟨Z1151,Z5235,Z1151,Z1151⟩,⟨Z2031,Z6064,Z2031,Z2031⟩,⟨Z2983,Z6774,Z2983,Z2983⟩,⟨(R (R Z4142 u14 14) u78 78),(R (R (R Z7551 u44 44) u64 64) u128 128),(R (R Z4142 u14 14) u78 78),(R (R Z4142 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4148 u14 14) u78 78),(R (R (R Z7567 u28 28) u83 83) u88 88),(R u1 Z8 1)⟩,⟨Z1167,Z5241,Z1167,Z1167⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6074 u44 44),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2994,Z6801,Z2994,Z2994⟩⟩,⟨⟨(R u72 Z174 72),Z4346,(R (R (R Z7706 u28 28) u104 104) u116 116),(R u72 Z174 72)⟩,⟨(R Z1408 u83 83),(R Z5396 u103 103),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2318 109),Z6256,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,(R (R Z7000 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5087 u14 14) u78 78),(R (R (R Z7826 u44 44) u64 64) u128 128),(R u12 Z517 12)⟩,⟨(R u29 Z1564 29),Z5586,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R Z6474 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,(R Z7180 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z933,(R (R Z5151 u14 14) u78 78),Z933,Z933⟩,⟨Z1818,(R Z5851 u106 106),Z1818,Z1818⟩,⟨Z2775,(R Z6610 u104 104),Z2775,Z2775⟩,⟨Z3759,(R (R (R Z7342 u64 64) u88 88) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4169 u14 14) u78 78),(R (R (R Z7605 u44 44) u83 83) u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5282,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2159 u44 44),(R Z6118 u83 83),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3030,(R Z6830 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4458,(R (R Z7742 u104 104) u116 116),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1462 u76 76),Z5434,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2337 45),(R Z6354 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3260 u128 128),(R Z7041 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5103 u14 14) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z6514 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3614,(R (R Z7231 u44 44) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z1001,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1001,Z1001⟩,⟨(R (R Z1865 u104 104) u116 116),Z5964,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2807,(R Z6638 u44 44),Z2807,Z2807⟩,⟨Z3813,(R (R (R Z7376 u64 64) u104 104) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4190,(R Z7643 u88 88),(R u65 Z65 65)⟩,⟨(R Z1333 u28 28),(R Z5307 u56 56),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2223,Z6154,Z2223,Z2223⟩,⟨Z3049,(R (R Z6863 u44 44) u116 116),Z3049,Z3049⟩⟩,⟨⟨(R Z323 u8 8),Z4687,(R Z7772 u104 104),(R Z323 u8 8)⟩,⟨(R u93 Z1487 93),(R Z5487 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R (R Z6408 u28 28) u83 83),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3353,Z7092,Z3353,Z3353⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6542 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,(R Z7258 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5183 u14 14) u56 56) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,(R Z6001 u44 44),Z1946,Z1946⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z6672 u64 64) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩,⟨Z3873,(R Z7496 u83 83),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4262,(R (R Z7669 u44 44) u88 88),(R u1 Z102 1)⟩,⟨Z1356,Z5354,Z1356,Z1356⟩,⟨(R (R Z2291 u76 76) u106 106),Z6200,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z6916 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5070 u14 14) u78 78),(R (R Z7798 u44 44) u104 104),(R u65 Z434 65)⟩,⟨(R u29 Z1504 29),(R Z5543 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R Z6440 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R (R Z7145 u44 44) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5135 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z5800 u106 106),Z1770,Z1770⟩,⟨Z2731,(R Z6578 u116 116),Z2731,Z2731⟩,⟨Z3710,(R Z7309 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z1127,(R Z5204 u56 56),Z1127,Z1127⟩,⟨Z1983,Z6036,Z1983,Z1983⟩,⟨Z2958,Z6726,Z2958,Z2958⟩,⟨(R (R Z4128 u14 14) u78 78),(R Z7525 u116 116),(R (R Z4128 u14 14) u78 78),(R (R Z4128 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4154 u14 14) u78 78),(R (R (R Z7571 u44 44) u83 83) u88 88),(R u65 Z20 65)⟩,⟨Z1194,Z5249,Z1194,Z1194⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R Z2998 u106 106),(R (R Z6807 u28 28) u83 83),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u72 Z186 72),Z4366,(R (R Z7716 u28 28) u44 44),(R u72 Z186 72)⟩,⟨(R Z1412 u83 83),(R Z5402 u106 106),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2322 109),(R Z6267 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u128 128),(R Z7011 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z531,(R (R Z5091 u14 14) u78 78),(R (R (R Z7836 u64 64) u116 116) u128 128),Z531⟩,⟨(R u29 Z1568 29),Z5605,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),(R Z6482 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3564,(R Z7202 u83 83),Z3564,Z3564⟩⟩,⟨⟨Z957,(R (R Z5155 u14 14) u78 78),Z957,Z957⟩,⟨Z1824,(R Z5859 u56 56),Z1824,Z1824⟩,⟨Z2779,(R Z6618 u104 104),Z2779,Z2779⟩,⟨Z3764,(R (R Z7346 u28 28) u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4174 u14 14) u56 56) u78 78),(R (R Z7614 u44 44) u83 83),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),(R (R Z5288 u56 56) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2203,(R Z6128 u28 28),Z2203,Z2203⟩,⟨Z3034,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z285 72),(R Z4524 u103 103),(R (R Z7748 u44 44) u116 116),(R u72 Z285 72)⟩,⟨(R u29 Z1468 29),(R Z5450 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6368,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R Z5107 u14 14) u78 78) u103 103),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5686 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2575,(R Z6524 u28 28),Z2575,Z2575⟩,⟨Z3618,(R Z7239 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z1029,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1029,Z1029⟩,⟨(R u45 Z1873 45),(R Z5980 u83 83),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2818,(R (R (R Z6649 u44 44) u64 64) u128 128),Z2818,Z2818⟩,⟨Z3823,(R Z7383 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4202,(R (R (R Z7651 u64 64) u88 88) u128 128),(R u65 Z69 65)⟩,⟨Z1342,Z5317,Z1342,Z1342⟩,⟨Z2232,(R (R Z6168 u64 64) u128 128),Z2232,Z2232⟩,⟨Z3054,(R (R (R Z6873 u64 64) u116 116) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5058 u14 14) u78 78),(R (R Z7776 u44 44) u116 116),(R u72 Z331 72)⟩,⟨(R u93 Z1491 93),(R Z5504 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R Z6416 u83 83),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,(R (R Z7100 u44 44) u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z5123 u14 14) u56 56) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1729,(R Z5753 u103 103),Z1729,Z1729⟩,⟨(R Z2650 u56 56),Z6550,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3675,(R (R Z7266 u104 104) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z1091,(R (R (R Z5187 u14 14) u56 56) u78 78),Z1091,Z1091⟩,⟨Z1960,(R Z6008 u116 116),Z1960,Z1960⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R Z6688 u64 64) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩,⟨Z3878,(R (R (R Z7500 u64 64) u83 83) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4294,(R (R Z7673 u88 88) u116 116),(R u65 Z116 65)⟩,⟨Z1360,(R Z5359 u56 56),Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R Z6212 u116 116),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6947 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z459,(R (R Z5074 u14 14) u78 78),(R (R Z7803 u104 104) u116 116),Z459⟩,⟨(R u93 Z1527 93),Z5556,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R (R Z6450 u28 28) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R Z7154 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z907,(R (R Z5139 u14 14) u78 78),Z907,Z907⟩,⟨Z1788,(R (R Z5817 u103 103) u106 106),Z1788,Z1788⟩,⟨Z2754,Z6586,Z2754,Z2754⟩,⟨Z3718,(R (R Z7319 u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨(R Z1142 u88 88),Z5213,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1993,(R Z6050 u83 83),Z1993,Z1993⟩,⟨Z2964,(R Z6752 u88 88),Z2964,Z2964⟩,⟨(R (R Z4134 u14 14) u78 78),Z7536,(R (R Z4134 u14 14) u78 78),(R (R Z4134 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R (R (R Z7577 u64 64) u83 83) u88 88) u128 128),(R u65 Z24 65)⟩,⟨(R Z1198 u88 88),Z5255,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z6090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3006,(R Z6815 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z226 65),Z4388,(R (R (R (R Z7722 u28 28) u64 64) u116 116) u128 128),(R u65 Z226 65)⟩,⟨Z1444,(R Z5414 u56 56),Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z6280,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R Z7017 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z555,(R (R (R Z5095 u14 14) u78 78) u106 106),Z555,Z555⟩,⟨(R u93 Z1582 93),(R Z5630 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3574,(R Z7209 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z962,(R (R Z5159 u14 14) u78 78),Z962,Z962⟩,⟨Z1831,Z5874,Z1831,Z1831⟩,⟨Z2783,(R (R (R Z6625 u64 64) u104 104) u128 128),Z2783,Z2783⟩,⟨Z3774,(R Z7354 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4179 u14 14) u78 78),(R (R (R (R Z7622 u64 64) u83 83) u116 116) u128 128),(R u1 Z41 1)⟩,⟨(R u93 Z1299 93),(R Z5296 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨Z3041,(R Z6848 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z298 u78 78),(R Z4589 u103 103),(R Z7754 u116 116),(R Z298 u78 78)⟩,⟨(R u29 Z1473 29),Z5467,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z6382,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R Z7061 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R (R Z5111 u14 14) u56 56) u78 78),Z618,Z618⟩,⟨(R u80 Z1644 80),Z5695,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2579 49),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z7245 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R (R Z5175 u14 14) u78 78) u106 106),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1924,Z5989,Z1924,Z1924⟩,⟨Z2831,(R Z6656 u116 116),Z2831,Z2831⟩,⟨Z3852,(R (R Z7396 u64 64) u128 128),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z88,(R Z4227 u106 106),(R Z7655 u88 88),Z88⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨Z2237,(R Z6186 u88 88),Z2237,Z2237⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z6883 u64 64) u128 128),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z343,(R (R Z5062 u14 14) u78 78),(R Z7782 u116 116),Z343⟩,⟨(R u93 Z1495 93),(R Z5524 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6424 u44 44) u83 83),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3432,(R (R Z7112 u88 88) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5127 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1751,(R Z5767 u103 103),Z1751,Z1751⟩,⟨(R Z2654 u56 56),Z6560,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3689,(R Z7275 u44 44),Z3689,Z3689⟩⟩,⟨⟨Z1106,(R (R Z5191 u14 14) u78 78),Z1106,Z1106⟩,⟨(R Z1971 u104 104),Z6016,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3882,(R (R Z7505 u44 44) u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R (R Z7689 u28 28) u104 104),(R u65 Z129 65)⟩,⟨(R Z1383 u28 28),(R Z5374 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2302 45),Z6228,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5079 u14 14) u78 78),(R (R (R (R Z7807 u64 64) u104 104) u116 116) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),(R (R Z5562 u56 56) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6458 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R (R (R Z7162 u64 64) u116 116) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z924,(R (R Z5143 u14 14) u78 78),Z924,Z924⟩,⟨Z1800,(R Z5823 u103 103),Z1800,Z1800⟩,⟨Z2764,Z6596,Z2764,Z2764⟩,⟨Z3733,(R (R Z7325 u44 44) u83 83),Z3733,Z3733⟩⟩,⟨⟨(R Z1147 u88 88),(R Z5231 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,(R Z6058 u28 28),Z1999,Z1999⟩,⟨Z2973,(R Z6756 u104 104),Z2973,Z2973⟩,⟨(R (R Z4139 u14 14) u78 78),(R (R Z7546 u44 44) u116 116),(R (R Z4139 u14 14) u78 78),(R (R Z4139 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4164 u14 14) u78 78) u106 106),(R (R Z7590 u44 44) u83 83),(R u65 Z28 65)⟩,⟨Z1203,Z5268,Z1203,Z1203⟩,⟨Z2146,(R (R Z6100 u64 64) u128 128),Z2146,Z2146⟩,⟨Z3023,(R (R Z6823 u88 88) u116 116),Z3023,Z3023⟩⟩,⟨⟨Z244,Z4410,Z7738,Z244⟩,⟨Z1452,Z5426,Z1452,Z1452⟩,⟨(R u45 Z2331 45),(R (R Z6291 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3254,(R (R Z7030 u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5099 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1592 93),Z5657,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R (R Z6504 u28 28) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3593,(R (R Z7221 u83 83) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z993,(R (R Z5163 u14 14) u78 78),Z993,Z993⟩,⟨Z1846,(R (R Z5950 u64 64) u128 128),Z1846,Z1846⟩,⟨Z2787,(R (R Z6630 u44 44) u116 116),Z2787,Z2787⟩,⟨Z3799,(R Z7364 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4184 u14 14) u78 78),(R (R (R Z7636 u28 28) u44 44) u88 88),(R u1 Z45 1)⟩,⟨Z1327,Z5301,Z1327,Z1327⟩,⟨Z2217,(R Z6143 u44 44),Z2217,Z2217⟩,⟨Z3045,(R (R Z6856 u44 44) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z318,(R Z4627 u103 103),(R (R Z7765 u64 64) u128 128),Z318⟩,⟨(R u29 Z1483 29),Z5479,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z7086,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5115 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5723,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),Z6536,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,(R Z7250 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5179 u14 14) u56 56) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R Z2837 u103 103),(R Z6664 u116 116),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3861,(R Z7491 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4250,(R (R Z7662 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z1351,(R Z5345 u106 106),Z1351,Z1351⟩,⟨Z2274,Z6194,Z2274,Z2274⟩,⟨Z3094,Z6901,Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5066 u14 14) u78 78) u106 106),(R (R Z7790 u64 64) u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1499 93),Z5536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6432 u83 83),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3439,(R (R Z7136 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,(R Z5793 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2713 113),(R Z6570 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3696,(R (R (R Z7282 u64 64) u116 116) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z1111,Z5196,Z1111,Z1111⟩,⟨Z1975,(R (R Z6028 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2942,(R (R Z6708 u64 64) u128 128),Z2942,Z2942⟩,⟨(R (R Z4122 u14 14) u78 78),(R Z7513 u28 28),(R (R Z4122 u14 14) u78 78),(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4326,(R (R Z7697 u28 28) u104 104),(R u12 Z156 12)⟩,⟨Z1392,Z5381,Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R Z6246 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),(R (R Z6974 u88 88) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5083 u14 14) u78 78),(R (R (R Z7817 u64 64) u104 104) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1554 29),(R Z5573 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,(R Z7176 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z929,(R (R Z5147 u14 14) u78 78),Z929,Z929⟩,⟨(R Z1813 u103 103),(R Z5836 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2771,(R (R Z6602 u44 44) u104 104),Z2771,Z2771⟩,⟨Z3739,(R Z7334 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z1154,Z5236,Z1154,Z1154⟩,⟨Z2032,Z6066,Z2032,Z2032⟩,⟨Z2985,(R (R Z6778 u64 64) u128 128),Z2985,Z2985⟩,⟨(R (R Z4143 u14 14) u78 78),(R Z7552 u116 116),(R (R Z4143 u14 14) u78 78),(R (R Z4143 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31524 ok31524)
