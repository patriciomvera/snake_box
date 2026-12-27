import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s35967 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244303) (lf 140753059217476) (lf 90117)) (node (lf 119309428007049) (lf 918813494055895056) (lf 119309428007049) (lf 119309428007049)) (node (lf 532537) (lf 738675561106538518) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 7969822183543728963604) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1140924421) (lf 3457359) (lf 1140924421) (lf 1140924421)) (node (lf 2617548809) (lf 10603839518) (lf 2617548809) (lf 2617548809)) (node (lf 1728707) (lf 1062958374113345606) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1044926384021225508) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 89619861864464) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524510351) (lf 819741997895434270) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 7231916385199915925512) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1153051257985663012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087250813060) (lf 95668451000366) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 9298167931624653324364) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319253) (lf 9076689873965052117004) (lf 134704470319253) (lf 134704470319253)) (node (lf 1112522164304265398) (lf 1044949474571059248) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1153040265822011472) (lf 1597579)) (node (lf 999903581552459926) (lf 116558433779736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516123) (lf 792723704772952100) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 7305649325995941199894) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 100067235512366) (lf 11611234443) (lf 11611234443)) (node (lf 47834057990151) (lf 1108015261108060268) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 1153018272636338212) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288473609) (lf 10940039198) (lf 3288473609) (lf 3288473609)) (node (lf 8781442908838841073806) (lf 783720898397323308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 8781478916191355863048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 7305739406784581795878) (lf 7449976913) (lf 7449976913))) (node (node (lf 100615985504407) (lf 6420151563962208682000) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424645268) (lf 972862740790706184) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 7674584203072756809742) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224719085) (lf 9076861030542101807152) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3473717) (lf 1108015266275442796) (lf 13221568645)) (node (lf 319523) (lf 783709903281045528) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 972868789379727398) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 7674674279463350894614) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787525) (lf 3375473) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577771) (lf 12214337590) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638143175) (lf 7674512142180183867400) (lf 15638143175) (lf 15638143175)) (node (lf 16040927463) (lf 8781532974780047196196) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638247921714299016) (lf 13691543628) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477613) (lf 7822338317239982850094) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 1099005861554978824) (lf 6510223439) (lf 6510223439)) (node (lf 16309182643) (lf 1153035864956862502) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 116557896908816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 936833944040112140) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 1153018271159943182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577847487) (lf 9076689898154307928120) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 1008889885857677336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 882806692436803640) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 1153040261929697302) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81605370723237347941498886) (lf 3539321) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 138552156323916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874766020744) (lf 1044925282630533128) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040943787) (lf 9076734923155465437220) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 9298167918430513791028) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1044925282898968588) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980596) (lf 8781478938181588418608) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 783705505234534416) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 936833944174329870) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 6493992585651732906004) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 1108013064030961720) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 1044953874094030918) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 963849490866487312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416630964) (lf 792718756635082774) (lf 12416630964) (lf 12416630964)) (node (lf 1810587) (lf 9002839851673342902292) (lf 1810587) (lf 1810587))) (node (node (lf 84122371432583) (lf 3244369) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825606693) (lf 138549069316126) (lf 3825606693) (lf 3825606693)) (node (lf 11953940561512599404548) (lf 1071971070926241872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 9076545771971115532324) (lf 1990891) (lf 1990891))) (node (node (lf 1140973577) (lf 963849490866397200) (lf 1140973577) (lf 1140973577)) (node (lf 131403519221927) (lf 86866653610014) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 1044931879700398088) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 6789194543922755797030) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47830836387863) (lf 112163272884288) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859493557) (lf 9298167936022699835476) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771093) (lf 1108013061078171660) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852466233) (lf 9076734929752535203888) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 872488965) (lf 3457321) (lf 1108013065641574480) (lf 872488965)) (node (lf 4362330137) (lf 6420178589958019465240) (lf 4362330137) (lf 4362330137)) (node (lf 1564861) (lf 936838892849070116) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 8707601875600417259542) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 116559910174766) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504384708614) (lf 7674476113383164837896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 7969822192339821985828) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 11543273516) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450033) (lf 954857684640202796) (lf 1450033) (lf 1450033)) (node (lf 61028331806791) (lf 7969876220142187741192) (lf 61028331806791) (lf 61028331806791)) (node (lf 202317522370640) (lf 8707691956389057855526) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 118209782161559) (lf 7822104113566684741648) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258023) (lf 1098963530357309448) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 8781388847497343172622) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224653501) (lf 7674728341350577111096) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 140753864818804) (lf 11074183301)) (node (lf 1466531) (lf 6715425574329711493144) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 1107976778201088038) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 9076626829067826954262) (lf 1826975) (lf 1826975))) (node (node (lf 918813498284261508) (lf 3482023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511141) (lf 123157516910646) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027366537) (lf 9002677715489687502856) (lf 14027366537) (lf 14027366537)) (node (lf 16577847527) (lf 7969885242734605287460) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 639043) (lf 1204243) (lf 1204243)) (node (lf 401425) (lf 7896161322331974303790) (lf 401425) (lf 401425)) (node (lf 53331750395921) (lf 1153051256106614792) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 1062977066549215270) (lf 8389566517) (lf 8389566517))) (node (node (lf 13745439023113) (lf 6420178585559972954128) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 1071941932861472780) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1044949472289357838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753462083774) (lf 8781587028970692018232) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 6912598055) (lf 963853888912998424) (lf 6912598055) (lf 6912598055)) (node (lf 12819226783) (lf 127555698122808) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 9076861016248450646038) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 16912449614) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1153011673687425032) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 8781623046772594769956) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516071190675) (lf 878296495940796446) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 918834384776822838) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 6789194529629104635916) (lf 16309182611) (lf 16309182611)) (node (lf 1135041811574325428) (lf 7674728336952530599984) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5972893705) (lf 810727102059282448) (lf 5972893705) (lf 5972893705)) (node (lf 4362543159) (lf 698140415546802196) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 7674584206371291693076) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 1153051259327840312) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1108013064970485830) (lf 1335429)) (node (lf 1269907) (lf 86871619387416) (lf 1269907) (lf 1269907)) (node (lf 12416614552) (lf 891797948437413910) (lf 12416614552) (lf 12416614552)) (node (lf 1728715) (lf 8781587009179482718228) (lf 1728715) (lf 1728715))) (node (node (lf 9731907717) (lf 3359063) (lf 9731907717) (lf 9731907717)) (node (lf 1333096279248781348) (lf 11543248940) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 13758931077) (lf 1062968269717995608) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 7305703376888051138596) (lf 1990819) (lf 1990819))) (node (node (lf 5435957263) (lf 10201096216) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 963857187447881758) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 9076590792574226530312) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 7969786164642314584102) (lf 7449960495) (lf 7449960495))) (node (node (lf 84022336846697872777953286) (lf 112161125417036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 698140414741495816) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 6051198666989325418510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206716105588792) (lf 1153040263674527792) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1153051260938453072) (lf 1409392645)) (node (lf 6510092319) (lf 7822131139562495524888) (lf 6510092319) (lf 6510092319)) (node (lf 1564851) (lf 1071946881670430756) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1153011674626949142) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416805) (lf 100067638165556) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 6124958618387998687240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 9002839860469435924516) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477615) (lf 7896125292435443646508) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465414) (lf 1044949471886704648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 202317387923504) (lf 1153022670817132582) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 100615985488007) (lf 86871082516496) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 698139315498287116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 6494001589552452780046) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060608667254972) (lf 8781532985775163473976) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 8264952076524132401176) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 882802294390292528) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 1044943975268007958) (lf 6510288977) (lf 6510288977))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812916909) (lf 14227767360) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638143185) (lf 8781325793804024987656) (lf 15638143185) (lf 15638143185)) (node (lf 16577781927) (lf 9002902910864219226148) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 9298167915131978907694) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101206733) (lf 1153003977374351372) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 9003074048749571244070) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410071) (lf 7895918111459421437968) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322663) (lf 698139315632504846) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 1099005861957632014) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 1044953873154506808) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 8265096191712208519192) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 936856485035114564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 1153055655092715542) (lf 843811) (lf 843811))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 123159664394326) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1062977066414997540) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235077) (lf 878297596391964716) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 1008918473160097856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1153018271025725452) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 7674737344151785357360) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 7527091316375616405520) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655833) (lf 828747553519894548) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 1044926382947483668) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 1153055657374416952) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3244321) (lf 8707836094666878156880) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499739) (lf 1062934734277804054) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 6125057705276382412822) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 135255500742774) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 8707655926492527198244) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 83568118751256) (lf 44531361882121) (lf 44531361882121)) (node (lf 131404458746023) (lf 9298113863140357341214) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 7674674271766769500168) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076637231) (lf 9002803832771928522790) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 87421443301523) (lf 123158389325902) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 828747552714588168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 6493992582353198022670) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14020088513050675347548) (lf 1108013063494090800) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 1108013066178445400) (lf 4630814725)) (node (lf 6510092305) (lf 774702703086764056) (lf 6510092305) (lf 6510092305)) (node (lf 1466523) (lf 828753601303609382) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 1044931880639922198) (lf 6376054863) (lf 6376054863))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13356277897) (lf 9076437670186895654920) (lf 13356277897) (lf 13356277897)) (node (lf 7449927719) (lf 7674728330355460833316) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559501) (lf 524323) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288719377) (lf 7896026214343152943150) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 8707836055084459556872) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1044943976341749798) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 100065222246416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 792718755963994124) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 8781397854696597929998) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001663) (lf 1044943977549709368) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 810742502000967812) (lf 918817891968090136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592303) (lf 127555161251888) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 9076734915458884042774) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 43432789794827) (lf 3424633) (lf 43432789794827) (lf 43432789794827)) (node (lf 130303739076749) (lf 13690847308) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766020804) (lf 6789140484234552836104) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040960235) (lf 1044949473765752868) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1008905279020466228) (lf 1466419) (lf 1466419)) (node (lf 123159329734800) (lf 7231862344203410636812) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664461493) (lf 7305739412282139934768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846103) (lf 7527046280379342618640) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 792718756098211854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 6051207677487115059220) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 1153040264211398712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 98966650126366) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 1071964473856475204) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 7231871364596804927524) (lf 1925349) (lf 1925349))) (node (node (lf 783713206245908618) (lf 10939924496) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 91277957880799342247591950) (lf 774706001621647390) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928820162629) (lf 8781397851398063046664) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 140753058955300) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954846693886673028) (lf 94568939372588) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 1008922871206674496) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 8707691942095406694412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 8781541988576371720240) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007063) (lf 79170072215568) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639449) (lf 972862741596012564) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 8707655917696434176020) (lf 761939) (lf 761939)) (node (lf 3260685) (lf 1044953873959813188) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 9076861041537218084932) (lf 155653)) (node (lf 828746454143238280) (lf 7822338300747308433424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 738672810515529750) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 1044936278552281108) (lf 1827037) (lf 1827037))) (node (node (lf 1677795333) (lf 3490127) (lf 1677795333) (lf 1677795333)) (node (lf 3825606695) (lf 116558836432926) (lf 3825606695) (lf 3825606695)) (node (lf 1613893) (lf 1071965573368102982) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 8707610890496253411364) (lf 1990887) (lf 1990887))) (node (node (lf 1140973581) (lf 918813493921603600) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221931) (lf 819741998834958366) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 7305703361494888349704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598604) (lf 9003083054849314373668) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237015) (lf 107214061289518) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 963886874261880910) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007239381) (lf 1153030365653811212) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913369) (lf 8707800048277673082928) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1062977069367787600) (lf 1335443)) (node (lf 999903581552459918) (lf 117657945423896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1007679) (lf 828752501791981604) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 7674584207470803320854) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 11677466670) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504854511682) (lf 140753327317100) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443580645) (lf 7231952429390097743908) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435957257) (lf 10603749406) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651726) (lf 7822203208151649861676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 9002839845076273135624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976881) (lf 7674674288259443916838) (lf 7449976881) (lf 7449976881))) (node (node (lf 118208171548823) (lf 6715299469142098378768) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 127553751810056) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7969732108252646506510) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719069) (lf 1153051258790969392) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 140753327947884) (lf 10000375941)) (node (lf 1351843) (lf 7895990173451506008088) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 127554490163238) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 7969822184643240591382) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564253833) (lf 7969660047360073564168) (lf 14564253833) (lf 14564253833)) (node (lf 16577798375) (lf 9002893903664964468772) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256140) (lf 13690830915) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3288702993) (lf 954858784151945262) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412305) (lf 1108013060809736200) (lf 53331750412305) (lf 53331750412305)) (node (lf 1108019665060905138) (lf 1044953871946547238) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551422750854) (lf 117657408552976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 972862741059141644) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 7674674275065304383502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999085790) (lf 7969930289725995352120) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 1134990677303099416) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 891813891691561016) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 1062977065475473430) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81605370723245044590043142) (lf 3187075) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709976289488486540) (lf 14227767374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044953874766004360) (lf 8707601867903835865096) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15772246187) (lf 1153035864822644772) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981044251920580612) (lf 16912449603) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 100060793143350) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 8707601870102859120652) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513849524) (lf 9002839867066505691184) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945329673) (lf 7822203192758487072784) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 127553751859214) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384981) (lf 6789140490831622602772) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 140753059119160) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 9002983994349209714758) (lf 1106053)) (node (lf 972878684850651272) (lf 1008885487811280912) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717040857240) (lf 792716006044074006) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 1153022669609173012) (lf 1827027) (lf 1827027))) (node (node (lf 9731907719) (lf 3342673) (lf 9731907719) (lf 9731907719)) (node (lf 3288637449) (lf 95669054717996) (lf 3288637449) (lf 3288637449)) (node (lf 11953940565910645915652) (lf 1098992666072973339) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 1153012775078117412) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 1008913528579162128) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015240155279) (lf 963857187447767070) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 8707655911099364409352) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 7231916401692590342182) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447000599) (lf 10939383872) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 698134917183275016) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 140753058758668) (lf 134705007206597) (lf 134705007206597)) (node (lf 206716105818200) (lf 1153035865627951152) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 140753059315792) (lf 1409359877)) (node (lf 6509813785) (lf 6715326495137909162008) (lf 6509813785) (lf 6509813785)) (node (lf 1548467) (lf 972867689868099620) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 8781388851895389683734) (lf 16980386013) (lf 16980386013))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 117659421818926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 1044912088490803208) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 1044936279626022948) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 13087637548) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719405) (lf 963864884029161516) (lf 3288719405) (lf 3288719405)) (node (lf 44535523106831) (lf 9002893888271801679880) (lf 44535523106831) (lf 44535523106831)) (node (lf 202317522370608) (lf 8781478932684030279718) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 100615985488019) (lf 7895891089861657165840) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 1107970729612066824) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 9002749776382260445198) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609204256988) (lf 7969876246530466807864) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 140753999036534) (lf 13221666949)) (node (lf 1351717) (lf 810731500105793560) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 828759092217905179) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1153022669743390742) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3506545) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 138550679928886) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143173) (lf 6493929528659879837704) (lf 15638143173) (lf 15638143173)) (node (lf 16040911047) (lf 1044943976207532068) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 1597518) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 8265096203806836424750) (lf 4362477585) (lf 4362477585)) (node (lf 5436448785) (lf 6051171644292049518604) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 1071984265803972646) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 6715326490739862650896) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418983) (lf 1107962482066153484) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 8781587005880947834894) (lf 1777753) (lf 1777753)) (node (lf 135255903944894) (lf 9002947957855609290808) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 3691307015) (lf 1008889885857792024) (lf 3691307015) (lf 3691307015)) (node (lf 1564847) (lf 1062950677531951160) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 1153051257046138902) (lf 843877) (lf 843877))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349415) (lf 117661971955796) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 6494001586253917896712) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 9002983975657512042532) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108257235091) (lf 89620801388574) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 963870381587415094) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 7674638245168773726220) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1044942877501194288) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 7822230214356251344912) (lf 5973155865) (lf 5973155865)) (node (lf 4362543159) (lf 738675560972320788) (lf 4362543159) (lf 4362543159)) (node (lf 14564384921) (lf 7969732111551181389844) (lf 14564384921) (lf 14564384921)) (node (lf 3227913) (lf 9003083065844430651448) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 140753059233862) (lf 1597573)) (node (lf 1269899) (lf 94568200896536) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 936833944711200790) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 8707836061681529323540) (lf 1728667) (lf 1728667))) (node (node (lf 10268778629) (lf 3424599) (lf 10268778629) (lf 10268778629)) (node (lf 1333096278577676296) (lf 112161729380396) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 15369674949) (lf 129757942603884) (lf 15369674949) (lf 15369674949)) (node (lf 8929278100447367282850) (lf 7674638258362913259556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398543) (lf 13087473688) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384971431) (lf 1008893184392675358) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323533) (lf 1153018270757289992) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 1044931881713664038) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517438318590189256710) (lf 112163272900684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859460757) (lf 738675560167014408) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 6051207674188580175886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206715971371064) (lf 1062977067220303920) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 1062977069904658520) (lf 2483134469)) (node (lf 4362280977) (lf 7895918115857467949080) (lf 4362280977) (lf 4362280977)) (node (lf 1564843) (lf 1098968479434702884) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 1153012774138593302) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797105876965343236) (lf 3490145) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926672416781) (lf 12080119860) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027382981) (lf 6493893499862860808200) (lf 14027382981) (lf 14027382981)) (node (lf 15369543845) (lf 9076626836764408348708) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 12215148598) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288719377) (lf 8265060173910305767468) (lf 3288719377) (lf 3288719377)) (node (lf 100948774286038799349235726) (lf 8781587002582412951560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 7305793449980110340134) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 94567664025616) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 698140415009931276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 6789149494732342476814) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139544861982818492) (lf 9002893914660080746552) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 819738699360550936) (lf 125906229502117) (lf 125906229502117)) (node (lf 138551150149804) (lf 891809493645049904) (lf 138551150149804) (lf 138551150149804)) (node (lf 12986944728738600517712) (lf 1153030366324899862) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3309943) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 14362001472) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335753) (lf 1153003977105915912) (lf 14564335753) (lf 14564335753)) (node (lf 15503777959) (lf 9076689887159191650340) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 14362632278) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 819754092523339828) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027432081) (lf 6125057699778824273932) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 9076861025044543668262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972893719) (lf 9297870661063897497616) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 698140415144149006) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 140753058775054) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 8707836081472738623544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 819750800901554310) (lf 8265105198911463276568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565315) (lf 972885282054144068) (lf 565315) (lf 565315)) (node (lf 942115) (lf 1153056754604359702) (lf 942115) (lf 942115))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 138552827412566) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 7969741112153366380552) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 1071984265669754916) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 94568939257900) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 117653516173376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 7231952416195958210572) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 7969885249331675054128) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119307280507029) (lf 819734302253563920) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543157) (lf 882790749048438804) (lf 4362543157) (lf 4362543157)) (node (lf 15101272217) (lf 6789194534027151147028) (lf 15101272217) (lf 15101272217)) (node (lf 3178765) (lf 1044943978355015748) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 8781623070961850581072) (lf 1597575)) (node (lf 105014031999119) (lf 10201071640) (lf 105014031999119) (lf 105014031999119)) (node (lf 1007677) (lf 1071941933532561430) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 6493992586751244533782) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3178841) (lf 1006739467) (lf 1006739467)) (node (lf 3154468875) (lf 123156845821996) (lf 3154468875) (lf 3154468875)) (node (lf 8412670172895966150788) (lf 17181769883) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 8781442902787499622436) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473613) (lf 954852741401444376) (lf 3288473613) (lf 3288473613)) (node (lf 131403384938639) (lf 8265105202209998159902) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 7969822176946659196936) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 9076590809066900946982) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 83572547584016) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 882790748243132424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 6789140487533087719438) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 140753059053616) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9463472261) (lf 3522863) (lf 9003074076237361938520) (lf 9463472261)) (node (lf 1297071879068254224) (lf 7527046284777389129752) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1400987) (lf 882796796832153638) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 9076590800270807924758) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335815) (lf 5534689829625983565832) (lf 14564335815) (lf 14564335815)) (node (lf 7986798663) (lf 7969876235535350530084) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559497) (lf 1335360) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477613) (lf 8264961095818015064110) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 9002983960264349253640) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 8781541983078813581350) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 9664200720) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669491) (lf 828747552983023628) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 6789194530728616263694) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248936159) (lf 8707755016679445807160) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049378) (lf 83568118726680) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592287) (lf 1062946279485440048) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 1153035863883120662) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884109) (lf 116561923440716) (lf 130304812884109) (lf 130304812884109)) (node (lf 972891882010476680) (lf 7231862342004387381256) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906726091) (lf 8707800041680603316260) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 15033720928) (lf 14161436819) (lf 14161436819)) (node (lf 3691421747) (lf 1135006070465888308) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7305649320498383061004) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 7674674293757002055728) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677893641) (lf 9297933711458680799248) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 828747553117241358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 6493929535256949604372) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 1062977067757174840) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 100066161770526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1098986071620747332) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 7305658340891777351716) (lf 1990885) (lf 1990885))) (node (node (lf 783713206245908614) (lf 9664225296) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91277957943850287122169870) (lf 8264925058224903012382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 9002758780282980319240) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 8781713118765142343716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087250813074) (lf 107213927071788) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740181) (lf 1135023662652096576) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 8781478918390379118604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 9076689893756261417008) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 954842291477413904) (lf 101715094446217) (lf 101715094446217)) (node (lf 466997) (lf 127553751908372) (lf 466997) (lf 466997)) (node (lf 761931) (lf 8781442893991406600212) (lf 761931) (lf 761931)) (node (lf 3326221) (lf 1071984267817238596) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3326223) (lf 7969930297422576746566) (lf 90119)) (node (lf 972861642219094152) (lf 7896125277042280857616) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 466969) (lf 747682760361295894) (lf 466969) (lf 466969)) (node (lf 1810643) (lf 8707691946493453205524) (lf 1810643) (lf 1810643))) (node (node (lf 1677860873) (lf 3539279) (lf 1677860873) (lf 1677860873)) (node (lf 3288653833) (lf 117658348077086) (lf 3288653833) (lf 3288653833)) (node (lf 11953940565911115702338) (lf 127557308735568) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892547) (lf 8781397866791225835556) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854093) (lf 107212048023568) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015240155303) (lf 8264961087021922041886) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 7674638242969750470664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 1153052357497307172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 17044108140563) (lf 954870335063883822) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447589) (lf 1008923970718318670) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 1044949472155140108) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913337) (lf 8781587024572645507120) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 1071984268622544976) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 123155503644696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 882795697320525860) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 7969732112650693017622) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 12027664488512300269574) (lf 6493884492663606050824) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 7305739405685070168100) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 13087522846) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 8264925065921484406828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 1153022668803866632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449747505) (lf 7969822193439333613606) (lf 7449747505) (lf 7449747505))) (node (node (lf 100615582834823) (lf 684626312492679184) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 1062934733338279944) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 1044925283033186318) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719037) (lf 1153055656837546032) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 140753462165614) (lf 11074117765)) (node (lf 1368227) (lf 8264925054926368129048) (lf 1368227) (lf 1368227)) (node (lf 8389140541) (lf 1062940781927301158) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 1044936278686498838) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835717) (lf 3441009) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 12214452278) (lf 130303739125925) (lf 130303739125925)) (node (lf 15637995657) (lf 8707529810309797806088) (lf 15637995657) (lf 15637995657)) (node (lf 15638257863) (lf 9076680879959936892964) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256136) (lf 13691805772) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362477585) (lf 963865983540903982) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 140753058725896) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 8707836071577133973542) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 123154966773776) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 127553751842828) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 1044936278149627918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999085758) (lf 1044949475107930168) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 3691372583) (lf 9298077831044803428376) (lf 3691372583) (lf 3691372583)) (node (lf 12819292319) (lf 936849887965347896) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 1108013061749260310) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 14362001486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 8781388844198808289288) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 1044953871812329508) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981059645284720658) (lf 16913031292) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 16308936883) (lf 963870381587300406) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 8781388846397831544844) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 9076626843361478115376) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846101) (lf 7895990169053459496976) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655861) (lf 1062934733740933134) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764505) (lf 7231862348601457147924) (lf 119311441764505) (lf 119311441764505)) (node (lf 3383707) (lf 9003074058645175894072) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 1062977068696698950) (lf 1138821)) (node (lf 253979) (lf 1134986279256702992) (lf 253979) (lf 253979)) (node (lf 101717040857240) (lf 828747553654112278) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827019) (lf 1044943975133790228) (lf 1827019) (lf 1827019))) (node (node (lf 10268778631) (lf 3391829) (lf 10268778631) (lf 10268778631)) (node (lf 3825508361) (lf 98967589650476) (lf 3825508361) (lf 3825508361)) (node (lf 14295867589) (lf 1098992668690514000) (lf 14295867589) (lf 14295867589)) (node (lf 1925283) (lf 6789194542823244169252) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 1134986279256350736) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458762415) (lf 1008893184392560670) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871693) (lf 8781442887394336833544) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 7305703377987562766374) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 123158389325888) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 698136016694919176) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 9076861010750892507148) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818168) (lf 1044953872617635888) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 9003074071839315427408) (lf 2483101701)) (node (lf 4362330129) (lf 711652308303462424) (lf 4362330129) (lf 4362330129)) (node (lf 1548459) (lf 127554355945508) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 9002749780780306956310) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740152582155) (lf 3408225) (lf 24740152582155) (lf 24740152582155)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 8707493781512778776584) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 8707691955289546227748) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 11678277678) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416622125) (lf 1008900880973955116) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806735) (lf 9076680864566774104072) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385143260282928) (lf 9002839861568947552294) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 118208171532435) (lf 8264825971336519286800) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 140747891343368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 9076536752677232869390) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609204256956) (lf 1044942878038065208) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 9076870070726705397868) (lf 13221798021)) (node (lf 3557138469) (lf 7822230218754297856024) (lf 3557138469) (lf 3557138469)) (node (lf 12685058221) (lf 828759098861748272) (lf 12685058221) (lf 12685058221)) (node (lf 6510321753) (lf 1153029266813255702) (lf 6510321753) (lf 6510321753))) (node (node (lf 918828891648401546) (lf 3539313) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577765) (lf 13690830912) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564237449) (lf 6789077433839769534472) (lf 14564237449) (lf 14564237449)) (node (lf 16040911015) (lf 8707755005684329529380) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422740499) (lf 14228414548) (lf 3422740499) (lf 3422740499)) (node (lf 97318524526737) (lf 8265105211006091182126) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510223377) (lf 8707502790911056789516) (lf 6510223377) (lf 6510223377)) (node (lf 68727329169461) (lf 1099005863568244774) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346069) (lf 711647910256951312) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418967) (lf 1107970729880502284) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 9076734911060837531662) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249050849) (lf 9076734934150581715000) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 1134990677303214104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564831) (lf 1071957876786708536) (lf 1564831) (lf 1564831)) (node (lf 942181) (lf 1153052356557783062) (lf 942181) (lf 942181))) (node (node (lf 96217938927759) (lf 3441021) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 123159530176596) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 6789149491433807593480) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 9076770951952484466724) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 1008906378532208694) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1044931879968833548) (lf 1744981) (lf 1744981)) (node (lf 7986896983) (lf 8707746005082144538672) (lf 7986896983) (lf 7986896983))) (node (node (lf 48932092846089) (lf 9297969740255699828752) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655833) (lf 747682760227078164) (lf 3825655833) (lf 3825655833)) (node (lf 15101272277) (lf 1044925283435839508) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 9076870042139403075640) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 9076861042636729712710) (lf 1138823)) (node (lf 1302559) (lf 95667712540696) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 972862741730230294) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 140753058824212) (lf 1663131) (lf 1663131))) (node (node (lf 10268844169) (lf 3473751) (lf 10268844169) (lf 10268844169)) (node (lf 1333096279248764936) (lf 11543363628) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 14295801989) (lf 130857454231662) (lf 14295801989) (lf 14295801989)) (node (lf 1876069) (lf 7969786163542802956324) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 783709902542848024) (lf 1140957193) (lf 1140957193)) (node (lf 131403384971407) (lf 7896161313535881281566) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 7231952413996934955016) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 8707655927592038826022) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 954875276826345539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 747682759421771784) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 1153003977508569102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 1071984266475061296) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3440943) (lf 1071984269159415896) (lf 4630618117)) (node (lf 6509764625) (lf 9297870665461944008728) (lf 6509764625) (lf 6509764625)) (node (lf 1564827) (lf 1107975678689460260) (lf 1564827) (lf 1564827)) (node (lf 6510338127) (lf 7305703369191469744150) (lf 6510338127) (lf 6510338127))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 112162266251316) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564253893) (lf 6789041405042750504968) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 1153022670682914852) (lf 1892455) (lf 1892455))) (node (node (lf 97316510998665) (lf 12214362166) (lf 97316510998665) (lf 97316510998665)) (node (lf 401455) (lf 9298167914032467279916) (lf 401455) (lf 401455)) (node (lf 100949364581849158054887438) (lf 9076734907762302648328) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7852679251) (lf 1044942876830105638) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782210711) (lf 95667175669776) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 738675560435449868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 7305658328797149446158) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249001711) (lf 7674737348549831868472) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 1543577607) (lf 1543577607)) (node (lf 125905692565637) (lf 819738700300075032) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 936845489918836784) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 7969930271034297679894) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 15033172032) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077577) (lf 6125057697579801018376) (lf 15638077577) (lf 15638077577)) (node (lf 15638249700) (lf 1153030367264423972) (lf 15638249700) (lf 15638249700))) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (node (lf 11879694480) (lf 8264961099116549947444) (lf 11879694480) (lf 11879694480)) (node (lf 123709085556881) (lf 6493992581253686394892) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706483601589) (lf 1153051258119880742) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301641) (lf 6420241635954756255760) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 738675560569667598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 9076861011850404134926) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 9002983986652628320312) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652258) (lf 94568603549726) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581699) (lf 127556503429188) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 6494001601647080685604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 711647915559436422) (lf 3383707) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91276186993368266130636814) (lf 138553498501216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 1044926382142177288) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 1099005863434027044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 918828892922937388) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568007182266614972436) (lf 123151745400896) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327403610133) (lf 7674674273965792755724) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 1044943977012838448) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 7896026197850478526480) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 891797948303196180) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905638552) (lf 7674638249566820237332) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195149) (lf 1044949475913236548) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 9002983999846767853648) (lf 1204363)) (node (lf 855771350710796430) (lf 112160387203096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516147) (lf 1098963531296833558) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 6789140491931134230550) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3211609) (lf 9597722763) (lf 9597722763)) (node (lf 7181033515) (lf 138550008840236) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 1071986464089030764) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 9002803831672416895012) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957261) (lf 954870333587488792) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 9298167906335885885470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 1044936277746974728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 1153018272770555942) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 5829855753602429288464) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 891797947497889800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587207) (lf 7231862345302922264590) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675216444) (lf 8781713125362212110384) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 9076861052532334362712) (lf 10000343173)) (node (lf 10625756967207314849808) (lf 9297933715856727310360) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 855787295240175770) (lf 891803996086911014) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6375989279) (lf 1153018271696814102) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 123157382692916) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077639) (lf 6493920521460625080328) (lf 15638077639) (lf 15638077639)) (node (lf 7986798631) (lf 1044942876695887908) (lf 7986798631) (lf 7986798631))) (node (node (lf 792713258540826760) (lf 548928) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288702993) (lf 9297978763947629002798) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1062977064535949320) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 1044949473899970598) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 112159850332176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 882790748511567884) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1044931880103051278) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248936127) (lf 8781541992974418231352) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284114751620) (lf 954846689523925016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309039) (lf 1071953478740197424) (lf 4228309039) (lf 4228309039)) (node (lf 141302345441489) (lf 1044953870872805398) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81604190059559036492267526) (lf 3473785) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 117661435084876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476048404616) (lf 7674584199774221926408) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906726059) (lf 8781587017975575740452) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 1008905279020580916) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 7674584201973245181964) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 1044936280431329328) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825410069) (lf 6715398548333900709904) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 882790748645785614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 6789077440436839301140) (lf 6510288921) (lf 6510288921)) (node (lf 3416479) (lf 1071984267011932216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3408207) (lf 1122313) (lf 1122313)) (node (lf 3288653861) (lf 10603724830) (lf 3288653861) (lf 3288653861)) (node (lf 1630403) (lf 936857584546742342) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 7674593222366639472676) (lf 1876163) (lf 1876163))) (node (node (lf 783713206178758790) (lf 13087408144) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 7822230222052832739358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162573) (lf 1153012773199069192) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 9003074047650059616292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230218758660702340) (lf 963877534184423468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025331) (lf 1008923970718318656) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771155) (lf 9076680866765797359628) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 1153030368069730352) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280490633) (lf 963849490866372624) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639449) (lf 1062934734143586324) (lf 3825639449) (lf 3825639449)) (node (lf 761883) (lf 1153018271562596372) (lf 761883) (lf 761883)) (node (lf 3162383) (lf 1099005865581510724) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155659) (lf 3195157) (lf 9076734941847163109446) (lf 155659)) (node (lf 972878684850667668) (lf 9298077826646756917264) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 792716001010737174) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 8781478922788425629716) (lf 1810635) (lf 1810635))) (node (node (lf 9739988966106397196292) (lf 3178833) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825524745) (lf 123155906297886) (lf 3825524745) (lf 3825524745)) (node (lf 11953868503918561476612) (lf 1062963871671484496) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892515) (lf 9002758795676143108132) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 954842291477438480) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524477583) (lf 9297978755151535980574) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 7969786148149640167432) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 9076897052742051069988) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650343447) (lf 112161125400640) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 8265105231896812109908) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 9076770938758344933388) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986683961) (lf 9002947953457562779696) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1089541) (lf 3375401) (lf 1099005866386817104) (lf 1089541)) (node (lf 2080579601) (lf 138548666662936) (lf 2080579601) (lf 2080579601)) (node (lf 94905178124558540946620442) (lf 891802896575283236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 1044925283570057238) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 15772016811) (lf 11677581358) (lf 15772016811) (lf 15772016811)) (node (lf 12027736546106338197510) (lf 6789032397843495747592) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241445) (lf 7674674287159932289060) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219409) (lf 11544059948) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 918828887084367916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 7305793433487435923464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315529777) (lf 1044936279760240678) (lf 7315529777) (lf 7315529777))) (node (node (lf 118207768879239) (lf 684626313432203280) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 1071941932593037320) (lf 65424767508519) (lf 65424767508519)) (node (lf 47834326425623) (lf 8707601871202370748430) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224653533) (lf 7305793459875714990136) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1108019664321953908) (lf 13221601413)) (node (lf 1400995) (lf 9297942723055982067736) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 1071947981182058534) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 8781478923887937257494) (lf 14967038111) (lf 14967038111))) (node (node (lf 774698310208405636) (lf 3457393) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 117659958689846) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077637) (lf 8781316786604770230280) (lf 15638077637) (lf 15638077637)) (node (lf 15638257831) (lf 7674737337554715590692) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248239752) (lf 1335374) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 532529) (lf 1008901980485697582) (lf 532529) (lf 532529)) (node (lf 6510223437) (lf 9076861008551869251592) (lf 6510223437) (lf 6510223437)) (node (lf 8389566549) (lf 9002983976757023670310) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 138548129792016) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669463) (lf 1062934733606715404) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 8781478919489890746382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753998954686) (lf 8707800052675719594040) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 3154436103) (lf 954846689524039704) (lf 3154436103) (lf 3154436103)) (node (lf 1564855) (lf 972878684984377400) (lf 1564855) (lf 1564855)) (node (lf 1153045214564909264) (lf 140753058840598) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 96216999387275) (lf 3375485) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 15033172046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 9002749773083725561864) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 8707836070477622345764) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720644) (lf 774708756708950046) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12282388627) (lf 1008906378532094006) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 9076536751577721241612) (lf 14430134419) (lf 14430134419)) (node (lf 9298262528114529304756) (lf 1153022671488221232) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825410057) (lf 9297942718657935556624) (lf 3825410057) (lf 3825410057)) (node (lf 3825655861) (lf 1071941932995690510) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 7305649324896429572116) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 9076861034940148318264) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1099005865715728454) (lf 1204357)) (node (lf 1302683) (lf 9298113855443775946768) (lf 1302683) (lf 1302683)) (node (lf 12416630936) (lf 882790749182656534) (lf 12416630936) (lf 12416630936)) (node (lf 1826971) (lf 9002902902068126203924) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825606665) (lf 100067101294636) (lf 3825606665) (lf 3825606665)) (node (lf 15369609413) (lf 127557845606488) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 7231916400593078714404) (lf 1990851) (lf 1990851))) (node (node (lf 3288473615) (lf 10939990040) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 8265060166213724373022) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 9002803816279254106120) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 7674638259462424887334) (lf 7449960527) (lf 7449960527))) (node (node (lf 47832447049751) (lf 138549404860480) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 698139315229851656) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1153051256375050252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693418338862694456) (lf 9076770958549554233392) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 9076861048134287851600) (lf 4630585349)) (node (lf 6509813777) (lf 711652309242986520) (lf 6509813777) (lf 6509813777)) (node (lf 1548443) (lf 1062939682415673380) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 9076536757075279380502) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503777927) (lf 6051171642093026263048) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 8781478931584518651940) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 11677491246) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719405) (lf 7822338316140471222316) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 7969930263337716285448) (lf 61028197523471) (lf 61028197523471)) (node (lf 202317522141232) (lf 9076626837863919976486) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 118209782145171) (lf 9297843639466133225488) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 698136016963354636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 1153011674090078222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609204125884) (lf 8707746009480191049784) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 9076897092324469669996) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 7896017195049270280216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 828759096714264624) (lf 16980091061) (lf 16980091061)) (node (lf 6510321745) (lf 7674737329858134196246) (lf 6510321745) (lf 6510321745))) (node (node (lf 918828891447050372) (lf 3178869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511117) (lf 639040) (lf 103915728511117) (lf 103915728511117)) (node (lf 15637979273) (lf 7969669054559328321544) (lf 15637979273) (lf 15637979273)) (node (lf 16577781959) (lf 8781541981979301953572) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570224147) (lf 14227767363) (lf 5570224147) (lf 5570224147)) (node (lf 11879694508) (lf 9298122879135705120814) (lf 11879694508) (lf 11879694508)) (node (lf 12396644407632502292496) (lf 6051207673089068548108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 112434676543674628493180980) (lf 140753058971686) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910025) (lf 711647911196475408) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 1107962482402443276) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 1044953870335934478) (lf 5973401685) (lf 5973401685)) (node (lf 17249042656) (lf 1153035866164822072) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 7896161310237346398232) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362543153) (lf 891820488761327684) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 9076897045045469675542) (lf 827427) (lf 827427))) (node (node (lf 96217938911371) (lf 3473789) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060967) (lf 138552693194836) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053954476615417994) (lf 7231871349203642138632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389500973) (lf 1153040262869221412) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190661) (lf 783720904101576748) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 112155421147200) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972369477) (lf 9076590794773249785868) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 8781532981377116962864) (lf 7986798679) (lf 7986798679))) (node (node (lf 84122774184073) (lf 819734301314039824) (lf 84122774184073) (lf 84122774184073)) (node (lf 466999) (lf 792718756500865044) (lf 466999) (lf 466999)) (node (lf 123709622493337) (lf 6494001592850987663380) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 9076897063737167347768) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1044953874765119568) (lf 1204359)) (node (lf 2080563215) (lf 98966247473176) (lf 2080563215) (lf 2080563215)) (node (lf 499755) (lf 127553751924758) (lf 499755) (lf 499755)) (node (lf 999920077649821850) (lf 9076861015148939018260) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 684626317392527492) (lf 3490135) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 134155989114996) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 1044931881579446308) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175837705) (lf 918817891968114712) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015105872015) (lf 8265096195010743402526) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 7305739390291907379208) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 8781442903887011250214) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546408279848181766) (lf 117653516173347) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6936804533563976614036) (lf 792718755695558664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 6125057700878335901710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 1099005864239333424) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 1099005866923688024) (lf 4630683653)) (node (lf 6510092313) (lf 6420241640352802766872) (lf 6510092313) (lf 6510092313)) (node (lf 1466539) (lf 792724804284579878) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 7969786155846221561878) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797121270329483268) (lf 3539297) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90671650296583557193433100) (lf 12080234548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15637995717) (lf 8707502788712033533960) (lf 15637995717) (lf 15637995717)) (node (lf 7449927751) (lf 7305793448880598712356) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 13087719478) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477615) (lf 8264952088618760306734) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465358) (lf 1044953869933281288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 8781532975879558823974) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 98965710602256) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 747682759690207244) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 7674593210272011567118) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001695) (lf 7969885253729721565240) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 8264961083723387158552) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 972874286937866288) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 8781587010278994346006) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884133) (lf 16912449600) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143113) (lf 6493992579054663139336) (lf 15638143113) (lf 15638143113)) (node (lf 7449976939) (lf 7969930278730879074340) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (node (lf 11879678096) (lf 954862082686713908) (lf 11879678096) (lf 11879678096)) (node (lf 15101206673) (lf 6789140486433576091660) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461525) (lf 7231952435987167510576) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945346057) (lf 774698305040252944) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 747682759824424974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 1153051256509267982) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 9076770962947600744504) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583015338118) (lf 95668115193886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 1062957274601717828) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 6789149506826970382372) (lf 1892581) (lf 1892581))) (node (node (lf 783705509597364358) (lf 684626312694005776) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91277957943850287122169894) (lf 6715389548831227346974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 8707610875103090622472) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127639725) (lf 1108013062688784420) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 810731505810817156) (lf 918841537910636588) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 963886874261880896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 7969822179145682452492) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8707755012281399296048) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280507017) (lf 9297978747454954586128) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543157) (lf 936833944576983060) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 1044931880505704468) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 8707800059272789360708) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 9076770976141740277840) (lf 1335435)) (node (lf 999886538786652302) (lf 10201186328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516139) (lf 747687708499165220) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 7231862349700968775702) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 11745468587) (lf 98967723868206) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 1099008061853302892) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 9076590807967389319204) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 1134990677303123992) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651750) (lf 783720897457799212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 8707691939896383438856) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 7231952430489609371686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87421443301511) (lf 6346364587667236257808) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857884217955877012) (lf 936833943771676680) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 7305649321597894688782) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050138345532) (lf 9003074054247129382960) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 1071986469256413292) (lf 11074084997)) (node (lf 303139) (lf 783709902341521432) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 936839992360697894) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 7305739397988488773654) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 138550545711156) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382921) (lf 6789068426640514777096) (lf 14027382921) (lf 14027382921)) (node (lf 6912794663) (lf 8707745998485074772004) (lf 6912794663) (lf 6912794663))) (node (node (lf 936828446616682632) (lf 1597504) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 401453) (lf 1008901980485582894) (lf 401453) (lf 401453)) (node (lf 44535523155985) (lf 1071984263790706696) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 8781587019075087368230) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 9664315408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 891797947766325260) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 9076590795872761413646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577847519) (lf 9002902921859335503928) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682161262724) (lf 963853888912883736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228309023) (lf 1107982275759226928) (lf 4228309023) (lf 4228309023)) (node (lf 9445746397716005191888) (lf 8707836062781040951318) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 81605370651179753903570950) (lf 3506553) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488486564) (lf 123158993305676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874094915720) (lf 7969732104954111623176) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943819) (lf 9002947946860493013028) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 7717969971) (lf 8265096207105371308084) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 7969732107153134878732) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980628) (lf 8707691961886615994416) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972893717) (lf 783705504295010320) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 891797947900542990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 7969669061156398088212) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3449251) (lf 1099005864776204344) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1140924423) (lf 3440975) (lf 1140924423) (lf 1140924423)) (node (lf 3825524773) (lf 112160789856286) (lf 3825524773) (lf 3825524773)) (node (lf 1663171) (lf 127556637646918) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 7969741127546529169444) (lf 1876131) (lf 1876131))) (node (node (lf 1187857) (lf 711647910458277904) (lf 1187857) (lf 1187857)) (node (lf 97318524510375) (lf 9297969747952281223198) (lf 97318524510375) (lf 97318524510375)) (node (lf 59929625468997) (lf 6789194527430081380360) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307497500845) (lf 9076861023945032040484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087049461892) (lf 95668450885678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 1135030259721961536) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319301) (lf 1153029266142167052) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 7969930285327948841008) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119309428007061) (lf 1008885487811166224) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543129) (lf 738672804676984854) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 7674674278363839266836) (lf 680011) (lf 680011)) (node (lf 3211535) (lf 1108013064836268100) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p35967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1982385c7690cf61d8a384c70b0cf21c228bfc66309a619928bec5510c52149a417c8c9105d2dee3a4874b16f545ee14c82fa84c31acc1305179813a031a8bbc7370ec145d621784290c86088a8b9d10322e109ee232846904f545c632086609b9f118c1ea4dc59b9e3712849c15103753746849843c9b9715146e54dcf9b9e1e246e84dcb81ae1c5c6e5516fa04e405c3c48fc4a2db0274079516b813a032a8b4c7370ec9420e10790830c2d459e368827aa20711ec3138629093519a688191668ccf19a43018666908b236c4225167944a089c5435101a20208e411a8a1aa2cb190c3305163a2c608cc1168a10a2c7286c1138a7ca2c30274064515f842603228aec5610e85456e04e80f4a2b3091c1508024a2af0284277515585d21c7a8a9c6bf22a311d4253514f88ea0194254514d86c210f28a5c39f0821452609181151b09451e3c287831fa145160258178a28709143668692a28305642d8856aa27f1b340358276a27b019c0a149ed85da27824f5d13d13da1d1c4f5513d8e921d2c507513b91ca1fa2443d131110d448e434911991c61f9a832c29f0e3d23662bc88ed111f236c44748c58f2a41923efc6930e7a185a2bfc64b0f9d146e35487a10e061c1428d87bb0afe145428c87a10d521f7c24687688fbf084c10887a10dce1f7c3e78661099630b416690dd071a0e5462c8c69225217cc2378a1a8fbf113421d843904221c3412582dd06521cac46287df11b21f3c3a286610b9616143c983e1072e012c2f9817891af1b0436a451b8d521e84381870522321ef428d912f11ae0b44160843d0e76449246bc6a90f421c0c28d912f22321c143a286e70e1a448c2168437053e0b1438f86830ebe1d842c488d7072d44e622c8470a26f23b489ac78f11d31f7c46c48d787c2172c3c988d90fbe23143958335068e2a8a3eec8e90fba235c3c9513388e61222251c475094544c64718868a25f182430a851ea247146c3de91190d521e8438291230d520b5c21e873b07021d82891c2dd089a448c3b4479b8f2a1e6a6b5c115024604846b5512d83b6073c0f38ddc8a371eec88c86a90f421c0c38282d3018a143405e851b058e44b430b91170afa1d7a896c7bd04224494341868f0d22009436a912f00d6019c896512fa25e01e426e512f89ba01cc896c31d0e3d1e663ca8798a25726ac4d1818f133944a65fd81db038e2e8c0348c16a24f449c5c881c7171d449e0ed81cf17d144963af91238bda1f3a890c06909b9447e36a84e2a2331aa43d08703223218a43e7511d9e863e3413e8ee4a237077c2b98a70a2331eec33087ce8e730b0421e457f8f421aa428485150f76185c39c857f0ebd445e39c8616a22b1d6c3d7511382a205e2888c1a30c8e0892068c64908da1f22066c0cd001a034240fc465103d443e316848d0a3d4436322877d0f8d442e3ab87510d25442622586f30f3d441e45988b510ad08861078220a20b18943769064a20708d41178a10a20328941198ad4a1ff18c43d841818f5e1ec439b86a90d2505ee0bd800f030143f6121803f0d620e3412f47d780121f5c3ea50fb8dbe13ba258c07708fa16f436784b0a1db16f487650f99f1a3d743c38f98a1ef11ac3e550f5913e1fb2879c245078609e2878c4670f89162e2bf858b0c2d43be12286c704ed43b61e990d4a1d71a8c36a50e98e6e439e1e38780a1cb0da421e50e386c20f5a814cfc5202e1e1c81450e1803a06ea86fc151037d437623d8243009a009286dc55f0c2d436635585150935435e472880697cf2f9c30b50d58e6e1e02182c153087902a610980a885ff0c1417f843c913f22fc44f50d3814a03d23b3c3810d621cec3b350d1803a070a867c27b0d9a1b443e550cd8da209e2865c24504f543262a8866090f721ec47a88aaa18f05ac0b88024a18b1a243b050c38c5a1642860c47d096142fe23e86d3096142f631485510a3d42ee43087f791a21fda85cc8f510f542de45f8808a16b1cdc3af50b38c52147a858c8e510bd42be3698278912322ac440c8f511211f863f08880905b23ac41650ad912223d44734897916a225a449c7df112542ae44b88b5108d207643288a9103942a63188524a14f217c472889ca0b319d482c885ca14b083c10980f4a1471d24224879ca1431b64382509f853e0c7a84ec17509321662463c7e1118d426e2388415076142661ef9097886e0c9a84ac247049210f2849c1570049424614f82e2a11f13ac30b508d88a21c043d9508b840a0dec10447e58fca210c1d8508988ae22e2843d07108e142160788222a1070564110483d91d620f2840c47f0902185a83fc7710b9e18e483ec55d0b5941ee062825105c9418e8318730a0f3111422d83410dde41ca83bc36120eb0a7c226843ca0e71e541fb874908e21e6c838d06110a141be3ca844b0dde1cb446088c30fca1f7443d88e90f3e17dc82e48b986b60ec242cc1730415207e10781a1044103ee471881e81f303e400a80fa8fc71f8c42c483b8fc620ea3e9c7d3117219d241bc8c9106d41b617d88c1106323d4418506b82a20092834c20f0445419e2af8592a0cb1cb43cf90639186418647588e8a0bf019c07a480f91ea203a40ac8b5102941762fd8536a0b7113416f505991c622e282bc6890d02083c11081a303421e0282ac3370e2e1cba829c4e90a394146372843b0c2d) (ReplayFast.packedGroup 6 0x21c2336c66d21de0c1c3b9c1091b41145e28b850b0c2d1c662bb8ede8cdb048474940839db2020c34a873923fe3b848fe8e7d050a3a4c1438ea700ae1a54335807d1d8e19b48f986830d0a1c641438ea70cda1a542658eb90d363b7c8928ee28cdb3b8402b866d0cd63b6c34b86991dbe3ae42658ed72386168443888691152238c46987e70ee63b8402b83a30756480c7118087005637a41c781f1081947fe34a91e6a3fb1a548eb51fb8d363b7a8eec0592385476e362919ca38f0f2c1e8843ca33b1a5436a408381063b623f7c1d700aa471a244c1d70d7647d2041c0830d42122439cc6c50da9122604184a71dc21a8403e8ec700b21aec8f986850d021b1c3608e7d050e0a147538e9309121c6676b84db238621c443488a911c6208c3f387190812103c0e28087004e00ac8ce8de90a3205cc24d47199dae09041d1826d05d20d3c169919d23fd12261428e93050e3a9c77084890e320eac8fd4719a4061c62244c4cb1d7247341208ee10d76016423a86a118520e8c38c87ef05d2118c1368821104a2394426885f10e612241ee84f11c461c1c1dc82d10e71474635d847507ba16a443887731152234a3f7c1c518520d3c20882d105820d8421e83bf23f91c668e682411dba3b8435d805923a2021c3f887ef109a22a4439882322a61c6413651258f424492253c6a123cd020e04186c5094e3b5c8ee91db1dc1477625b8eb9005e3b5c8ee8e7d00ae0a1c753916910be23943f491ff83d2021a8eec6c5048a09e476b83c507a63a9c71181ed00aa475c35286a31d723b7c8e3c02f22771ea445dd13b010d129e26080839d8e016476d84a71d4e477473e82851d26471c34186770d821b0c76e86d711760714041920323fe48160f48ed6a407071420751ff9db61b0476e86bf048211d41d191ff10d621c447288a910be208c13682e905e636842658eb9091214046ae812b06a947fe36086c30d021a1434186bf08ea12a42cd84cb1d723b748a98ee107ba388c1d18ee30d7e090423a915710ca22a4411871704d9455e61491c9091217b432a865909e214048a0861722ae357245dcee10d7e090402c847523a23b5c8e1886b10d2239447188bb0fce19d40438733005e00ac76f8eb91bd216341c78764a3a33b8435f824100b211d48e680870fd21fc4472884d117621cc90251c7a3ba39f41428e9323a23b5c0f480592406477473e86bf240e01648ff84750fe2213443991f9238e12a2903c1e9074601648fa8e23078e480e77091c310d2238c3f391ff810e00bc75c86a50da947d602c84750b4612a4434886f11c622fc3f3880d23e9474676d91d1038a103c76d91d1038a47348ee8e7d0d7e090402c8475074647fc77086d50cfa19fc33c86a50d463ae476f87332406219445488bd104619d413686d72411480e7708edf0e660e8c73e86bf048211d476d8489091614042bb8d5d1bd2481c33a88bb11ca2084901826d2413455476e52079db630a436b8edd1dc6010c3de841106c20e1c1ef843d02a2027c01252058cea1db425452038d7e0904410826d05d20bcc6d09201813a04ac07b51ff878e47f60e78e22a3a347348ee8e7d0d7e016423a80870fd21fc43f787e711ca213445488e31176217c3ea88731046202c8a984a90b3647448fc87811dc20f748fdce2303f2103a8fcc67b0da9474612083a304da0ba48e88e23078e3b8436a86790d461c7c76f8edd0e661b5c33a51d1a3a205240a58de903fe474c2658eb9091214046ae91f7808605e28eec05908ea091436390f304f2388c1d183c51dc20f742d4886910de238c45f87e7101a477476b81d723eb021c0018194a3bb01648e681cf010d129e763805908ea0a1c1478e7d1d26091436382772382477418382e91dba368435b84a710d221b447188d10fce2004070800103ce021a8f9c6a10da947c636c8706a3df11ac21e51ed878a09e28f5c6d90e3d47a62cd85a31c46437e0f890dea3cf1b0c36a51a7a34e1c0a8f2c6a123ad478e39b87a10ebd45a6239802f09161ea42b991691dbe0e3c6f451db8f06476a8f0c2a7087944ee89d885ea3bf00bc3d45169805e122c3d4856d1dbe1a8c8b451c98bea15b48e451dda3820c1c76e852f1b41472624591c8a3b743ac76f51d98d46475e36386d4a3ab1b1c87951d38ada161c2458eb8a3a3064400482150132036407e8da0a39f091413c51cd805e47228e5c46d0c921f1a8e4c4cb1d71471e2cd8780a38b3b743da8ee2a38711d435d85a10951470618490eea37f11b48dec649044146ee1d1840ea373161c0bc51b7859e0afc21e51b5a16221aa8d9c2f31db946c64268872a35f22a441151ad838a08040fd8ed71bd2168c0a5919a8b67183428e45b18b6616c430b51ab878e3b828d4c705234f1a243af47a988e61a6c2b8848a8b8f1ea421e45c58b8a182c2e351a58bca468e2af85c2a3431cdc3578692a33f0f748ccd1990329467601680291ab9466e23a84a9032646661d0886e87bb1aec2d484a887b70f6c21883dca2d700ec094916aa32f016c10b8192a32b157c2ca519380b6026c004519191a220028c7c00b03750e8645f880c873b0e84215839ca31b189c8c5c63f0cc142be03c90aea31315443b151878c06070623387c6837b070400b81bca30b0fcc8c051838486011412c5181880a1004525476982a205da3b1c6270bda)) (q (ReplayFast.packedGroup 6 0x58c36a86a50d461c6475c40d999ba088c028807500e2036403a8e230e663b5c0388da104463b1c0848489081d202629791fb032512261d183c509123b82399c0751c46073c11191cd00e2368403a8e231d8e01440848475010e1fc4426887307ba3b841e2840e81b3368471186c719ba3b1c90881c50d8e47340ff8de90212052c04380d90b3616a477083c520b1088e3998ea719ba088c7638cdd10121b1c90848099d4e202403a822290171c7c344878090133a9c1438e7d1d4e388c0ea91cd08ea01440388da10212021c3f8884d10e60f743f7c193238a3b823eac6a123e11b5e36b91d283271adc297915081b31f9c471880b0fe2213443987e911ca1f5423a84a90326129433880d900110a4e344871e84470a1c73e414d8d4a1a8c75c87ef1dbd01fe76c807f19ba131411180ff00fe337476c8ec708ea1ccc8ca84d7012e3b5c267800f004e00f401d8eb91bd235742b9814d23aa0a4c73e80650d7e12a443588e510be2024243848b1dbe13c428086951db61b5434087030f423b8a0a6c07f19ba3b64111873301fe465404b803d1bd2133c75c84d71dae388c0e6814ca32b3b6403f8cdd04461ccc07f81c503ea0804267814d1d71088e03f8cdd1db213141115155848a42ba404c02700821ea475c4599807a025a2cac5950c0a1662206c46f14bd088e763807f19ba3b643998223038a103471191d51cfa135c2678ed71d72202404b803d03be37a2404c6bf00ca071423a809103be37a40a88293095221ac472885f1012357401a87a91dbe0e3c3b4480980ca04d40948e931b420bb48d8440d89ae074c76b42239db201fc66e87331d8e135c2678ed71d72088c0a681f5012e003c01e8de90ae626a414989ab232a157c35185910c060dd68f385be8527166c2d091ab037d053676b807f19ba3b1c23a8e2300c6168c0a686bf095221ac47288070526025c013803d06ea37a2149c5a308ea018c254886b11ca201c0fd8de9029600dc149414d9d8e3b5c71185a300c63b6403f8cdd08ea39f40a682450d8e09e40fd83a3078a37a4770814b233d088e76c807f19ba3b1c39984cf1d72135c76b8095240e357401a920d23aa39f435f840d1d2604bc9028edd0d821b5433c86a31dbe1ea48aa8222881b475473e86bf00ca357401a84750652050c909840d06da20241c791e91dbe12a48da87a890131afc0328d5d006a11d46f4857302ce28644048265117e285443780ed0952166c0de521380ca0f1c4328ee105de470c76e886b11ca217c3d48edf241f1a8c46b520d9db201fc66e8ec70e66133c75c92071aba00d4048809509ae3b5c23a8e2300c6168c0a686bf095221ac43788e5117e217c403880d0f523b7c4208de9071e10341d18a4f832a05240bb4841806a0dd60a582938ae6058a0a6cec71dae388c2d180631db201fc1f084751cfa0914363827907460f1477085c507ba21bc1498783117e20a476f880d11920654420814d02960dd46f4838f149d481e7638733012a135c76b813502523a4c6d0805f240e39f435f82ed1002388c8d8c40f10cb1afc12083a3078e09b477088252362470a111c6bf0482368402f84751852219442e88a911c6208c434826d22a612a48e183a30a5e166c7708edd037a1f043df82229003017c23a85a3042e12a48cd886d000e234440080dca40f368476b8ec71852091436390f304f2388c1e283bd0b46085c2e2821d1465464e35f8065048211d404d82ed23261f6c3ec87d5109a22a4472887310461ffc254826d031e0372902c065026a04bc6ae8da1013614bc17991ffa2a247ee07091f9a32221b2399c7331d4d476e36a916d8cf21c7a8b4c437063941668fc87809ba30ba41a8473389ae3b5c3c387891dc23b7c1bdc6c321d505f6216831c8107238c405407f9db2020c03f91db06f648140e2807f03ce3a9c08a81cf03b635747118de902a21b5c02184cb02fa3ae41c791fa8daf161c2c491fb1d7119b62dc83c703790dee763805900fe03fc03e8c2902423a4c3368e7d021204546d08d5d013a0dec8ff8ee122da46746e88e2286f70a1c7538ec700b230a41bd8ee122da388c0fc9213081d1af61e3840e86f7129c76d84cb0d323ae2040c38706f610f203fd207010203fc3368e7d04820a14749920d0d8a12dc75c807f1dc21af426081091b42027407b8ed71dc20c3c76e86d508e61a8c3508edf1db61ccc3d486d720b11dce1c7817a80ff483425b8eb90cda39f41428e93050e3a9c03f807d09823b5c8b488651152208c907877287770eec1e091b6a41f1304362824101fe4854174830b061e3b7435c91f904da0e8c204840f0f02483c2de908aa42b027407f80f6a41b19b473e82851d260a1c753808500fe03fc03e8c291d8e04246d0809d241a3b848b68e23242a48446e8c35706aa136c3428687059e0afc18580471ba148567638ee122da388c0fc840f1d8e3b848b68e231852484e1dc83bf241145b635f847504820eac2d483dd10e221bc45488bf10462034136819705d208548b6520d80fa1b0c90692118daa1a9426d520f98524822906c2851d260a1c753920b050a3a4c1438ea718524834204835506160d5c36190750e7e17ac3c0520b98520eec905520d850e3a9c207841106c20a147498c2924170f04904d1b706ad481e08a8d5ca4070c1c87751af8d0a1a1c01248d3a35e) (q (ReplayFast.packedGroup 6 0x3aaa337c66f226548468fc80dea41b19ac899520b8c92087a903c60d0cc148160359084a407168c2d28ed2a3eb222443051ed8c86087a18ccd5f1c4a026c18c51e98ca23b228f1c52d0a563b3a8d8d1b11d55475627580a8984f309c30b509988c642628e9c2171c4d474610b8e18a39b39ec75282831d2147266a984fb1cf1355e75184fb1aad47163938eaca3671c9477951b18f0e3bda8d6c7271de146ae1e98daca13b427474a51a1a146367c2968ecea3373a543938ee6a22f054484981bf22131194882c64320d1433e3938ecca15f044408e8d4aa14714ac2948da8a13b168474f50899d2e0a0c74050858612416636682769cfb0e8c0de4da18222049c6cc48f5a1023682475c6a92249239603a91168913041424448e380c6466a46dc795220923461078e7c9083077c42048c980c6474228dc6d90a3522fe12290ce917b00ec85748b580ce4162459c47b23410f7623a83dc91531e54884424f8c5a427211fc23f049d12162398484890f11cc24348a787c6422210cc20d043109b6120826c895311d425448a588d2421242dc79521451e763ca879c894b11d4252479f8f2a1e7a424c85b1091205e42d8816914722d44514883916a22ca43cc8b51105213645a88788fb721343ed4805909a20123fdc84d0ff51fc642687f08fb322a43ec4877919221da414c8c9105120fe46d883e8fa323ac3e8487591d621d2450c8f51141210e47a8842903722fc40d488991a2222240cc8d110311fd647287f48013238c0044675917a19d2300c8a50c01228645086009147229c30047d191461802004c7d100111f663ec80088fb71f6c00451a98f421aa48d4519f8d7e019429591508327017c0c9518d8bc2463213dc24504f509861218260a27f091489f5141890245028a9c06522a544461079110a1f711fc87d50d988f64362879c07521e50576108815c8557091c1554277848a09da13ac24504e913be23f84ee84bf090c12f425b8486096a12ec24304b909ce1228272893711ec24d436b84920daa2b5c4810ad509661218258843f083c10f4225841e089210ec20f04390f4e03a83d2a33301d48ea519380e2480a886c46722194236318908ca2cf017c0328d96a2af10dc21983d6a23300943428276a22f09140de80ed04e5439e2af85bea19b066401250af826a025a83bc0e500490b9e10a80e285c30b8421682e6901b203445f8802a0b304bc04b4ee380da4302770c2db08793b7e36c87029dbb0d5483a83569db7118c83b4319842e037a13cc06b048a44fc3668313063209e276cc06b1045209642688249daf13ac291427984f23b1e1db843c9d7304bc07a4e93812e003407b43d3848a0f4c8664e7d848a09ec10e4e23848a0f1436882749bd3091413c8277076e0bfa411c24510452236475888c90cb11d44324da1a22e185c0ac856a9abb00740bf4cdd80f242fa245c473091530a61e1840e90e301d412283d322cd21a635491e290bf091442f48658b4612a242fc3c3215d212e03990c090471b448f648018db6185a3fed1190ff91fbe3d087028cdb052c0e68194884f08540dd43bb91c61ff2111c1f90cd9053600e80fc800f001c0c840d991ea212c213407f9db201fc06c80731b4201b466e80771c461b142608ed70daa04240a640d980fe014476c8ec708ea088c06c806900d6019c7118e7d1b421afc1dd84d71dae168c254886f117e203410b81d32376065a38cc1d3100112260a5803123250eee10b91ac81b33b6403f822319ba036473e8ec70e320eec1428e93091201bc02881db1bd21fbc20748078d021b523f7c3a3077e0ee46d086bf048230a42088387087a1fbc1368825109a21cc0c98edd0d820c0c370871e8fdf30a41748355069e46dc09f46d7889a0e7a244c3bb00de368438c80d91cfa337411180510036122408486d710d2238c3f38ed719ba3b1c043802f1d721a9420788d72366219236bced71d8e470c76f44899d8e47342448109010d12268e686bf08ea1fa43f888e5109a217c439819309523b742cd86c1050a3a4c36a86950cf619e435286a123921c7c75c8edb0c820c348ab90e70f8d0eee66e8e23039e03647118ec71cfa1afc120847500a20eec76b85a3095221c4454882309123a4c36b80ff23311b5e76386bf1dae3b8c66e4489850a33721ddc0d900f6388c7638e7d0d7e090423a8051091203fc1dd8ee10b520f741d5887110de22a445f8823101a09b40cb82e9042a03e21ddccdd0912048474981151aba03fc06c807b0e323b1c73e86bf044611d40288c290dae166c25488711152208c207824107460eec6e8826c8daf088c0058c290e660eec8bc448999ba473471187191d8e11d4028800b002e021c3f487f111ca213442f880710e60f7477084891bd21b5c0bc4719838a3b1c66e822300a21c6403781f903e2368476b8de9021200ac04387f1109a21cc8e187ee8e333b1c06c8e7d0d7e090466e822308ea014471187191dae168c25488711152208c82c80ff02423a4c8cccea71dc20eac136919585d20d5282cccdd1d8e1afc76b81c51dc747d41d58edf9dc23a9e36192108e33388c0e28475239a07fc6f4814b0e32021c14281151d2635747538ee10b520f741d591989d4f03fc90585eb0e671b0c82c471983fe37a471181c508ea1fa43f888e5109a201c43983dd1dc21226361814b239a) (ReplayFast.packedGroup 6 0x21bc44f85df0ae636742678da48b3b1e243c38da51b560dec6d64319898a3692004c07f0012131418c8e7b0a56133c73c84d71cfe0444328859d026a47246a9809b006a1fea2cec82700fe002426b83191cfe04442628e7b0a561674928482780fe002426b83191cfe04442628e7b0a56025427bca090b46168470c8e8903ea1b0c73b878921d63a1a1edca090b46486c6ec86c31c5a1b5218cc05d0012133c26b807f1ab614ac8cf886b10da42c43fa919106320f6c75d81111ba204d46af809b006a493a1edc31900fe356c00484cf07b604d432880ff233e21cc412886d23221afc295805d24b213dc41384fb09f2358c35088d71aca0bcc8dd826c904f01746ac809b09fa038475f82f30d42235c76044f79aae359a1edc31900fe356c2958009099e13142ce83db022201fc2ce84cf00fa13dc4d543db80fe467c43688890a560f6c6b3459d80d2222c45e90ae863301fc6ad919f10da464443587f5216214ac02e8009099e135c04a80930b3a3aec08892551c4a0c6410b80e301be0bcc04c80011dd2032c924459d812a071403f8d5b233e21bc1d0852b0012133c03e8d4f03ea07ec6f1811109ef0f84194926500fe496427b84f3052a209c50485a30b3e16745ff8c031141378e70f8de50b46052c8cb4d4f812a01fc6ad919f10da22242958009099e13146b38de307b7353c088807f0a5638bc1ed924d1c390f6e03f919f10e6209435f852b00ba499492c84f907de09b417482f306a2201416983db1e021ed477d4d4f80fe42bc6a74de3812a133c6b381ef00fe044403f919f10d642c42958e2f1d86378c7598573006e1b0c8ce848a9d8701fc2958ec307de27ca761d19f10e6209435f805d074646541364e2f8b4228226b3cea30f121e1c761837b1d89355e27d84f91aae358c3c386a123ce359a6adc05d0012133c26284d700fe3b2475b81111c5e3a947698ed5011604d46ad809b006a13ec92390df1c42488410b91e30d82235c34a867922661c7c42e82e90776037286fd09321be0efc91a4ed5822247a4764924b24893b4e26284d71d9238bc752807f022202540fa8e21042e486429691e311ae1a8c76887831da938be3c487871da20dec7694805a47238ba120c06d2459002603f8009100a48cc1208e8100be01fc295919f10d621b485891911dca133475e91d30222038c06f925f05d20bcc00081351de648c4920856d1de217d427c864b24b10906295809524c247441205261812a071402f852b233e21bc1d0926103fa080471391d31bda3aac0a583a5032149867128111042e4862919c00913592016004880524c626b677284c31d9520160fb8ee4801326b492d800924463a0403f85cb0906136403688bd215e48b402e8804a44701fc2e5848309b201b4916809500fe474c120c111243100262e589ad24b6120c26c806d00fe488c9168e8100ba090445e8008a447172c4d6925b090613640fa9232935b01fc2959261244626b470c92698b46499e0e98a68935b017c03f852b233e21b48c889ad01fe04d492fd1d31ac2026c06f49ad80fe14ac08892651c4e474c0e989aca44701fc295809524463864088924ca447071403f88e303f6497a471c49d2446389c8e98ded0b46052c47152658ba62822930d26124c73a0403f8069117a42bc02f852b08ea09048cf886d10e64644018526180fe07d4740925fa362017c24e9223233e21cc4128eab07de3be413687b505e63bca92ec4b91d95496e76584b91d7949668a988870a9d49469268e189bd715cc2434dd1822237ac00580691c4a0c6410b80df000237426f5c8bd012e357c01e92511bd5495e2b68178a22f445c5355255822207bc6f5803724a2357c6e8ceef24a613e40658ee701320b4c6e880e0a4a744cc24386990d3615b47738eeb05a646a2928c0370222026c927c4fb0165353e6a7924d8b4628226a7cd4f0ca213ec2a749aba49a387c0e985a313554936034888aa497492c45e52459ab613ec04d81071d9247a49239245007a025c925c0691c42074c10b89aca48b356c083809b09f6491c01a805d248a478c0f78e21042e492442e886107761fdc06e80b505d20ab41a85249a26627d634a88d687b70f6c90189f4a48f356c01a8de70ae602cc85d8486a48b356c04d81070ff5490e233843ca4830b4c1a84b6b9622061c5b5403180d222f46b0809b01be08540dd9093029237b401887da935b26b48f6899ca443172c03f8e21042e488291cd2391c5520166b091d3013613ec32880df100a153a91fc38f0b1d00260048d609117025c00781bb037e11948348a09134e190c2ea8a0a8ff7153c05987fb1115002601a80090ada15cc6f6923d807a444a004c473020e026c27d800910ba121a213c6cb218100261dd800901be0524213523b8c4e16420c6c18d0fad36be3da8daea4731ed4718523788da48d632490689dab3b4c76a8ecea46712c48d85231890e122c27884f90d2a3bc416991f0a45f18a428e40cb89e213e406582d31dcd48b629690c10d963bca76ac7b51da948ae34d848aa4533a542d28e9ea44f10a41ef52258c1a1992911c6bf1d952016402888aa4433b248f481d314d647b4517521f843a119423482729c5b1a943518e1f1c5a487601b87a8a43738942d08e2ea433482c4e7521780d61b1c4685215848a1b348e7802524270d9c0ae5089a112)))) (q (q (ReplayFast.packedGroup 6 0x9e65ea806b0d9a09e48e783a30cda364401e838703a6293a206c0010632367c1b48d930712368c2d1807f00120b9c6cd81d9081a428c534440d9b3648142068d98871300043fd43698002002441383d31b5a36948cc87871b350b9e000882700020b9c6c980950632367c004807f0b46282485192051b320d1c4fe42e7800200240fb81f507a6368c6cd87871b590b1e16386dd103108f6278870283fb017c0c982f123f5038e1b0839681971b4413b405d86d24572018c2a70d25000600480011db2017402f807f0a5601ac088803109ae1b1c8cc8277242e0ba407191c1019607f44369151094a1dbc90d85a31dd907f603586c704ee0ba48cc81112322300a071c07f0a5608f477681971c4900c600080310402002476c807f00ba01ac77b811100be14ac35d915110da4644071921f032e389a071c3c304e606f417482e680633b94018807f022200240008ed900ba14ac6168ef701c61e0c2d082791dea28241c480950821038e8d98e96806300240008ed900fe0174295806b00623bb40718e25243e065e10b85a91621038e0fa8c2880630024000807f02223b6477b805d00be01fc29584752386168443688731412265c8c88095026a00c492f400180fe0174004806b01c6135c36384cf04ee473c17483a3000207f43b583d3243e19bc3868d4f23360444295878500be07ac40282170b4613dc40681968cdf0ba403f852b047a3aa474a8e2508de085c584423da3e608f20fec00900ba038c26b84cf00021b1c03f81fd1a9e466c6a7866f0f0b4714746466f8f121e1c8758f0683fb002402e80e309ae133c000807f022214ac0fe8ee90e4a3a520fec1fd1d1a1c9475741fd8f0e07ac74f846f13f2025452d400180d61b1c13b82e900fe044484291f303fa0f4c000823d822214ac11e886d232213dc71587211c5108f602f8193094a168c71541fd8d8e47cc035908503fa3abc3908eac83fb07f4776878923b23c1a0fec78700033bbc0008eba81c701fc088805d00be14ac004806b047a13343378eab1d7a3a5c3c28ef70da20f4c13b91cf1c4e474c17483a303a2038c3ff8803232242c41d0886d032245440a48003029619ac6f6848b007a07f492b47858f0a01fa337c00900d6017411e84cd00fe044402f852b08ea42147558ebd1de6064c435886d10e642c48c8866f080a269c0fb91d3243108f603f81110a56234477291b10ca21b441e9827705d23aac74b846f047923468428ee523621b441e9827705d23bcc71386b70e311e163c288e28197017c74f8e1b09ee47e41ee4099910e4542000c06b0d8e09dc174805f0a560ca4468819310d621b4858919101c20264000809b1abe00ec09a80cb24a508f671391d303a213dc11e881b100526b63d2870a8cdf025409a925f1ac200c401a84fb0cdd234674a90851dd1222e17484f6904b163424d43db8d021c0a02ec05d07b5206604f82aa80bb002418c8ecb0d8e017440c888b1d492066363806b23323b64412405d8012017418c8ecb0d8e133c2e58329038a025440c888b8f1243ac76848199d4a46640fd8818904b3884468821703a6480c51944f780b6222a1edc3db1d96135c76443db89861314772405d801201ac02e800900d601fc84283191d963b3c363872123e63b3218cc00900d642fa02ed0bf1d21002603f805d0012366439387251b4a369c6a78da880bb002402e8e751d0201fc39387251d06353c742405d80fe0024088805d063213dc26b84cf135a017c8cf8873104a1afc176852b10da46441ed8c0381c61c9c3928c03042e353c7144c03842e38aa4d6d19f10e620944369191022214ac74a8e8f0ca2496427c8e99135a49a470d49ad8d7e017c1ed82e905e63a6c4d5c6c123d513de02e807f233e21cc412886d23221afc088805f0a560c6427b82ed01c60f6c8e944f780123a5a1edc4f701c5090634c809b006a0acc05a90bb2265017602e8e7b098a3a0202ec319001201fc02e84d7098a3b24748824107b64882120c0090632017426b84c5239a3a4476484cf00d209040ef90df1bcd090603f824107b7478c6a790ce848301fc8f491171d6e3b2403f91e91bce15cc5358a670c4e1d8c305859080bb26b402e807f001204442e583db24ba136412086511d2e389c8e982ed03a6038c401881b068e08f21edc3db00120c6474b840f00fe0f1c77b878311c73bd477c91ad0a3646ca27bc2151cfa09b21edc00921110c6604a807f02220c641ed84d7098a39fc73d852b09ed0f6e740831980fe00240888095038a017418c820103ea07ec47184c5099e2064295919f10da46444d5807f233e21ac858852b07b5206603f81111c4247a47648e911bce3adc10b8573006e48648f18d4f1d9a13e4243834710c2206411e48e3863207ec0fa81c500fe300c471926098070c641008ee5063207d4911925a863301fc0048111012a422426b84c5099e473429583191806194474a82831d51300e03f9259141213e460182830e4a3ab47578d4f8d42235a601d09d17ff129c74c49ab9d2a3894176888b842e038a18cce8f05063a8a004c0090632209e6d187fb89ae369218cc0091b2e01fc32883191b3e459c2ce8d9b0ff6209c6c985a303a6288a413c65100d222f46a590af1b4a133c6ce84fb24b2428c46b86a31b561e0c6d78dac8ff71afc0e281f503f6364c6c885a30952) (ReplayFast.packedGroup 6 0x352e03a88049807281473481c519420de421e8a3b877e103a502c0611a8e07540e48fe70716385a420c0611a8e00a451d9015108237540298101010e1fa43f387f5077641040308d470202026c0298a051dfe0a047a9807921de0ba45b9c0e10a5a1fea502c0611a8e00a4353825d055a02d425b900309f61fea420c0611a8e00a48208841140a3e84817919302323d4c1408057050e3bfc0438fe70d4e1fa412f90b1071a413c25b84c120061ea481e4a4f8da609da51dc0611a8e1ff481788031baa28148204a33857a10f2502c0611a8e32844208fa10266464c7a98281050e3bfc7f386a704be097416482bd06f210f41858354908301846a38ca1050a0a2c7a98eff00e22012401c029020220323fec6b700b200a4294811910064542003c0611a8e210477f82811ea60a2c7d09041051a3f9c016800689ef1ff4043400780c2351c8c98dd500a6466473486c7209a04240e78217140a0ba427b91cf0746001c504c7e7010d28168cc8e6900c2351c0e791931baa04248778079202a37540308d47101b014c406471980c2073c6a344f7a09a464c6ea8079202a14bc35b80611a8e466473482e90e3240bc086819310da464427b471980c2351c268903d02121c62420c0611a8e21047a982851f42410416580b09083410440dc6a723ad20360c98803a246021a031c38500c5018640180608ff31ac412f406180c241023b9c6030b851b76226909080c3131403042d581860e2211dc17320cd06460ce815c81631a9c12e4061901a1b74030808b01623bfc01f81911f42328429c84d9100a1a9c7a9825f04760a0c7f3423b8dba400c030809501623bfc81e90fd0716413c70b85950aee077c51040b18dba0b5202dc21701360abc019805b01621fcc3fc83bb10360374198823a85ab410426a82d51cd240f480181d303223e8413e8f5300d6410436391cf074609dc17482891fce00e434f8061205e1dcc6ea8129012a21023b9d03d03a6018407f8217000e2174413848b0f52385c2b6904f03f61dca003c05b0776020c00380dc91c7182c33048418a72400c1258fa11b1a0b841c482af09f628ea16ac19105aa3e823fdc4bd205d01863fd8060904f15cc24547fb80d206447d08ca105aa3bfc01f88e31fce0a0c42042d584fa0a248208f5323323f9a030c0611465018e16a825880c3018481e90411cd2375426a87fb205d01865028d8d007639a481e81911f42019c04b80631ea6018441390150b461afc254886b21620a0c7f381fb1c2e09f477f904121fa133c827921d2005018e5198067001241345028d8d007639a481e8ca100c6168c35b84a910d642c482084cf100a400c77f869f007244cc2789160940b28cc81e8e69141212742d185c5208202ac26784d5200640bc1c484fb140928260c8811b1f4121068208f53100b1b1c3538785a39e09dc12f8edb04b91676359825e832328247a99205209a01ac2ce8dd5104e405402f81930a5e21b48c881911b1a026c402902f020e21020c8c8050dba06421d0c6b304b90646413859d14123d4c902806b117a37548269015032621ac85887851c2e400c01b8a4f032239a40fb903d09b215cc8fe848a832316746ea8a091ea648148268827202a064c43783a10f0a385c0a58190949f28247a9806b0746473c36390408323071402f8217032128ce41390149413200c81e87851c2e16746ea9041099e400c01b857309aa13148179015233e21ac858848b090e1a5434f84fb1dfe363401f89fd85960972471c06903ea025a468c03f04b1219603580968f0b1e1481e880389ae41023c2c03d100639a403481ef012e16746ea88031cd2209c80a805f00d203fc09d8135205e3634328852b01361e147a99205209a064c43691911083038417490ef20811e16295925909f61e12413c4c52081200e401880da05e201626a9040900716746ea904110061fec40248038b3a37540888217026a363404d8803100b131480a480380b614ac2d1921109491fee08881830b96127429585a30b8a28222cec59d0f0b400c36ec4cf2081167609780670dba3f9c3c28f530ff6025c10081f5207a39a42ce886b2082131480a86bf05cd167636e8fe700ce04bc3fd809703ea39a4100903d03f6385c85890d70b3a21046c647fb8f0a3d4c0978067001a009c01f803d1dfe385c34f904109ae131426a903d202a40bc2b9848b10ba44c48a9852901ee0c3c8264785a326410236ec6dd1dfe4104033812f007e025c24184d7098a1354353903d202a40bc12e825f05960db46c6838909f61e1470b81ef1cd2171408e85a314091e1601a81c50ae60da4337c66f10c51b7613f904123263d4a337d0b702cd167601b8573090e122c278869f22d60b2c77f452780ce025a290c2cb018d1036187920087131484303852686d300dc6f5431986361b34865427982a241dc849400986364162000c00900d6000413c90bf1b3d09e613c8001001201ac03f83190ff6368c1b490a30712364c2d1921f162208b45b9438983ea16746cd4369a40a368218cc27901fe0004004806b00fe025c0138041007600f46ce8d4b1b2213ec08f8d99210a36a485186b71b4a135c6d18573090e217489884a305ce16848d58d9285cf018c43242798002002403f83191b3e0b9c1b48d9300c60e246d185a3081a3b646d683dd10de0e8413c90a324cd)) (q (ReplayFast.packedGroup 6 0x25c4622926d24df09f4617526d8cfa0972935c13101e525c630a82110c12084c122802508f619f42928971178e49ac12e8c2ea4d711ec63b82af12ee13ec6438c93051613545d249718c12185423d852512e20ac44bb926b178a19f446b526b8cfa11ec28088d718e925c633e847b12e20acc4bb850104ba30924b8c25d176925be108821312e225bc012526985622ed288ac62f089e4452933c6d300f21e12918c239246149961c6825aa4c71aac354858ea4c32114429525f8dbe185a92ec237133506ce0d681b30049496e2af85e30b21496623d847f0a39495e30e8504a4ab1d4c3ac8692a4a7119432381b50441494634186770ec9492e27184db0d8a4302924c46503420872923c6470346087a922c64703460882920c4650362087291cc6110c1a170a919c9bb246308bc53e509d8f2a4272916c6db09dd0c9632287c686430c9421983209153187471288a8a4570cfc39852238aba228284ed09d0f3d47a63be91e8a443034c10c521fa2ae0c7a2b7c56f1141487623587c8a437110c1a08470a43318ac32087cd0cc920fe3a4844b0dde1e6c47688ef107e20bc8dd52178c7e17a4330521186b6204a901c6d104e9480630f885aa3fb01c413951fb8532036c17d51f9a32a23b28f4c1a907b10dde223824d07f60dda8f1c70d11b54766356825ca3a7036c6d7c2fb1b5e14da8e8c6250f3d473639e856aa393036c40951c580ea09ca8e1c6ad04b5205640a8838a383099417a51bb867e093415c91b5884a0dc28d9c8ef2363231c39551ad8c36176432951ab85320cbc15d519f8c4a22a2282c4e70a0946763a3878ea33715742e785aca32f19043e55195911e15ea8b5c1830b59448e1378dcea22f23543c84eef8c56114432087cd08ce1ec43e387c90dee3bba87dc5550c521982867c0bf219d437e14f834d08d60c8a767c3f31d9d433e05c8024a1970d841cd50bb8c1a148a85bc88f09ca15e4241851ea15f0d1c7ae44f389e615e2851c8e7101e086284ec8a311e141de421906b8ee2229a827d0870f39413623590749b5b188c3c78dad0f394106376903d88e241c43cf502f8c563e8280ac79f1b56140a801c0c3028d3f9e27385029f4319043e6866286e70d6c22483729027117c31d818f0ee208641d8884510253d4e36682749e0f42e429b4eff80e20c8a77bc53d20a93bce312879c9ddf1b240c04eed8f9a199a774c6410aaa198276ac56302b93b4e1408f129da31f8c4704ecf868e11c2766c71720893b2631e8ec581b60862761c6ad04bd0dce1b9883f11da1e7275fc3490e613aee3768eb3a0c61e62744c55f0b813a1631f85e90cc539f627385369cf7481c2914e6982e60e6a717c3ad042e0bf2716c0710049367e33d8d9e9c57152c46d4e2980ce03f2712c8f11c43220c3294e1f81860b8a70ec62310b538661c7870a9c2f190c40f4dd988d237626f5c39f086e0b7a6f4c43305bd379e31187470f3915f62be86169bcb182c2c74de386b603626ecc0ed220937562f786270cc5374607683229b5f20ec4424dad91d223b26d5c84d11e136a6358825a9b4f23a43c94da58e8e40ea6d1c4ef0c2d368616e82a30e05367e34487029b3b16243854259809209626cdc6a704b526860f79092933b269c4d080db1339364e01f825c9b2301bc8354d8d88ce46f26b3c15306d50c660388318829b01bc0a681c280c315142a580609acb19043e34d638aee48aa004c07100110a4e34182929a8f1acc026825c800f001c8204061a26646d48a940078ce23d4c0308d47000e0a0477f48278092209a003cd61000d19c682080611a8e19c47d080071ac20a2c77f473b8e760daa6b0c6a711ad357e021817e8f0b1acc02687849ab709dc76d91ce9ab31acc026849a9aaf028487d4d538dc20aaa338c00706121b348b6904111ae001a0c6d151094a037c338818c9a9705542b54c038d1219e43b2414b860e052a5b9c049072a1fe2502c38d04bd210618392008a2314448b048278d4e200e1c5825e8ff71a7c89947198d4e1b52167c4e90dc906561b083d8829704cc1a84007a09a01846a38ca1000e002c01390410296363402380450086400c77f8e1705020a2c146869f1ea63e847f386c7232637a48cc8dd5059e39a40298719032a40bc0868087101a1fa480a90b1104e300a0cac13906ad052e8208027001601846a387fb1f420a14147828b022e3d4c7f38eff0d8e46640268049239e39a48018e17074601540e4814b010e1fa43f390b101060654401902f097a40542d184d12079200e0308d470ffa281480a47fba082009c005800d00c2351c4208f5305020a1c77f8fe7009a01248018e170ff640545b98803205e076c3fe480390823d4c3fd90150d7201846a3805709a240f40f18803010e37543f487e7026642c407d87a9209e0e3407b82e904da0e8c2044b7380c204546a347fb80c2351c5b981190ff52dce6a580611a8e015c5b980869a9701846a381e31807130481e4b738fd242c4502c4bd205e130427d8369207921060308d47232643bc6ea82e900a6026c0808809202a210404387e707762dca420c0611a8e300c0308d47233213047f381ed2079001e82680071b1a01846a388412082281477f8281051a3d4c7f391991807073c7344a0580c2351c65086a704be09742268a051cd2352c7a98287050a3f9c7d082bd1805) (q (ReplayFast.packedGroup 6 0x19b65cd8ba70d4210ec21a86090c2619b48eb8b95063e0bbc3399265104e2ea45c785970aee0cfc5914673975a1e8421784391b3625c4024839a8cdb1a8436a86c724e5020e0028d4f0105037601680291769020e002808304822e8c36c828505160a3c6218c2d18d2091436686ad12e2414400986928107090421d8211085e084c16e90dd25264a445e28c750052045c06e8c8f050a0a3c94a8c4318d232643668009239e43cc5f183a3182e014c0eb85a5010e1fa43f390b101061ea43368c9716e62fea06ec2130422437463a80dd0d9a4a0206ec4bb18fe0164239811700524a5c64c8285051e310c634800904ee473c8798be305d20e8c60b809b07ba21ac436887323221fc406e8087030a232433987d6a52f1ed464d5295850a0a3c621882318d14a463608005085e10ec94882dca5270014217843b05ba2e8c36092918d5a1b52947c125022e2f02946c10b022e2eba945c147214907f604d81050a5e07f2944c05909512fbe108804902f1247636c91428483090462c491b8b96084430486130426314491f8bef0b2215cc0e6891d1236009291fc2110c12184c0bc923f02ed4a1e2e190c0a50b1a0438352838422083c2db81baa4d3094416e424184820ac48d7d1f30009259e28f87068563084410991ae848300145dc8241172e1a8415886d4856b0bcc61b42b1887610d436086c70d8a317461b831f18a6015c158926d17b2026c17988088483090415a84d718ad0ad6628803d17de2ee430486130b9615cc2c884d518aa44bc27d8ada848300145dc843b085e013416e84cb04810ac6109820f01fe04040798bd88483012c5f78041172e315c0f18041172e1a8424884c7096e315462987fd23e23172002c43b085e0b8c158824118b62ee40028c51056a132c62c42b580822e5c62b804d18420ad43078613051a0a0462c8c4d186e208c8cc8c5f0b8630242d28a98800b09045dc8c5b05621a642808967056a308401f8b97004e44cc43088670fee1fc49348115010e0014059526980922fbc01f81db172d25e6358926492cf182430a84830a4a09045dc8c5b0a0210bc21d82e315250ace45d913284830ac4217843b05c618543048241178e0acc2928c7712ce2e9401f9269012225a4643897789aa324a4b4c11f09f6276202dc1c700b5259e1208c93051630bc353828523ae3112159c041174a01341458c2e84830ac4217843b05c61854304824112ce0acc4b480410a4a02444bb928318e225e408f89d8a507135463a527d8136041405a496985620904217843b05c6259c93e86150c124a0c24185010a4a25a2941cb9b098e2e8a4b4c2b1048210bc21d82e312d2259a93ec2b3085e10ec17186150c12148c5cf84fd023e49f2597c4d11745259e30a86091716010401f803d0a4a49a45e284d512f2135c5d88bbd0c12184c5e185910ae62cba120c24112ce2f143608bc505161c645da4c338426083c07e831b050a2eda120c967056230cc1208be324da0c6c940c285188509061208c75009a49fe1458c2c8483045c120527d828e2762619c28b186549ee393807e986730cc03e92731ac2259a619c28f12ce1b0408b82b30e3230ca120c501048130ce004807d1846208c61a927b09a2483c6158783186549ee217843b05c618543048523028201fc27e89d8a0a310e4309882324f9259e1588011002610bc21d82e30c2a183c21a86090872184c8288967063e49ec145828f0e4630c464a8c6d0d4e1b1c411869324fb49943a1527b885e10ec17182b10e4618543048bc9174e0acc020852518f2140454951198422083c0e281e10392308c60083c30371259e88c872312cd2fae0258beaa4d7084c107926a92cf30c413e8966a4f303f45f35119885e10ec17186150422182410990dd0a4a1c8c63c8bc912ef14044b4c2b31525259e62390ef19290ac6217843b05c625c44b3842f08760b8c1088435042625dc1588969063e09140129269125525be1458ba492d349a4108821312de25a464e82ef188a091488c496992de084c10780fd0422084c93b8245004a11ec4b45269a4f249a45e342b192ee259c217843b05c6185410884350c12084c292847b004a091418f926d24ee25bc93c82b1178d49e615782b3185d49de93b82f105da311a93bc6150c1e18243098bd705de2f9a936c213041e03f24bbc967085e10ec1718615042210d43048213041e316c5dc8c5d184249dc15a852508f60094122831f186e25bc17980fd17b1259e217843b05c6185410886090426259c62d8bb912ee308493b852324da149293bcc21056a0844109897509fa140462a8c5124db11ec0128245186e13244bdc281172d25de217843b05c625c2158cbb7175e2ed417682b112dd25c6108821312ed259e936842f08760b8c108821312ce0ac415989771769259e936842f08760b8c4b886150422182410992770a4a259c4ba897924de49cc4bbc25d048619f401249758422084c4ba8977004925e64bc84fd09f22ef24bccbc10a0231c24b3c43b042210d4109820f063a25bc4b4802512f2259c93c897492d3083c4bd897712d249e606d8bdd0a022eba93bc42f08760b8c4b882110426437493ad271099e49ce939827d05162e52939cc1f050a2e4a938cc2d04fa310a937c131214949b6217843b05c625c41088213188a49b4012824324dd49b6217843b05c6) (ReplayFast.packedGroup 6 0x13ec335894a931311f4501894a92d31854304851f068e2622336c241010607f44ba89910c2a182412282230a3e001421d842f05ba278c5e289690cda31e2501cc6f0a5231e24f1c2110426009433e868b0e0d2646156897113c626424b8c03f12e1278e5e282af0e4a30c24c8cbc1055e01fa4bac1fd0d8e46ba4b3c20f0fef24944af8231127d088e108821308f6010401241fd848207f411180830c2a183c304861324e2131461e827d184d07f6111824112ce10d421d89e3063a18543fb842f04460b740fe80830482182493a851f140613ec4ba8991055e25a604889689323047c60f916717aa1afc295809b05da47fa4bac211042600944ba8991055e14ac5ea4a03984a2f7461d82af0a560bb459049e3844609044f19271000a10bc21d822305ba020c3eac7d5099e44ba4f1c43b086a2ea24b3cbb704fa2ed23fbc42f0876088c16e80050c2a182423d867d0d16259a339c52b05da260a111c1fd0426084486e86150c12147c1218083007e00941208005044619cc26b8bc48ce7183c3048bc30cc219444af422384260844121803f004a43743568223187600fc30486130ce643f463d825f07162fcc2cb89510aea31d426b8c728ce70a0c630422389f625120fecc3f0106090410886090c26084c13e8283190a01fc632824321ba00fc41390fd004a31c45fb8c8d0b2e15dc4a84083848210ec21a8213041e020c0fe8223173e31f4947867319121fdc18f8c3f01fa0bbc0a08be10a5e27823fbc241010607f45a086c70ce610ec21a827725160c8a339c0050482020c0fe8d4f1681088e111867312fa14f43fb466b8cd62efa4bec2110426037486e89e28fef19cc0fe87f7177e0904041928f044613c40028b410d4210bc304897d0d6a1adc35f86bb17922edc5e686d9186609143da8703028224140c0497d80b24544142828b051e21cc5db8bb517761fc44139199010e2ec40e48bb28fef090404181fd1682088c27d87f7000a09043928d4f18f11fde33982410106088c27881fd1682001421d8211085e084c86e82dd0faa1c941458c308ce7088c2788241010607f45a08005087608442178213171613ec5cd90dd05ba1f545014223800a090404181fd1682088c6a78a0284470904041800503fa2d043508223050a475c5db466b8a522f22111c24105162d24014824101064a3c0fe8b410c2a10ec108842f0c1e1824309821304460b746138059051e49cc3398b8f048a466441188731802172461a87f10b52021c4be8b31223200945f5912e84470904041800503fa2d043508223050a475c61e422381062d240148241251e088c43587f5016d088e0418b4904824a3c0fe8b41000a0a3c02c821304224374014866b044647943fb915322a2483461d47f78a5214ac6a786150876183c21a86090c26084c107831f24f1088e413805910ce1fc4043828523ca0714108820f17da07240f18c051882088c0dd8c490b361aec944466b80b2084c10890dd005231841428c3920a21fa4043866b10c21fdc93e8bdb00121c94636466b838a084c10890dd18c2083c89984870cd615b49448bef0b362fc40dd81c91819414685887f5226649f43358bdb22a200242948c6c971f185430786090c26309c611805924e646644118c0107ba30d25a4c33f04812d065d1821104260a2c61690dd09b907f60418241168232140fe8725192907f6120808316822e8c9478c85178a07f430a86091692147c63a84fb001205044de4b49800a1b64109821108fa07f41228025087610bc35590dd05ba12443834b41800a1a840fe86d30da9280e3928ba683fb280c5ca8083173e2e2c0fe80050482185421d8211086a18243098213050649cc5cc90dd104e130428f8b9b171e16445d084fb0ae6353c18f8ba705de2d02501c1fd0106090430a82110c12184c109928f050a0a3c9398bb7187e30e486e88270982147c61d859117da310427d8573028e280a336c72518e107f612092811745020e041866d17460904307861309760a141479295188631a4369885f250d020e3368ba304822f14041843b042210d41098c7f03fa0c7c5a490dd24fd2d2664a8c7f0d6e2e8c08b80291692137a6cdc60f086a2ef641187ca96930164108820f05160a3c94a8c2d18d232645a48bfb03b6021c3f3913125120f742cd8c170786070a5a4c21100920e2c0ff81768f530a3c63441fd8cda020c64a8241178a084c10781fd01fa2f8a336c0830482001421d842f0d4219b416e87a90daa2e9c109821121ba10ec21a86c70d8a1b0c1588b95063e012417784d1171e2eac5ce8b9b0c1e18243098ba10b7e16442b985a116911ea604184350c1e1ea45d6c6c30f951ea612087a90876020c21a8323097a09dc1428bb7188e30f40fe8bd697530c7c93649e3805200bc5de47a9800a1a840418213087610d410780fd23ae0c7a336c083098e19b44f185530f520904946843b086a0c8c4da90ef24ed2c8e862870493c70014464c6a1100f201c383467385160a3c611466d81062e2c00286a104820844109866d0e0a1c24345868d0d02009433988c9172a0a0c9399265173123261208083000a1a8433687090e0a1a0421d8435119119ce21d84350ce623263d4832304ed1ea62a990a48ce72e9c21d8435172a0c7c177926d171a04149398ba9173618243098049171e165c2bb855313c5))))) (q (q (q (ReplayFast.packedGroup 6 0x18543048213019a031c023851c816f00145e385390c2a08443048213008a02dc622814121ba14748af80cf0596316c1d0812905dd0e860028bc70426011429c86090c2a08440a090dd0a3a033c1658c5b0486009423e8c81016e311421d843517ca0c743394141800a2f1c02281410d660e8460c87db13fa316a1d0c3a1190202dc6228005178e10ec21a81830a422f9403d852b0ffa316c18e81130e7227b23fec04504260b2c09a80c68a4300145e3804504261ff462d812b0a411ff60338ba5016e0a146224141800a2f1c02285390c2a1824109851d019e0b2c62d87db028230623edc0b7188a01a4177c285174905060028bc7008a14e430486150a3a457c07f8c770742014405b81830e722f940948ba505de1374353814104bd1ce6069808b00f50e8664980df8d4e1ce205bc005178e011429c80b700e201ac03c807517ca2e94640852b01be0b2c62d8c930d4e097c1d087db051e31aa3edcc191902183c3048613104e0e342658bfd193e164c64885c10b4615d45c143a1800a2f1c29c80df0596185402286090a3a05148af4141805e209c1c68bfd193e072445d8d6281bf011430a86090426033c1d0851c816f02dc1098211048600145e38045004a11f46408be50a56252a05bc005178e084c02282110486009423e8c8100123274294894a800b02ac06f8be5016e001462240b782822e9402b87db01be2f941438c9318d61a9c4138bfd016e01cc0378c81183207243fe8b96816f1f6c4138bfd0d4e05045d280290232084410990dd18ee13ec0ed80870fd242c43fa8d63016e327c15692648fb71f6c649400580e200143ffc30716811f6e06f8be501561f6c622919300e2016a3edcc2f02820a045d24671850231120a0c0df17ca02ac109820f00ce3ae400240df81be2e940a0852b19021314649414181be2e9408385390c2a182405585230c1e184c0a0806d00d2320460c83dd18ee022c26685c1249a32421eec4fb011628020a0c0df174a14e430a86090156148c0a08c77031b13ec56c4141928e088a06fc10701a614e4055807d1736037c02d814100f22e2c64040df973600a4083809b01be31ac0c68c9d0ffe1fd41dd8c9307ba493c63b43dd8422084c86e84b7099601d46408c911832075c40643bb851a30ba0c6c0df18d62e6c014810701360c24029908513a201d46408c1908ea14ac0ea80870fd21f9c89883bb0319037e5cd8029020e026c5ce80df06120f744e884751901037e5cd8029020e026c64e8c93030a320423a80de830b4664363860f0c2601e441190c10982170a06fc52d00a63204406880903260ba44368e23232219c406f818518321f5e03a83c304e506163078613030616a40c285c9132e1f5a1eec0530c1e184c10786cd061243cc4e88e231832172464086710a560f742d488731622265c3f887db030a021a5cec05310d61ffc64e86cd061243cc4e88e23183232041ee86708fff21ac3ff80530a5a038417489d1032632025cdcc4500fa041c06980ab0a7210ec21a8c93050230bc3538b9b173a235c193813f13c12e761798b96973714b45cbc8d719392e3e1078acf150208a450f4b8b8a5626fa5a4c00b01f92d06109820f12eb01c407e4105841e25d41078104966331741428c46965f051c07c4b219312293e296852b1905280e10882130122025401289ff9276278e487823712b5274603c8a4e932720bc42a4991886a183c3e449898c2a183c304861317c22f9c2948bde930b0f7c2074975936208c44e2466d842246e2335cc43050a31621d5c28f18710bbe622828718d50abe02d800b172e0abc5c68071174610bc21d82ef05c602c493942ef9746016c1578b8d00e601c45ca806f172e10ec21a86a10cd62e9c18f82ef23ce0eaa335cd4f17450eae5c88b95173a183c21a84390c262eac1ef85c90b520eac59c42af80b60abc5ce807717222e5c03c8b9505da10d4069843b063a19b2157c2af17422cbc02d866b00ea2e440698241041e2e7c0a0852b1257085c4e7466d81a60904107813d042e2722335c0d3172e10ec21a8b95063a0bb4120813d13690abe0698b970482016c21d8435027a0abc03a8b95063a0bb44da42af8b9612743078613041e2e442e082170b462742120c05b04822ee408a8103172e019c5ec42418242046c0878b8b00ce2eba082d23313fd020e33e867f0049016e04181050446016a082c66b0482090c122927080b719ac5e281fd0106090421d8211085e084c336926f17c6041416e8c2d00b60abc5fd892b007a0092082c211042600fc0128347127d016e0829271185a1b34144805b18d225a68798c168cdb19ac0418241000a19b44ba866b192a090421d843506462f8c178896892eb07f4937808292d319ac64a8bc503fa020c120843b085e49ac527827717c631fc158852f007e0b7461682af164119b664a8c750876084421a86090c26084c621831f05de49c414186ad007e097c634802521fa0e2c64b859717f615dc4c2466b83fa135404141fd800a19ac0fe8d4f190907f600281fd0c2a182404182450446147c3358d4f00120904336811f08760844217821318ea13ec4b4847d004a00fc16e8c2d055e2a4a4b4cbe30422084c63f852b1326280404880248cdb19ac0028d4f178919ae4ba8c850482020c0fe824504460844109866d007e009423e89691312) (ReplayFast.packedGroup 6 0x164430785c117c6323c1078c7f17f631d460b8573042e168c58a43dd9012305a0fec08d016f10ec21a86090c2602dc1ee81fd00ce01ac0368069063a30146048bd3182209f41768c171802353c41390fd1836133c5f48c1d0b2e14bc6078577168507f61ee80b70422083c02d803b012e0ac409b86690ce2133c26b923f0e7206ec0dc83c703f91ce630986090b22183c3308c13181e30545f48651223519c64b487da8cd30b644b843dd87ba02dc21d843500ce01ac036806917a630146088c171a9e306c19382f30a5e2a9a1eec0b70c1e184c10783dd0ce21ce460b83c70efe16fc26985e7190a19a445a90a517c626fc2958c7e916b259c501477f816e0f7460b88bd25062f1464786150c1e182425f84b90a3e19846428c7509f6194456f47398422083c0dc8c168ce3084410781bb182d0f7610884350872083c35091e703fa06ec36a840f0d8e0f7a173c03f05dd07f63078613098a135c2df40b783fa02dc3448679001600ec02d803d041e0b9c09d84d307ba0e868b1899a85cf00f401f842f0c1e182421c82e722fe1984892914a85cf002c01e820f01220eec0e383dd0986134c5fa90a517ee19c45e840b783fa0e8405b803b007a00fc0208615085e10e41079163020a42f417343dd83a6071c5fc40b7874202da1ddc20f0cd2266a05bc67703fa002c01d805b008218541078355016e1c0c85e8669020902de0fe803d007e01040c1842f0c1e10d430484390822103c1cf875b04e21e841ef917f0d9e1b0c3bf85f5016d0e8604881fc85cf0b9c354914a85cf10bc21c8703229600440099255082107f630a860907420eec0fe88b505ce22f404b83dd0e72147c0418707069a0ac439c88bb07ba020c30a86090a3e1c0c04b8211085e183c21c8411140619943b187a102f20e7a45dc60f0c1211f48f58b8f12ce26243308a4f09ae3212041c2110426020a39cc60f0c121334111866113fd0f7610882130d161a3401242e78116183c0fe88b5074201b40358183087610d43048613041e20246a784cf09ae0c9c91f85c10cc20d4417382d307ba2f045f08c8902061ce21eec6150c12147c21d843500d60c9c036820f0cd222ec338898917ba0f745d748bb841e2f7c641873985e61ce2404c20f190a2f8c63f86718a56085c08889ce83fb0eec1d0867103fa019c035806d0fb6202426b81830c1e184c2e0923f05ce09f400048099a9e1a84036806b00ce479c40441fd8ce20eec1d081830c1e184c04b81fd025222ec3ed84c509ae170491f82e7000209f448d8c5691770ac421d8211086a084c122882304ee0094191847d1a9e183c0c186130b92083c6428c7f17c6326429581968ce30eec45d8223048a19c245dc06b0ce1202630781830c26172421a843b063a31545ec8c53186e317462f8a4f05e61ff62d48b448fb749c462c4671899e49d462c43bb874210ec21a820f0d5a097c177825d07160b64120805b00ce01ac18e83bb099e2f8c338913d00b51ce64ce89c903122792339c6c90e3d0eee16c805b00ce10d421d806b063a09041c583bb0ce6353c93b808b136919ce02d8067086a10ec035831d0482083c5f1808b0ce344a44ce43bb8c2a182428f805b00ce01b41208c5517b22ee46288c530a560f721d0c4c909a6135425f923f016f184c30485910c1e060c2e08bfb18ea31fc05b8c8e85df0b348ec42e78c2618242c8860f030617046208c3d18762fb405bc5a30ae607345374005800a321c05b8977174902de0028c8707420eec640805900fa02dc63b82ef185e00e42e584df0ce230640eb82e7010e0a041458c4518b6464c0848be485cf01f41dd80b70b96137c6408c7705de30bc34f8039085e18243f487e7216244c48ef848b23ba0b9c64f856d19421adc3518737193a1d7c3da87b08ce301f41dd80b70b96137c1778c2f05020a34622919918d50eee00283bb190d0bbe0028c8705de32041ddc4bd19250bbe0028c8705de0e8664884d119250bbe177803f174a01640248bfd008a2f1c01381e30742045404343a185de00fc24e80b70b96137c3538ba507421f9a177cc93000a321c2688c9107761a9c12f838d18d61e1c17743bb800a321c64984d5174a12f464080b718ee134464886a7193e477c42e83a1a2624774177d1e7194106163588a04816f001464384c71925001600283a1099e324a002cba5030a00141778be5174a014c08680b7185e00b41d08c810a560eec635867122a20a044398c4519261fc436390f30996021c60c81d7192119c635b86bf0d7632746228ca10612388a1ddc3bb1749001617780b7000a2f1c29c843b085e0b7c0a281408a430844109824500f200921d0c0b7185e00145e385390c2a10ec21786090a3a0e8416f8c5b028214844b743a18a72182430a851d000a2f1c10983a1007604d406443a1974a324c1d085390ce2136a1ddc0b7077519c61778be5021a31dc1d08c810a5602dc6178039194610bc3048b8f038a17cc40687cf193a483c3d943a1816e14e430486150a3a00145e383a10a4206145d24521887610bc109803b026a0b7c0674185816e061461743a18a72182430a851d016e30bc0028bc722be00ec5d2818585020a346228c93030a31aa177c005178e0bbc62d812b016e30bc8528067174a01c433842ef816e30bc0028bc70a7210ec217832905be0504094896e8283)) (q (ReplayFast.packedGroup 6 0x96c06e814b031a2e8a0fec5730cdd06365f18053191e31a45e28c7517f607b408080870fe2219c1b484f10e1210bc21c839b0f42326a06ec10f001642143ff818c810702dc30a860901ba020c0fe86ad05de0b34022804d0a3e201c08787ff05e5043e0878ba285e703740fe82ef009a0114005908505e6063664a8c8517c614b430a86090a3e2f140c68c7485e71ab48eb41fd816e020c0fe82f323ca31a2179c0b7010607f48f2810483fb19a45c98b9504fe2e62041c0dd016e183c21a80830776088c0fe42ed9a9e1f2a0fec2e70ffe0bb4842820f03fa07e41798b9f174e2e345c881110a5a24aa179cbe3190a043417941fd992a2f8c0fe8c8485db0b9c03c807507b90ac610982ec8107183c21a808304471a846a78193a3ce1f2a041c19305a6020c00582ef01ba02dc11182e68327020c00582ef01fe02dc15882e700f201c403a877f192a2f8c63f8c170a5e064c436919111160d3a158c2b101ba185421d84350c121a846a786d509961b1c28f812b064e0d3a158c08300160bbc06e80b70426033c11188c905cd088e038813e8107037405b8211086a10e4109808305620bbc166804521ba088c40387070d0204fc3ff84dd218217ac2db85b513090ac604180dd016e084c107866d0daa132c34082b104461c1c1a682d30e7303f409f466d816e0b9c8428d9a8977012c33641fd8a5a2e3a041c0dd016e19dc35586a10d5a1aa40fe808285cf0b9c5d142238c2a1824060851e83fb13740fe82230bd64302111c42f086a10e4941840f08220e7c0218175027e17d43ff877d07bd07f62f390c081bb02dc30784350446037426881fd020a0b9c6349085177907f60fe85530976134406e8223026604e421d860f086a1ab416691f10e720d3c5de83268e7325f407f873903ce2f8c63f880d19291ce66318c6d0e722f6a06ec22303fa04e400582ef01ba04cc07f84d109760b9c03a8c7f182e073c3bf8c95101a2f8a3bfc6cd061247aa39cc52f101a07145c7410f821e31a2334c669051a0a1c60f466998720a0461141fd89a2088c334877f001601c403a81fd0e72083c5f18c17042e26c23bfc669044612ec26880f3210a31fc5f18c95021214bc4df4739821204545d746698446134417383bb859a0d5a173cc43050230b2111c4d1026f02dc5d1410f850e310a082cba3051a30b205bc0b7021e0b9c108860f0c12084c08288bb09aa135c3308669044609fc615807f0ca207ac4ad83bb011a024c8528025026e2f52111c6090c1e19846208c3f0ca207ac1114669811622d2111cc3f0422084c4ad83bb011a024c852802517ae04de088890a820b02dc3078609020a11f426184bf0a42198401e809101260eec0f581dd17f10416087920500d6091405b81370cd2088c07981048447183c304813b0efd04163078609020a088c26a866081e7084c107830701e5088e108821317c631fc64a8c8f03d614bc4828223134d04de90287ff00d604dc33488b5020919a603582450422084c10791631012088e0498024826f134c26b85f3171e2c8464240b7821e02dc111813685e717cc082422398d24814035860f0c12464c5ed84d5098a135c6328a4f0cc2319c08886511332280c5054137816e084c107813717b6019c39c80f4826f02dc0878c6901a6088c03482f3026e0b4c5dd81030c1e182426a84d70cc2041209bc43b086a04dc1a842f381a630e421d8435027631943ea8669064e31b4179852d154d1f5609d8c650422084c1a689ab18da0bcc2968b8f130626040478024844702dc0878c690c1e1824111813b0116135c3bfc661116919a609a813b0fa9088e05b8c0d042e10e421a83d501a6043c109822302062eec01d82ed85a6031a111c0b718d230e421d8435041e272c13289c9026f353c193410f816e10ec21a820f044604dc033806b063a19a4044877f181a31345ed8c39021e085c17689c88eff04dc3348089016e10e421a822300d60f54033800b12361f6c10782170efe0904088810f03fa31523bfc9cd07d2272a334c13700da01ac03380b70efe2e3c3348be318d222f42978c948cd3135433447db97ae0a0c5ec477f8db219a421a820f22c604dc033843b00d60c74304871f0cee022c26981050aa23e8438142d98d5a0b6412e4669816e10bc307813700da019c5c7820f22c601ac00582110c1210e404581050cca19842f684d702f21f6c6428be30d5a097c527851b073504de1118435016e10ec30786090872016c01d866905621dfc04b8739026e22d4332866109ae1f6c8e7827707b21ed4191477f80b600ec33482110426259c01282450fb6135c3bf49679012025447e4809841e2022111c211042601a402d803b0cd225a43ed824507a6088c012847d12ce07dc04a81fd09b1259e23e80690422183c309820f0376244c2df85e712ce08ac114898c92d301a402d803b01060ac436a4967841e24923bfc2110c1e1824109820f09aa025433081050ce2256c012877f12d9246e602828304fe30241738c00917b30f41418c52917730b413f8c42901324943bfc22d127d19c61079231020907f6289915e816f19c426281fd0ce211f405b8201097e323c108860f0c12084c3308093004a256c3288c848ce307f433890a50e7304a4097805a8ce307f405b867101260ac48f94671816e07d410081fb012a0f7426486130c12) (q (ReplayFast.packedGroup 6 0x2fe614782851e4d2e8e1e9880881bb03745d14bf786c20f52452c06911492fd6162843c97e719245f8c22100de41a25f7c03b012d2f9e2268be697db1d7c1cc419391ae064a5f5c26507de3c225f4c43705b924ae35086a312552f9e12986a307312f9636a88d70d861f125f1c56b0c2d2f861bf843c97bf0d8c21e4bdd80ce3a4a5edcf3119fa0a347454bd980d206fa5a1c3ef16852f5e03580ca97ab01ac8e7498d88d626325e9c46920e92f4617a842507592f361b18151072d2f26222879c978f1df43e54bc5887a19245194bc388862a6a5e0c1a3040d2efe0b9839c8cd711343358396931b1c7438d898c977b1dac8b54bbb88ce101c502c36103420da41ec86d114092ee68408180976f092c1cc4bb588d61c7418f8bb38da220225d8c46b0c92420434989e50e3a0c9a5d7c75b104522fe2368649117d2eae5cb82fa975310cc1724ba78e1a1dac40441f980ce01bc102416783f208820b2c1a7095a1712001c167000605925cac17306c62e525d2c249132d2e862808fa8973f180c85d4b9d854610f25cdc19f21992e66377829905712e5e38b8ae6972b066476a4b9386921cba5c8c21106c641d24f2c0f113c92e3e128816f07392e363e791ca97173d0472d83a51f9d2e0e3a385db1b592d168cf8dab0de52d0e6dd91fd1e1128161b481a1140a09da5a0c3eb15912cce1328aac966309448b04b2fa0d202744854b218156148a588c07504ed293e324881e946741a4051890a90831d7c1cd47fb8c5a2102379c6250de61fea505c45908b62bea504c4eb12152816038920a917f22fc0389234940719dc8b649fd887a0a8c38f4031886e10b421d803093db10dc216839893cb03bc01249e182d20092287c4e10a1e137a4e7c221210606fa4e6c6230f3d1d0e1b2874293930e641cd804904b926864638854933b1bbc59949998c4a2b7a4cbc363004926362269075212a0d94349498988d648d24c2c62d091a19c42c7498382e6208a3ffc77b0ffd260618f896f064525f627484eb055525ee152832692ef011c2714031a12a00c421e497188b6115c58240b1808a02c24b6c45912d925be03891ce92db115c59d496986ca10f24b3c67b0cee1e02495c66b073d246e21e909505461a4a485c22120d201bc07b4905889a0de451948bd808e126a45dc01d037d22d633991ca914b019c905488b89c63b8c26c485f80d609ca420c48d0a3920fe05182aa904b472c33980d0904712342f88594901b0de421e48098c9211b43e548078e3a1a4a3ffc7770d251ff6386872e8ff702bc29f85048feb0a8c16747db8e360b3a3eac46508791ea602289fc8eff1bb42a590630cdd19c6308851c8cdf1bb48e8466d853e416a335c43705c919a61bf82e48b6f0b84172829f06a90eae31983aa8b6b01648a8452188ce47a228ac53b24ad144e11c925c8a130fec41f44f780e2210221cc64b0ce1107601c87fa883701a44d04063808a018a20cc44520e50e0e10788a484830e0c120423d8d5e08f21eec47d0a4109860268260856f46d415b43bb8c8617bc33141c18c8207021dac7cf01a10ece19b91388757173483e4369834211941ea42f3863e0c8c04e8e2c85e311146f342ed8e0243fa16cc5090a2a185a15ac6a912390ac61da841d076509ee13d8220855f106c20c86008483054c39d423d809620920fec06902a207bc0df418d996209f4657414b9b3236c41408cb2804f08441098026826f1aa48d3410580de03f2079c80911f903860618702816b08c45084029936e05844cd4027848601140124005800a009c03d80e10cd604dc080805b00f201ec07081370d5a040402d800b04ba0ab406e825f071a0e2c335807100ea014400d82410876183c21a8613020a31fc5fd8bc5182e2f8c01581c9016a00a40798323192a172464c82f10ff902d604d8c7f0d5a10bc30484390c2614bc64a80870db2450c3f487430f6a1fd43d7823d016904de93f8c5881c301ec09b40298db201ec21c86130cd61b3406e90f3020a0a2c63f8be3182e30b402c810b0d5a040402d8bc50036002c014809b2286097c1c5838d17f61d0c0e48e2305d213dc070410580f6316206ec7a918b101ee253807b016e037408082af00b601d403b806f1a9e2cc40a5810518a60a1461e414b97b20a145eb410580b601bc21a807508760c74120852f020a49dc15a4105827a278203dc0dd0202016c05b843b086a083c8f986c50d8e1b0403d831f020a13445974105a3e610e421a86c707be037408080b7055e04144138205081d041608283ab186d041614282871899040602282d881bb02dc8f280dc81e710ec21a8e231dfe208a06ed273186e25ec6104027800a009c35091e70c1e10d4176402d809a0bba013c005010602dc06e802d0d5a0bbc166804924ca009c026825b06da2e8c6478bfb192e31d48ef81e303f900b605b8ba3016e0b9c079800b00e22f8c01680ff02020ac45e2402d8106037405b82e7020a305c64780f300f231fc0388be3185a00b40eb880d0efe3252079c08301ba02dc1738105182e30b40168c8f03ae01543078613104632642e180f3141244c48ee90bf18fd03ce05b82e701fe03cc5f18101021a2f1464282d30a260332082c2110c1e184c107807507a60f0c42f85bf0385037605b80dd020a31a206ec0b7021e020c35682ef059a01240228027009a) (ReplayFast.packedGroup 6 0xaa615486e4a47f18443038592a467113c3d9520d886210a41cc515382aa05e2788c27d051633c26b5c2431ad52cc622682df16620b8a065c07101951f5610787d497f32fe48a94d6b848e0b7a654c6e7000906462b38190819747f40658194994f34141438f0e962b174c2ec8b14823f329c67f811f1a3130162268c04994b113c92a87b2823b32a46b5811d024e3292683ce951e220a046834bf997f233d41418d1ca3ff18c428e51f1a3e233cc13e8cdea3e30a2c1428e7ea3d31b44438827aa3b3030401251d186c2119c1ea419186c606422c1c5830462174c56945838ba62a122bec5830af9246e226891aa38708c44904ba197423f1a4f0c04313c146e6566823114fd37ae2268dea816b02d48dc8a7d016b08dc05a51b98456286a45ec6ab117946d62188429073d46be01e839ea253100489451a782de013a8c9c443088a2a728c8c429072d29be2ee85d30bb229ba406c3851019460e1b09242a2db259c85a516ba2d645b413f828d19e945b679382811a3945ae7558e81050e338269bcee51a6e0a047a151678c96144c88089baa2bf10dc216839ea2a73c4c68482871eb92dde2e985d916ed2c7e0d185eb0b812756037807117ed265e91889bb046226c2199c9d506650cf684a899708790cce1998b1f067a277a4eac34513a9452e34186770ebd2fb6121824917d9450e1328f2297db1a4433f8beca27b0cac57c513588ae0eba612c5dd184944a61f78b00984b176452e439b87361cdc420cc2510812756198833b13a922ee00a88ba86670ccc19589d6a247005c005817ea1ff18ec0c78218985711b46154e2f9062210c71750a19a8e470c8c1838896bf1c2c5af8fa4993b10047b342ff87960bfa5c4c6a121412d8638e878096bf2d7c5c48b6096bf1d245af4c5f94c210f25f2c3c7081529861e690fe94a329845288b58971f317c88090cd23960344324846d246e0884364881f248a0c640cc895f12b632741a490570f02448c33d8be5171e44942048251181d2e3e866846d18be44044af895b193a0d24324881f2396034436492450f021cdc91b82210332415c8918b8f07ca3d9a654cd6b1952046c6824c9da19a44042368649239603446a98c9c985f0034617512583ea088288dcc8317b13e8e01f80968fbf42043ef4c5f81fe3e8c62f9101219a2a6c91b820f23960344324846d185a1b2440f924522361e0433d873f087a113c204825b157a0f941268e8ca2472794339511b9aa60d4a615c20f18554466322921ca1ff055c86e4fa3a19a2bd488091cb01a2192440f846d248a2a6c36480ff06ae317c37790570f023e8c33d8704a1bb1cfc1b550cd95aa08b45435071a0e244e2862cc0d012d430e32391a296bf1d1c5af43718e8a0dc25c0c6ef170142fe0c188a6a1771bbc20c46b98d721caa852c1570e7541f6222879e941318345044b818e921e6a59ad0610cdd26764ce8b810de22cd24cec6ed13390bb622882ec94a329842018a50a0e7114421e45258c5a1234292505185ba1b6435687029f531dc42e7878e977311b4107909517721ec27d0c01d002e03da5dcc6f717713d0633c87609dff15843c04b898e962e226f1c45d1bc53b8e3be91a49da71d042b3836a9d7332043d64e9386b60dc2716c01d001e0322711c01d019136c6224866e9b5b00ec06443d986ce0f626cdc6e70e59358e3b882b094c30fdc1fe8a609aa7034418792369a271b9c3a287b2985742546154bc788ce2f1a60cc465183132ce13180d3063932c61878352994710f4616c3151859328647683fd2269327e06891cb193b415c3394b238d522c8a17ec6ad05f932661b3843c992f0a7c84882df192b0114353825e85fb00fc12f42f985fa107c17c4c938d461b54341876099231a9c1704c8f98aa18448874c8d8d8e25ba0bbc03d02ed32260cc836a990f01342ce4b558d461d821f2c3e516aa0fcc5b343e587ca0fa45ac4c85848210f2641c00f002e025a640c2e305be31fe02287f898fb12fc2e04011803e00440644c7b8c1a147a63cc4430571201e38d88068577110c15d4c77801605e24e4c44f13921eca63ac39b00920e62639c7211ec131c6227875b0c5e1eca637c0410711310e621803f072d319e6338de698d71a8c3af8c698d061b52633c5db0e8e1f72631c6a70d460e72630c52b1ef9317e1a2833d1659317634486810f01316e2f18c578abe315624690c298a71aa43824c5190922382626c6d10f01312603a8320988f091c122831e988b19143e54c43872e309412e4c418622373a61fc55f0bc618b4246858e987b1a043824c3b836206ac0124c39986a01d418e4c37808601141ce4c3586460c7436691ce986719245974c318c5a436a617c00b01ed30b60518d52970f176c5c34c2b8c6243fc37a8bb8976f1d145db4c2791ce379a612c3970d620e6a3eac3610fa927261cc86ad1391308e2258de6984325f421e41b980de06e260fc6392172220429b85ff0b59307638b906e98371e044044c198c8e06d41124c178306098c5fb4c158ee215742e7818f0b592eae4188baa968709945a14c13996636ec1468d98982319248404bad8d822eb2607ce971da63422606c06700d60c72604c1a52245301621b838105bd2ee68e580d10c921b245dc4c01880210145304bfd9a263c741408ea097eb11341bc8bf497f711343ac86fd0f59)))) (q (q (ReplayFast.packedGroup 6 0x2842774013802636428c3c01324f9246e009891a994b004c6524ba580262e9219ec0130679278600989e09877004c61d4b9b80262e6a403c013100d279600989e4931b004c4c64031802600c23ffc0130ffd0bce00982f2804f004c013491d8026247215ac013056906ce00981b2a18f004c863515980264952867c013219d3bbe0098eee84f3004c13c510b80264852844c01322b13c9e009910a8303004c0c0469380261a4a012c01300493c4622c883710aa11c2787c6c717a93b3e2af85e10b1d39de21b842d072d16760268d470dba1672347c68f1535374600980bb23b1363e8968cbf038e333267ac0130d5a247266cc013004e016a65bc00f231d304610583b904091fde8dc8ade8d1f29d41188a908043110476740138042004c34787f68027004c0104b9381da4922009c5f3002525961a5873092bf0a7c1a6832281e711a46e840219b1e257c01080f292bf004c953820f01e5252e23387c8928b19142df493f9106174c329402180420342492c9251d323ab41478ce2924b249468f828b1ebd249694082891a15244e6a282811e9d23f684488fd051209f479348fd9eba09fc789468f80422024324868e8f17216c2e98e248e9b0a2403f468ba0323dfc391901a8d0b030c28f467d80fe3c4478744818c4615740b0874c88ff0a2c13e8cf488f739dc746828519b108be07692b68043008429c822f0d161a1424092190cfa496423d928908fe251233ec68b0cfa1b9c3818629000a4a82240c95f256a0086010878b09021fda3c5c68b0d0a4b52240c021045e1a2c342871f1bb211ee2f980f389022492010c8fd01e624fc010823912bd0086010918681e723f44a5822f08f6257c32088fd127e03cc8c38233254e4b1c489447b92ca08bc2e5870d0c3e18d432988b1118e2e4a11ac3430e5908be009895f046a49b423d82350026257c47e822f124908d6009895f0c924a9491b8cb7046a3044318846d0442244c96392450f6a1e2a11ac23511f932de3458685196d4a96009868b0d0a4a9438f92d30ab107860f08ddea5ab1c7c969c0ed246d4b46222866ea59f307c4558652a59b0fdc3a4876b17914b2e43d8652a59311443d852c7a3961a3e40f868e9823083c60852c58e1a14da961c62d0b2d4b061f5847099470dac65145058a7a141295fc9fd0f953b467688792a57b11ac84f52bb8e3e2022347c6850d1e1e04958c46d24894a8e3248616a1031d1c8274f2f87de0994797447d9d3a3a1c1428ce688f71a1433e847d08f64202827c445209d478e22490871c392c7e3238b1ea103025436a84de9b7318bc2c84db78a7622a26c7c91312be08dc49f4d4d873e07fc1cc4cb781da1c7a240c93f0452244a23fc54b11f90086315847f09020082656ccad0a5e14a46db4cad9e7e14ac6dc4013a546004a081c103021232b200dccb7022a3532009c01b08fa11ec26c902f127e1544345867d0e0623f42a88965069614e422280f32562004c4a291e301a100861079080803711f423d855709b1004e07f801b004203d44b28013004203fc0648d8f0dda25126c7cd8f0206375a7b9c5510ccd38de71b8f72a57318fc2e0524d8c8a17028c3c8fd045a2492840c6430c2d255e2349244926f191430b478b8c92083c840818312be1e2c49b87cf230d254646387288f17255c2e986850d1e0e8c3b88781257218b44a8924d0756220446a878aa5732594345867d128a1c0c3768006a56f11a483452b58a82252a92cc62924b14ace32c8616a56311fc2408657255f196c30b52ad88d20882955c71725530cd439752a78cb2195484052a588f611f426c92a38d0a19f436a52a18c8242024bbc03b12ed000e0ee80029c6f3e3c2d48e369d8f0ef476352858cee4a1294fc6430cc539a63ad8e68a53b112c377861f0f3d4a6e35487a122ed499e313866087bb01341ee9266900701244015299a202459c4e2529782a207cc0df5295932e43344e25293816a289434bca8704522b52242c6970ae213e424252918aa2356213dc3c304f5281e37886ef140d359e1bf8d66a51f105c17d4c7f871a31fa4fec44d20ea27f25edcbdb050e09fc674528d859602c211fc039047d4a2e7588ea30ae23aa2944cdd90e3d345668a85711a454a1e13f8cf0a5071844303858e9fef406481685711fed3ca67948ce31a3e09fc67b4f299e520a341438e829e533ab41408f28a5030a3c1468e98a4ff18b42c7526380d609da63bc01718ed419e31385e120cd200693188010e0539a61b084071cd12f2689b8bc8a4fb11a43249237044206644f25279918e22c2939d273137549de1f18470a4eb093403f4897912e237a939c5f90bee265c8b3864d0c9211b440f8221248a26e40c189c307d61dc42d692719102445a167c6f5059d47e637d87570f651d3670e874d23f149be03890ee982b18ec60a4baf82e62eba87fc45f21fd1f6e15387da9333187c4cc43bb8c4e0eea623c43b000a1b9c21782e285e7311c17942b7888e0ada84ec445213946ee22391ba84f301bc13c51f184fa3cf2683d1f11a0d49b6492822b12251e76225879ca4d70a3c1448ce0a4cb470c49d525d84a2469a92bc0150016033a927c5d9150506460b481909e1f34141408f0ea49b25443a389649b9b1abc24d4cb98246044465c4d359a6a04246e65243802a002c06348bd8a3222f2372c3d30b7d) (ReplayFast.packedGroup 6 0x83c5e94ca983523b8a4c3c32f130d315e2f0925497ef189c7674bc9889e39a25e0c63123f108fe34f823e97731a8c8bb4031886600c25d8c50d1b211fd637c87f49733083c5d84b8188c238ba4e7cbf1139d111e2238b8093c70d0485d498788962e624b5c3e122d5253691890cc926311445dc492d8c8a43dc15392a692031f3c8864013a37a004c91b43698ac6164216dc3670336373a124c7cd24f904b622887011c3d038619489e304920cd44f18329025a038484a894c825b0ca434686870cfe0914123824308521134496831d06d24c0c09692f702060b6c38186290aaa19040a3866104024bd21b4c023120104b612182e1126219fc34880c3025a008c4c7898713161d84376853d0e9240b2124c45106d209224a6d2e1004625aa124c247049225348394901869224024f1c34712e50386346867f048e090c16e80e11ad525862ab85f322c9040e081893a929b1a1c33f894d12b71b54122930112a73e6c13e8f4e929b11b43e692f688f711ec13e828b19d9251e346868725cd243e47c890f1283256c11c893a926719043e449278bd22f02487d2eb243203fc8f6902f0cba472c2dc890f25dd24860e28410921f1a1c3488e170f02472a1b4cca91ad50bae2aa8e7a82070bac48740238046243c08182eb84522482081c2eb02062584011890f080611141b488f30fc611c41d992ed065224b498188f886d3190422282f10cde25044a642eb8046243c0818459125a376411988f88207278c011c3691266115c4b0867f048a1a4412183eb0046040c4a6875f0c461d1c7968eb104fa413a081c1032562248408191c3128e256a081c36912660fac01186870d221e044a9877105d6090c124930902e6040c1cb42eb8cfe1a443b0893125f23fba081c44d25f6040c003402392c20da449983eb05d6254c3b88bed129a1a1c34887810492090c011895b0c3e174c932823924da2f2447c89310e8a05cc1cf8429089a249c19d864925a6059c1a78f8e97db188c3a385cf1791008e1b4893312a61dc434386910f0219fc00c80230bde2fdc0e18921031e2fb40b9876112624be47374bf786d21a1c348878112c22fdc47c8643088a2024386834b1c5625068c4894097ef1a343438dd925752fb600c8023042a4b840e187b7812a0812175c9610f6e068c49091c312b60bac311894d128f2fdc97042eb92c211141b4893308ae0fac3db8183034624848e1895b041a1e5433f8245048e1a449708bf7129a1d7c178874717da239c8278931101e210c194835b01b20eb4175892d08d6251c18e863d24412fde2ab918c8f6f1edc4ad8231256224823dbc9610cfe1a442f487b70c4618945fb894d12821d840b98c568f6f0da449983eb12c2115c3db8bed0e8a3f525f6c2450492090c96c894d0e8e413c194833b08fa249c0fd86d68f6f10241b4c9610cfe1a441b4895303521edc490845b17da1d8449883f725f208c44ad8fd517ef17a431f86190c4625347448ecf0966485a5f6c2450492090c2038bf708520e5c0b98bec8f6f0da4929895286d3258412282490f6e24841b48e1703421194203895b07be24c430f85d325991ede4b0845b0f6e0f84203893125f208c44ad92e11dd23f561a3904e9dd3258430c86230c4a25344a085ef1dd11ede3db823112b51ede2cd845b12c21a1c33f824500321a4412191950ec224c41fb92f91e5a3ac47f8930b129a189c2f78fd521823efc2d092e31fde1edc330530b87ee09f48f1519592c219fc3488243261625343af86230aba0bc43a385cf073a23b40af9194a61717bc32092e10aae499a984c93312a625344b086870cfe1a443af878107d61dc43a38feea60f179c3334de5a4ce189c6f25095841e4252981c245048e11a4981509588da4252982c5570ec54bd636a88fc9e33090c12288fd1a1f1a1c33f86d488fb11f497a8f190502343a981c0ed06394c061218ef8a5ff09141218ef11e9209f47c952fd88f633fc1408f08a5f71a3433f8704a5f31d244b052f7a4ca256a97ac28b04fa33ea979c1dd197507ae97981df03d207ac65f52f3a5e6346c0ee8cc2a5e7079c0ed8e009bbf4bcc97a81cf03b6377a97ad2f31986071c66752f383be07a40e98cbaa5e3079c0e78e4280231a3433f82470486004438182e4905f23bc479882f0fc60aec20f8470a3db190c00c801f23da088423480f6a5df243c976c23312754bae07f92e1124139ee3148e7aa5d318a42a891648207258437789268037040c00d52e7a5a61c7c06852e58aa2197a971c55725c324ec11688f8a5bf10a41ea50f18ffe43c273ec7792541281e29e8e7c84771d6c11d49db8d8a212a4ecca0713b21bb44ed52dd9106211a96dc323123a0c72064c0150016032245cc18f07ce1dc422f88b8a56f005400592b6a5b305cc83352d78c864852167c46922090a9e15382cea5ab11a4076821ca58f0cb489c52b78c862e6c074821ea56b1a8c85a401381ca004a953c7790eea1a4a67ac29f19e94a9614f895f069a33d618e909119ea0b72950c6450f854a263e69281889e1eba93ec6410c561f1c0c087c8a4db1d241fb8bc8a4b3155c33342d7858a0b5c21e4d358126023401247b185a20d5a36cc09d0086004a0c0c6c90f621b640c04cb9997234d2841c46d2105495631f90e6a42b18a42aa8664a3b3066c0d28dd0a31f460c3c04d918db6)) (q (ReplayFast.packedGroup 6 0x2b926dbce2b06792f4631a8a688d23112c3484b8f8bba0ff4717496192d2463a4aac3ed228525263a4902c927b41c4337493588ca372c04e9104925f11441244919889e1b9c3d0891892471b2433989fd06c2317248cc39f049631e2488c4950b2923ee421883108ae23ea405c6c9101523ee198826517a121fe31589608f5f1b3c86084b10e8701cc905464d925241a22d7c62f0f5e1eac21586fb0dea1a3460d915d0ffd16ae23387770f9515962b2874288f31c5c23091fa855f0abc48c44778f9e2e3a23ac553191d11ce32381b304490abe157864d08e50abe1578948874f157c2468c5509b605c40b584ad004a2784275910e855f18d4488847908ea11dc6db85ab10fe22143f088930fc620ec15788fb125e24f411883372272248c9588649246e46fc4aa881f01a6060c49a82f9074e16ba6dbc717125e23ee49e8239046223ec9698922922311cc2ee89109b071ed40c04d7f891a154c941851e92c7482c7448073014a1a4c07b401388da004a4aec5e32185253e31a8db68b5711d423b85410a6111ce49e8473129e248a239c5ab12aa24f4239895d046e4ac448848958a82194a2d5c93d08e62574118892308e62574319847908ea11dc8df92371292060c06985ab112a1f842a08532929f11cc118895c928748dc494c0e901ca009248fc0e924811636380908d0b1a0b5248cc47312b9245e0c191be856309941584915853236ba484c55522c9241e4268728920719fc01284990b2123fe3ad908c909b213446548f78a7a14c246cc46b049114d619b84450a7a2362239c903124611cc2ab8641243214d423985570ec624f447f896291b31c5c46d4535a46e034c2398641045e155c3b192190bce4ac4827893d12c611d423b894f11b20bc42ed88e7122a245c48c90b90e2e14f429a447391f623dc2a88907128618ac48488f70aa211cc23a87cd126224a406680af1b0612cc6bf490791ee15444a1893d12c61114312890691ef23dc48f8eed12c5247e47b88fb0be624f490c8233123d241e23984770a961bb480a48f791ee241c49e890908da491411989109213240c491452186c2101c29049078c821d8c49e88ff92aa253c2e788d891ef240c47f8643127a1d8c48388d90bb6173c47b92b112113c662f6866280230d34008490392063c6481750838c524b92481c90312793c9e320904e932b18a48b84903920618f44a4490392c6111478c820d0c82413c841899524ce155c79384450f2a083423c84771142239c116866f1205265623c8477132a1894376909ca1071e5423c84770c46309e4508c26a09f18a48644f278c4a08b448148d988e611e43a3862311b20bc278cc5f3122208a449e4e898c8e3a22777c46b085610b41ef8eb58f6a0c9a754c2c31019392636380e09c7f1a4c1124e239fc635141438f4e9c3f387c53c4e1d87860f1491c4e0187d60fc41f38a4a9ba3010c71181789b97190c6cbc8b3044134f62d285a11c7d34d615280a899bf337c68d82811d51337e13f828719bd349673f828d1e49343e14f832699fb10c484b4ce988d60d3484f4cd59c7e39242d08e42993304a45f746db8d521b6c070401180223262652c0111c0124b6008892c8027004400946d980221b6261dc011256d306e00890f09737004469a4b99802247624f2c011254d060600881808493004412449e1802237424c7c011230d25ce0088ca48fbf00443ef493b80222782459c0111875201e0088b9a8fff0044403469380222792346c0110ffd1a1e0088b98836700440d9467f8022431a16bc01122b109e600890ce848f00447774245802209e2121c0111165040e0088f2681c30044349402580220092011c2d704b90046687824301c21044122824700221f54081401184860384208868d0cfe113422780230e0a25cc4c786ef0021091612180e1081d004600892fe81c30384121c0111e310386121833f01c1090e49d8011048a090c3438d0f181d1a1e01181f50d0e1f348df92f697b70a2c67e49ff850a33a20c6c18d050a0a2c6cb495b85060a2466a468780221a1c33f895a9317154c0a349478aaa4862489c12f246d0046008893a918b3d2469e82811de11a4637788c480231a4401180110f9a486409d89128d23251c97b80110d1a1a1c34891bf25a64ac40d0871f183523162a0861f1189251e00889ff00461f344a3810292ff3abc69082811e5525065ed8f311d6a0a0469249138d0e19fc12182450daa243e4898ef891f3187c7128e1c803f10048404019889a460a008c90f004642ec4bf908306ae23e44878019003e250497592ef209e0044974865d131603dc6e540119c2e00442149094a17723e44a092eb21760c3c16750bb92824bac97784691c2e425692286870d22306a841c8f925d6354c068904f8d1a1a1c38f493388d624ca816c3f7209d3fc623490729fdf182421e4fd59a8e01242ca46e5a2aa1b927c7c6310f651f0e7a992030f853ba62f3918a879f09445d243c9879e0f2421e4ee38d8a3b3e03b90c09cdf1e8409b4e6981a64b12717c61f0e9244dc42d4e2b801e002c0df43b787860edc0ae4e1f951238745414e018422433c6234dcf85c2321c1c44d918336442a64cc463053e0c7413784511b22433c1088c989b231144231829f188e43949524ca98c8a32a20e4ce010392346a6b5c649210508ee2f2823a97a7) (q (ReplayFast.packedGroup 6 0xd3422886dd238e3ae236ec45108d60d3414f8b910dba18240028c470dce02fc82d87b305e6094c3a987fe8dbb11ac1a6829f26061b7482d80bf04a63802996c3f923014cae3a28792a653231c91553278de248aa454c54711514c9638b832f0d21321638b8c84a64746b493cd27925514c8619a8730a623231c95451d3865e0a6423084e70e2e474a12ccd4704b216422b7c3350add1b8e37184ee9aff1b34588425584f2471c17182e10546422412a80e08dc71b8c21e47e18a7a1f8247dc3e911f506363168d7e80471ab4011414b831a052a985c727262128062a68a0097c30e445f04669889a19a26e5c4651b9512062e88480993311049854b6f80ce32625a1c2e9168520be221882e8f4b1e945b7823714391e962a387a4a63f15045674fd988163f625b7c7a50a82151c5b7531d8dda41f298dc61d15494bfe15082a309dd2c2631a863716111eb68e587750ef20344236820f08a24b1c49891c70f5a0c9431786e118062e741c082e48fc31c5c3f052c7817e02e497f47e18de21f82941c1b3044147b622192c6949b1d243a38a4c8f4b1e9411b864b2526287c50e8a1524a628641f5845909ce18d491b80d3066e1c5c5038daf110a105c3f183b28f4b1e9492980b48f4b2b343d280b50c3a2a8c56792370c6a17740698a4b8ca61c5c8f647e1865e1cb23d2d16714b228fc52d87a52506298c05a863509ce18740689237237e1c3406980e50a6e06cc43e87e120c222c442d919f0ca6292c51c8c2502ea094405f8091092a013a941d28301694c6685c9086a507191452d863514b2139c30e820f01a2472c91b91bf0e1a2dec2dd80d30a6e185c3f0862f11624c623d2c64b0f9e296c38b87a50169321614c832f1b5d1e963228a5b0c6a2964273861d041e11b491b91bf01a6039429b81b30fc222c432985cb184a157c3178617092a13bc92d92830dc61e946425319984a194a59ec45708b22cf2154c4ed0551468e63186d48bc7178c8d15317836a1df44ae47c38c8a44343e14f259e4a01fa970c04109354b1686e8e8aa5170a147a752878d8e13728f8c49109b93c968f88f809b471aa41cf43258ce60c9237bc7a70dee368a58cc74b16313c8e92886d49b73157c6dc4c918d4232422d9c6030b653a1e5fc89d109c139fe30286030b8133ce8f58cf29cf31c048468b7305c12f1e3228bc69a4b138426d86a511ad345635291e68217370c7ad810b1a3133ee15080a899e74b8438f4cf185c64c343814cef803a003c7d08472994f4b14653828f19e1339e03f8ce71a320a047914ce7851a4a1a66fccf319be349266dcd151cf233cc66d827f19de15c467d4cdb99ce15c466d4e79851a0a1c7438e7f0ae239e268ad28b1e4a337c1408d149e4b3cb479285711e3d3cf603f8fc504fe3cf298ac38108790f6e33b83da9da7184c76953139f02408c988c72320490c1610883049b433684170530f810a303c23f8ce099e30a0c6784cf399be33ca986c2e30d5a0b72769ced308794c2e2248ad6847718bc11d530989b20104270507b889a41ea981c6450dee1bf44c689e521ed19c63028670a60305cc62d52f98f6a4be297fc1b3237d4bee3188972a5f31fd44f252f78ffe24b297ac61f15ad4bbe30d8ad09fe30a7c7f84dcf818a373a976c49509bd4bae22289c6a5d301040258204a5cf012c0bf5265a4ca02f4012402980522702500c5410a8e2802972c4e109b64b8e352849aa5c30a8c17152cd853e47ba962cd191e460a147ad52bb881e483295bc635140d41963e590730d9a4192700c98d05e52dee36f8b53814a13ba0dbc1b71c022d4a524c6730f9106de7008a48835f06dc0d780249493100c1fb8a4896b700249534b5394a60ff45a94b5796f62d6c3a38b568ee718143b94669886e19a2953c36107bd1be637f86f901c149969328024a54b132c2688388a53f0e04839527d8e8e15ea936c40f073938fe2348e3ea4cb42248ea51c3834e470a92ac1a70b8201b4102524186ce41ca918c43317e242220d6c64708d241a411081ad0d2505962f58164a44309941d64b878c962e1c94a456f8c3e18d438b865324f21cba281c4e70ade140a8e1c19d0049462e1fd8da69d17422421e4bdb8a9218d48e1887b23592e1e958916694e72f6c7454a6f94de2e1c53950f19386462c8788c4d138647ec56982331445480e2a8848d0bda136a8fdc7cd0c5617cc94f51f986ce46da8f6c87b140d476638b917a8e7b1cf40ac856aa38f1bf437b80e08ffb1dac3fe8808a38718d406b90878e2e281a626d0870692270a39fd1c70e7e3132843d08715e5425603481c2a10f43c48439094a32b12642ca50879386421c8c5d18b15a5421e56984451c2e19048438ac708ae0fac238885120c20bc457585ef209d421e56e8e17210e115c5635087888a385c563866f07d6421a8c5c22d1509461e2f79266a2bb1f8c8acc3eb0765450e2f9904ea1e343c4578510b89220e2259cc459167143c656982391385433e85d836aa19b1f6415750c987f61e4a863c2bd059210f2861c6a7032542ee34186892575425684a8a22a12f15442f689848ceb151439742af855e19d23e9c2af0fa51f6615787d8a12b2b4c11989c2a0db035c38b86ed0a960ce446d872d082e104c836507189b21b3c445502d8bb61d1c80c8e6f2039405624185789673115c59c4e898c6a) (ReplayFast.packedGroup 6 0x1d2c1318aed00ba039c075867f104501762d781831dde2bec5e0909900ba1ffa14ac3f708ce4a4c318834101a60934134829505221b9c03e826306ee2e5c10285cb0f221e4c3b5874507be10ac7c74b9797322e4e2a9813e86ef0fdc233815f17260ddc215842d0e8a0c9c3d587b51dde07c41eb45a795e20854949845b06822f0c5568299172e2af42038c17109e169a60bc4670c76203c4188c9f05ea305c10c4b97955a116c1a08bc3215a213c4188ce9172e45ea674caad193f036c5734c978c62360c153868c95f718c457d87b30e8a1e325c9c36f1a260dda57dc6f50df61a324c9c6fb25f525ce2218992910b45a41ef483b8862205e21b836525b51f461338a048e6b0fa447d8b9284ab095456f429d85321c5c17d883710aa456214dc717160109a6915852d0e55099e1a6829f15f5053e19a87170a7a139c37686250f2a083431e8461140e36bc43e8885082e0a6c14e887520c21f4440b883b0a0a3f9c779821905f200d434d8735029e099c13490cc84ab095456a42f388a20a7c16f909108d62e4412982f30e3a1c6c4c6860912e50ac63b883ef031e305485582b09873036c589ca07217219be46092a884ab02bc12a8b130cdd0cc647d83e906622e4e427913896271bb457a4afb972611a461c4a058f9e2112337ca0525a6325c58e8b13088a19bc1a3853d20c528161a387cf108a325c58e8afb088a189422c8a04992f116c1a38af5088a1894502c401207902260448024922b14f47f348458c9211b464f4255922a28149698a870802095436e801108020d342288409068e3d7464b8d4f265d0956008846b15ce2b2457884e70a7a095455e8347108a2bb463886e7000a1cc483a88c106b242e44218e68908b1dc460a85cf24e109560088ac908b622e4422885300410046235834d053e114400880eb194a4904872825504e21c746744a05815e2ab422c8337140a2b24573853d0e2e099495488c1119a20c43f182f7082e45626bfc0db210d2816556846715ce35fc55e852115e218e42038aad0e2e14f450292a9150e230406d93189aff1c5c29e8441215a4c4442a4a2f88ce438c0ca8d7f0f9524560578ae7153624549698a8708b6110c29e9327119a1f8c51750e787ee486a48ac53d09ce439c32492b1246e207c069896d15e22a6c556863906821c5c48a50e7a1ce2a6a89ad087088222143f190aca1cf2ab48e98a86a15b0fdc1d94bb782d205bc012457b905a223463c8bb70af539a61a6829f08d618e43b8913504c633a4734831ca13b17948734d71873a1e843354c27975a4d2436a478d8f2616943c64c1d9422063c50c4a658892285a531c55d24f929662ae8c26948f09440124a3d8c720bc4856919a945f0cec2d3c40108e114ce22c8948815f287450d8a25015e169c299846d125e289c9a384450cde23bc46386ed1d7e266a4cfcb7b10111f8631c92228b4f28940578533133e11b44978a268a670e842998a1a89e7083431d85cf0aba13ca299d353143a14cc517853d0aae190437686250ec628c43a383471d6514ce50f8535142a0d342ab820d0c4a1bb431e84e7213a156c222866f11de21dc28280ab0a6a285429e845b0c8223b447488e72172203c0a180d3140e14cc10c870d093a060c2d390f714461dac3be918d0b82286451085cb07d64672057ca25266228f43f080af14724ccc52c40af943a1f84222866f11de21dc3768625015e141450f4a3d944a4cc46ec87e1147a296451c8a3f26aa376451f9237183a296a51eca1d144a4cc43f08a25133f376450a8535143d1f8650e87e1144e286c51e87cd1aa6267a51ec353133f267c3e680cd015e35c23f0c7e126a229923f0c7e126a2298a3f0cdd926a228f4523834108b229b438b87e1118220c48d5d23701a645ea4c9c99323554cce3cb9332a66328749ab933126ae189498e88f30fc6284422d8a130802486a9abc3a126a628929aac337065e28e24c9c99323d94d4e51393518aae4862124c44f04914a0e3239282983b034c29e8c1ca3a714f431e91d2a69f4b4c9494bfb8c4e164a491c68d03811eb623680d12396083c5fd898d0f5a248a9a6c34d21214d2e34687ca99030d841cf499f86820d2c4cf4c05980a32029a4c4510dfa1a8c3d9514d882245342075241853e118c92053478a7a152c4d3518189c61b1426d4da387f64602057c99b015e284a6d0cda1086e368a998ca39233e23bc4638a5b0a7a4cc22eac5d5268d49b6166926c8adf15042b75347846e2b32717c7711c5d4d16448919a9603213c418917a87db0d6c1f64a338316062458045d5846e1752451c64908da28ca279c4f311454d0e0c58189139517563d2861d0c964a6405a8ad325a648dc31985d5159e2a8c069853b14950fb622e83eca6830af473b533f98ba20228d1cbf9175a468a99ec3610eb64cf41cf48b5973a0ed43e788b4a67b05d40b688b3267724a49055339889a1f54150846706c2083c5ce825304a21a34459880916b6482a4f4c3fd13d14cde45991bea4430a948a6436f88820cec1268c79084a0dba1f6c3ed24414b5699488b0987303b461c92d4a66b150456c533394b626945a28a628f4b2e1c05a8647045e1e92998d32714714cbe32290f721be33a43bc896ea29b118c8a6530381ce03ac012505b8dda2a2275cc445151138062358645243a1f1c3ba871d053e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2502438c05d0f460d340ba91bf125a06c449d8871210a202249dc05d237e244c0ba87a3125a06c40da883508da083c8b58c87218e2984404842709b924b61a68913237e11b410788bf22d6431c0ab8a61219d24861848ba2906b04cc91b481588a610f23d6cc2d18bd1e9e324822f069d1a5e7a682811a8109567ed8ef104fe3d22079c06f21c2041202ec255038a017402480f30f9e10447f486970dda2c3c1148b708f4709540e2805d0092267407987cf08223fa234bcb7f04522c722c6c00d00161ce21fcc00d1691017602e8175924209520b2c0910116009202ec04904aa0f6c0e2805c81e70fe41ff8b5880bb1f3c52891f31fc5012602e8815009211440618701269a42340b281c501e60b842c69339071a20d460081748b1b017402480f301861c041708c870aa60b52079c81508da0174024820f0e02030c8468165038a46fc0798c71246e039409982d5053616142078491116516163359341253d0a6e0a8914481e701740248165038a205422880c30e024d34318908d082203cc91b8133025e07ac16a85230b0a13a4928871f04862022079c17b246e04cc2c640eda3fa217c09f404980ba114434b8815041e012414f834d01e603b42348ff112d233d418e8b91017e09e43668075238e38fc60286032465012602487ad0d2d01260b281c5180220d414d840f009220540bac8bf1e122ab41328ac8809320540b281c500ba1a5c14d80490eb631c493681750025012640a8919053622fc0b281c5081e46fc324846d00ba083c34b87a70f46309c02482bd253d01260e28d710092444a48cc12b246d1e9e40a91bf08da083c34b805d0f4e094415e907306c6250a3d3c8150c9211b40b281c500ba1a5c2288bcd07320e740bc80bf0cd21e9c6138048853720548df864908da0174107869702ca071422883610faa4ce40d581b503622e741509089267a17d414d8919073e0e6401e8c29078e202438f8bad1a6d24663d192ff11e91eb602e87ad102920d61a38335167d20560b281c525250a6e0e2829a8d2f20540b292d30d2d205640a8ad490534bfc30b481595be05940e28a51155a2af440a833708b21104238481590aa231c77b8ae68fcb0cdc17b416582ca2b5210cc78d043105960b2881504aa0174228870101864d344b6908d0e8a2d045128ac915ce2ab438b833725622bc491b87710fca034c3c78ed111aa0ecc418928e8eeb201c30286030442087c21880e9125224ec0ae4165902a095402e845101861c049a68a8700ba0bb484687450c621c040618b41144a2b245738aad01b61c5c3ba87e515e220a455e875925f2154c0b283590a46029407e4829955a0cdc573871708820d6c856884f16662e0240ac815149e289240ac25500ba423440a8a250a4232a45e3801124a2300c38f481580ba09548468745150e2bc45738011155a1c5c06d87e508021dd23f2c05d0186172c2e78aed0aa616346474775866e2a1c22d8ed10766105c17d8da710691d4e21592de82d70d9c0b58ed4842f278410b46f5812a17c410545af8b5e079c0e88cd08b5f34840e78e468b57235c74d405d80ba2b522d3c6e726563e3a024c049007a45aa24bc55307110dde20a87e48537175c537405d95360ddc969837700ba0d045e19237155a2b9c069845908060a6c1d943778d2e01721acc0951725017602e835925a62a1a153c631080e0d844e4844f08d61d64153435986822f0c1bb923701a6125c4b683592562169a1acc2550b5646fc91b896d0306034c2d784012436213c4188881175e0d622d7c96d06820f9490d884f1062210c2d791d9169a2cec8358b368b5f2e145b6906b16b916ae4b6923701a60d042d3ca4514d60a7452b4497a46e034c1a08a4f148a29ac22c91d9106e2154600847086ef0174543437188ce20c444082f704c647445de90e286b325b41ac8b4d168e2cec83f8b4a86b30d0414c91d905ea09945b642ab8dea0aaa15bc2930b5509a638b91aa842f0e24291849909d6009202ec45b042a09541a08bc300ba1914949835905222b9c55e863d07ee439c427885110aa203c416883d118e085c10c818304d22b241b887450e962bb42f2855f234a49fc3ba849725ed09a61488abd252618c45e3877d19521c34576874b049a46ec2f582b6842f116c1488abd21ce2154463882910a220f4427884307ee2b9c10a86450682085c1348ac9114e1dac87b871b0e3a0ddc5768565820630fa1bbc74b06e309347494269a52644343be81a904d10d6610a929308b60d045568c9f06b22af42908ac9053a2b9a1accc9f0532116c1a083591592116c8ac8bab109d0d661a08bc70e1a2c04856429185221bd437d92f713ca1d4c2b242918c6248cc3ed92fb0eb21c744964269849a034c235826905221b9c13183df1dde0d641b88f8e856f48e439782b70dce14e4590405d88b6085412a834125262bc431d805d1592063c5a087712436213c4288843110220b445c83b123362af4212835915da31c40b9891922290b5e06d871721fe20548bd4295a2b2498445c405d95e2085494986310b4e017455e8bc915da173c14a42a78ea6325c3ff90e3054e09c416b429588020854949840706c2116c90d8853139223a4995405d95ce2bc431d82152526116c1a083f721ce213c428885510a6203c416883d1052231c4748295043209343c682910e8a) (ReplayFast.packedGroup 6 0x1eb42398d7102ce04c469b849516ed0be68df923701ca201c047846d0c922fc45db8bbb117e491410782ab0a26113c21e82f902ce04c4406837d1a6e24445bb42f9977611b491b88bf237e0394403864917e22edc047834f23450aae91b864908da20fc61690571011035e1558269025a035c93992b121e218cc4fc85410e2e174c93c865281af0be495890f10c66192c2e9847318e21b9c2a68acf0672035c38b853b11961cb2239c44d0f9e1eb217cd2b121e218cc2268bbb0f5a0be44f789f913f61dc42a091ad1156220448b83aa85f3192c3e785d30c662b44567854d15820ce406b8bdb0e2e46b43b8853b159a22ac2a1883911be423417c8745074a3ea2155c12d04d24ac48788bbb13762b3c2e980d70f3d04b6134812d22cd04c6324846d0e662114404412d855604b491b80d30262240c52d8a5f0ba6250a098c2ab025a11348df864908da083c32585dd0f5a1f3c2ea908d0c621c0406187590eb623d40c985f509d204c41b093390d1a0b8483289131a6d04c6155812d089a1eb42ea864b0f9e42343ad80c30e0211cc2fa923708da083c45f840f0b0a16e40f581310a822552155ca1b1016175491b80e5237e1924236820f149625842278a1718e20aac8c14a4b9016175491b80e5237e1924236820f12c2113c3188a1706c20adc0d58c2117c5285e318844f17e2083c71589cf12fa0cf24a1c7170a82105e29d88cb082d202e3e187a50c96202c4a187cf0649202e91b80d3184a1e7e5678a9115820cbc38b85410c6a11748ec853b107104b6325812d0f4916e619a879e825b04b43e785b8864b1924236820f01a2472c192880a92c3258456b49559582103c4aa4961959e4c9454848fb98a21e4243cc3ef0f2121165d691da8a87150c06b8c1e8f5b11b410780d1239619cc36482a312c11e7e5f58b628a77220c43c905d0ca5105e2a092a884d309a454f826908b214ec9588a4f246e46fc0698183156e2aec55883370a8218d438b85d3082d14ee134853a8bf30fac3d6453b846e285a14ec44511b509a6134829d0bf22eec98d8aa515420fac9588aab154e18cc2e987710a76194c337c8af11d21e422fcc29d0baa285214ec29d17762a845538635256246fc55581830ee2144c2a08baf15524d148d645138c96281214ec237142909a6289864b08da192413492b1149e281491b91bf108a2fc406980e5030606644038bb70f3e0a7413c82511ae20f842fc86330ba6291447d87170cde42e460f90870ee22b0a47dcac50ee223ec88b4a458a8e4cd22fccae515ba18d42a0871716250a768df8183246e034c19b829d0c66174c2fc8a951526150430e8a4a8bf3174c3198a570bf2151c56c479f84d246fc91b81990c9628143cf870112811e7e13492b10c96281452291bf033219242368bf113c248dc07288070306034c5278459066e1e7c14e86330bf22a545478717082f0fac3b88c1f109e22ac1d98653082e17ec6d745f98c66110c52b8ac50ee2456442788571102220c2d685f90ca50a7622c8ae5158e0a7454c4a45975e27223cfc08f0a720d3c0a3426984d21e942ea8a1d148a288c30e85470c66194c45590b9246e287c069908684d31e7c1348a45046e287c48185410e2e295c509870118e24c8c5104a578e2e150419b8459053248dc06991d91b5e20e42fd8e2084d31e7c22c87c3025a0cdc11b8a19143e284c1f591ed109e20c41344a518a822b8a4a1c75b187d1e7e236820f0c961f3c06891cb0d92250c11b8a27066e0a4c3cf878106c227f2522c5dd0ba6288a4a1c64b0f9e16e419b8943046e1e7a2dcc0c3089a472c06886c919e646fc48988350b7a16e469249c98ba61764575499d8f4a288c50e8a1f0ba61874335c53b0ca504b6846875b08e61d642278c2b0c9211b43e192f9081e04b440444738e02030c73c91bf106a0a6c16a412d81861c04846844f041e19ac2c28251025a33cc15086cb08e50c9661884e906491e7e509879f143d250e11b8a269283154c074892913c2442a481c63317a11f0e2368c19178e1df40da8b5a8b930a848ea447388e606cc2e485671251144e11c851313691eb63b88bec8a2708e42899273170e43c431989bf0ba6293c8df92371372060c06985410e2e1dc4967429d88860a723d3c74520291e7e38b86908f1b389498e4509841e11b406891cb246e1eb48df43ed88c23b221f2c62d12050f662138d24852b46cc3cf405d80ba2b5210bc19b07b10636246818d221d017602e8abc8363036c8ec405d80ba012457a418d89d20e24629818c80bb10041f2834d052a01740d88459155906c6220832923c611c4427884303620ca4238884f069a46fc91b818301a628945278508836346fc0c1883512261924236834d041e2ab4576862d07da2b240d881ab056e085c37c82d105820b345d6843d07920ee48b54509955a23ec56443e58f4e0a561f2834d14160f941a6829508820ca41f9847123c6213c429880f11d24a4c5438aad15da32a4578863b0e921e347628ae687cb14243474295888201241f28941069a2a1c5568ac90f9e102413282951e621f0c57849418d1e25c44f1493b88ca365a496c62314b11a5e34b8ef490e310ac91347a3801e002c0e141759a3e076c702405d8092017443883b5237e1e8c1a6864908da2eb45888b8d00ba244c0ba91bf08da083c53087b5218e)) (q (ReplayFast.packedGroup 6 0x59c4c592d322cd059e1b68167036218741b6825704c6035c8dc42638c3a4b4c8dc425783620db412b80d7054e4bbc13181b0854f06c430d861f04622a245d78a8284af06c412b92ef04c72ebc97a42578362193c969864b0d1e186c30f823108862a245418c71054e1b9c53d9129068248ac22b89a108e106c60d8916706da06c44c5864b269d06c60d8825706da080e96980d6836306c4325868f06da080c41f895506da080c2b781b104ae098c20386f515061574325868f107e0a4446f82f72372154c3198299089e2a0438b85410ca622ac45688b106e22234463842108461cb445086e709ca3e3c3d391fe85ef101c1b086330532151c37888a914fa2a24329844f179222b4541882d0aba31e42bd824b1015098e12b809503620db4101883f11be29ec2b782910c66192c34782990ee217348dc855305ee1bd4541855d04c50bde1b6856f0ee220fc22e864b0d1e0f841a781450f22034c46a88310655098e540845d0c661c5c2a08653115620c444082f70b5a098c1d2818317163f343da8fc88b9b151c53e86530886457445b45a78a822a02148c59b0b05080e325868f04ae06c41018291080e22442278a890a422a1420383611812025442c820b15062edc54085cd1676253c8dc42918406192c34782570362192c1488583249e191411d8a8115121f3c90e833f0e1a1a42148ca7b0c96169c8dc8553150218d42a08653204222bc3e788e905222a1489488d18ee21e422d3c5a7150a18cc39f45a7950218d44a788d1151208ec54142038362095c2d38521150a18cc20383611812172c325868f0e7e46e459d82a7176e1f3c10145a78c961a3c0d885cb0be217ac5418a850c6623448dc8a810a8246b445688b1115e418446388e9253a2a2422791290b4e48aa468c547235a22dc3f18a7d14f60d0422b84432581080e6048463167602542a9820303362e6459b802506b21244183838907ae129c711489191ea2d34105479d8f46495c86880ce8a1f08e4568450782de024c105421d84422bec10e438d958208e44dc425786da059e468846b0c96265c9229237131e293c1ab896f02ce1f3c5c680d112ce235c52f803f12a5059e4cb9237149e192c4b78357131e05bc8df846b248a285c3248439089e143c0b3912504ae341c328867d0ab22ebc4c9850684af113c4cb91bf142e192421c864b071a095c283c1930a0d143e4b783570c9211ac28791a2849f2cec59b41b1842a06c4325824f0d1d0b5e89b879c849f08c456b86ef253a23bc463931f245506c632582150d1e4a4c118836d16c606c45688bc91582117c127883f065e0b5a127c2150462192c3478b63252606c45688bc918e21d6c31781730b36265c22785f1049d06c61b68891107e192c10a868f16c608c42e98637036222ac98f865283630cbc230883103622b3a16bc2d7159d224632582150d1e2d8c11892930c6e2db48dc82a715824c7c60a889123592db62e986370e7d2d8e10a82310c964a4c31b836d0ade2b4c11d829112862d768dc873f8de2151c96a86528e0f4a7456b424f88d616542c98d470d56182c309856122be0e7c3ff87cb18ba1cfc3838cfd1676093c0758ba4960f115c5834b5b89ae406a5a6c361080e2d325acc74715a12d3647a8c42949735147f1828d1df123d61b08c090eb22eda452c06f18911d6610992208d17174c345450f889e03bc452846912de310c1ab8ba5149600fc3ac839c8a0f138426f85590c62143c7c7850711e90e361c68fd496930a945db4b479f020a3c69848178ee228aa171c46b172211341a680c305c6311c96642e3889a0a7c1a680c3167628dc171930d102e00925a0c46304de4a9a59dc2a501ce13ac05d80a8966f154c0b28145028e03ac4f0481781d6205a599d15517aa1b442e24b21a226432a4c9c6770cf2264a589cc3f071e316a587d3432255275e1a3833f13ad254e4a98ef896031bb42824a39868e0cfc51c421d843a08848bc8b9e95f72e7c02385b2958f2dbc6374ac5a096404c2d48e6694df00fc8d74a5f9a8a4a2c7cd4a599f1631846e04a579caa16a480243838c9211a41079069070646fc07783010faa36da525c43706ca1ffc18f496f86362ecc4b74a37869a0a7c2269268942f01dc1be498b81ae02d23c6c5470f1907860f08cce8113023c04449618db208224aaca89264a2a02195c299065647024a0c1431c52051a2ecc61b150515be41f80d7128208c454289410462192c4aa80b5151215bc2ec8a8326021fdc29a8a808adf08c4544856f150125564a08231016a08ec5418231150218d42a0871726452506569864b128202d44aa8a7d15ae24e42ec8ad126021fdc0a7cacf01b6053a4aacad70ade2b3a4a0c0b5047625044a1c5d915a1250653e8637159e036c4a1491181860b8246fc3372279234606b899691973a9c2704845812a262a37ac1730de920fe06b8a7704622a8a41cc61b1551202e0af80e28f5b15045534741868228da2fac341151509a616282c30711035e06b8269154516e619791d88b0b192423692370aa6088e4a08491044613722a1c717256e174c96540d781ae09a4559451392ce2022239c74106d50be63a38ab8825b23f44688bf881af09a409682f901ad0df63d7842710110be68df923701ca201c047846d0c922fc45db8199177622fc922864b05f2113413c8251234e) (q (ReplayFast.packedGroup 6 0x23d22fdc6250f1917de231921e8beb11643f245d98c46298a1dac61d07690dbe220836e8bab25bc8fe45c9888242b22d6c0bf146d169e2cd856e88e7083c7f8415b82b611ca05ec0bd0b9116160e285d48ab30e8c5a141b181e2192c2ac859703621fdc566826708822a94958923704c62b7456c8a4501a642b42e987170a6f14ec42b41b181e2165c0d88c9915ae08c4544826715d22abc31a85410e2e0cdc9588a4f246e2bcc56580d306de215c2e9853a836303c4061870108a242349a687450b0a06c431b823115462b3c98f871701b614dc1d384168a6f4bbc5688943093222ac45690b9111a14dc27285ff202a42a20d8c0f10b2e161438080c308a24d3453e8a771502110431a85410e2e06c485688570a76034c1ac458581e21c040618451269a42342c28c0308da49449588a4f0c921c7c86a87ca8b2f15fc0b8455981e20db42bf91b90ab22b5c1188a888aff099c06b4559818611341b6870111fe4d3441f856f01ae174c2b2823125de2b3c98f85588acb176454085410ab31c5c93c84988a9b15843b043e5812a17c424683e50a4b136c4ed84e2860b0c140bf450f92c2082a284c74b15dd11d63ca874709e5107e891820902a2070a1b7c45724ed0c9627191810da9040e2f88102854f408c7fa85011b09096653e8637235a194c1d38ad082d7066c0b5424d8b060a9c85641b1874e493a078c0f1132e107c19280f10c961a3c0d891b9049a1c1c47788c70de21944915424d81e20c940d8841f0b9602d40b8836f0c5e160c2af8ca915820f9c325868f23721bc40b882590812093475688c91d55107e20f80f10c961a3c0d891b90c6e187439f41b1864a06c21d3c5cb074e160a20fc0f1064a29f21d3c0950aa60e9a1f2c095091a154c62d84db095a19fa192c3e501e20c948dc864b01e21a3c37880b502e20dbc20f865121ce4ca442a441f8462115c53d8ca90b050fce2f8847487cb0c9407891b9046202d40b8864b0d1e2a04378861d0682126445688b7105a1f8c1268021083e31e21b7c36f07ca18dc32580f10d1e4bbc4a18b5d06de06c21f2c0f114fa0dbe0788231249e03c419291b904622a0c2ec823101e20f9432580f10d1e08c405a8171115a2a0443a883d105a151c3788fe707e646ec2bb836e893318d444a43e595020ed631a866a836303c405a931f03610c9611880f10b4e03c405a81b18aa605c4325868f214249d20b8cab3046229e2081c4950b2a36a402740f181e2126423686490a1e06c410780b5020648dc0d18ca90abe17046778c2f12ba01cc4b190dd01ee24dc051862f1029040e28790f101e21264081850f1402192c2ac835306660ed2078c509036203c424a898e81e306c428784990206192c2ac8a01016a48dc07780f10cfe36e42ca90f10eae1d443ff80d110124a6c1ab868a820706c428780b50206159491b4103820615340b8410389320f94081850f21e206c43258b8d06a60ccc3d787cf064a3df47c881a10b4638f224cc5f103610f9605a81030362192c24c8b8d0f5e114c236864907c9126605a810302e2143c87886330362192c2e5923701de03c45c6867f0a4a126445545258ca608e497a43b58ba63dfa0b8c1b1016a040c29281710a72192c24685f120e20ed45dc8b89130914962928171016a040c229850f237e11b41078a61178914960b880b50206114c0d8846d0a4a46fc10781a1033e29844b3843d22ee0a9433f9195100d149605a850f21e2040c0b892730c6606c42e592370ca603bc07888ab0cfe126644091bf0ed618b40c181a1100e16b44b384990ab645dc2cb43e5a37e083c0cf819914c20f948f0843d0c220a9433f8807093216545dc8c530a4a00ec26f4509816a114c32587cf0a1105c6081817086d7068464441718afe472a081d1bf0a1e0dac3d781b1016a06845308c5d12ce040c316846d0c92083c504890b0fbe1b242fb80d0820706640cf846d0c92083c4c78171093217c41f285950c22158408187ff175a03443d0852500764bb21b5c1b10a1e02d41b543e58c5a185c27583e486d7472c404846d0c9246fc52781990bea242c149836b0bed17d6404898f0e3a1c6c0b88103104515962fa85650bca157c32381a30b8201cc07b8c3f09d6027459185248beb17942af864703461704234911100e603bc2fa45658bca157c32381a30b824694367820f186213a42b245f789d6083c8348b2f0146171c29245f58cfe31522e6ce59203e168c803450f836246fc91b80e5100e023c2878a1725a6293c2f8813125d916162879237237e06640728807011e285c2c2457ba0ee213a287d24701d2039433f81a30bca1eda211ce21108d0cae3a5832a871b194c96e83b085ef174c17b41b18362186c3278a97071a143c939438d8c3617dc2fd8ae325a648dc41c80d325de116464241b183620e341d5c50f13810e3695881b113924ac452791bf030602d421090f10c660e343b883ab1132224c42488af114e194c2a689ba884326dc11c8ab286e32b5c11c89c686570f9c7d442f787ce38ba12bc8090526328a0d8d2d3246e293c95880d3139206c43cf8aa28363098c4e480d7088206c422c833707ee095c23882a7a20e194a131c6331d11095e19b844108b20fdc238885311d229443a5879283632a2c5538aa10f5a18d422b8653220e439a0b3c3370be902d60b380b506da) (ReplayFast.packedGroup 6 0x11143ca845d0e162ae43a386231bce08ac47688f109ca223c23b8555156e139c55a44778aba173c2bc848308e62ad427985f3203911ce314868488bb155c8c3443980222bbc57a84218bde105e31383e78aae45c21d7c48d0ff61e842c743ad802201241d5c5f3205d0dce5ab837313d50e363da82a913c90dce116837186e22bf43a38afe86e31d2458c436b8efa10221acc359206e3f7c3c3904686b3451c81c87891fc10cae3c18cb8822733fc7ad81191ad1042e0858113024a32d212cc64504b10bde6dd81111eb50bce7ae87891f1909360088b5e8473004423b42378be63dca115c63b041a1e5449641b5a1fe32cc1d641b18af60dba0d7c6ef0dda2c9a0b8c5cf0bb1056e0088b7481af0a7c2268bd3079e0b72065cf07118102d60d785c28023032c3258171016a004410780d717a64b4c76d8365170e06d40b880b50022032c06b92d3170e083c76d90f10456056c11c89bd137226fc1f581b08023192c4cb8011252505c6065817101ae4b4c2104171819605c2117c9f725a227c2115c29f089a11ac10789690c922e44318870113261f6c83d82f30d0e248471f41b58f9e2e345b080d082b72b345608acf07de06c2078c44d080e1d642ff836101c6302452340cb819608dc0e2864b2526459c324822f15462b3c38b931f0c6a177420b40cb86da192c0658011252619241d7822f237e288c50a8183036a06dc078844108b20ecc19b8a19143e213c42a835b0a82210c46387fd076103c606580111435032e3259167252a293c95891bf21e2060c2e980cb04720fdc4dc835b08ae1dc447d83b08197192c94a9167256243c42e98633237e06640c180cb01e2114491b846d0c92293c1b68ac106b61dc41f3822b075618bc498815b211a1cec239836a82b72b048b380f108a2192c94a843905ee03bc239873b02b6093217bc9bb159a2a8c2a4861d08ba0e32115c7712336225c19542038c8a1df42f140cb8406032c3258b8f0ed62e34101920111e2220c11580ca8407032c11b8ad682bf116c58340cb86e20bdc30f864b22ce4a4c10192d3237e288c50a81b501960db40db91670c964a4c1018a2306b2187c529874906e6057c62d816085ef00445c3837121e200443259295149e126411c82f71371126617b8ac086e3289c00883708457187c11585dd093108ae1158a80882f48dc069841686d746fc0cc864917e248dc10788a3185e10f496290bb06d506362e585530319122603481ba88bf2dec30b416194360584559421f900e087a0b0c16115a1108e0cd921287db1c0416a4203875e080a1dacd6b0ad50ebe2e9801125a6285491b80d30c66286c50f85410e2e14dc2e443598022192c94992d3002248dc0698585142a16143d28a1d1206287c843887b13390a46403810484b31ed42e1424d8dee1eca118c745177d06c62e987710cde0ed2065c3370a6500461188011154606c453e80cb23722b3c31b85470e2e30e2008c24d036208c453e8637019646e42a3861d0c9611ac56784e700222b5c3e786ed1b621e2c3a488e711de2b4c85c884310ee231c322910d223214543e38ac10e1a1dac22f835b07ce0dcc2988a070e5a0ec424483ae802308c423580f1053e0d34126836d019606c48dc854714fa18742288011158209645698e011da60a442e5835912850a460788011049a11ac11880cb036246e430e8a7d0a8e2b0412c8ad30c6e194c45788e90c8a2b041f3836d081243243a5879115a217943178c27228d096631b85d3084622e2126c1b1046229f431b80cb2372151c30e8ab3049a15bc55185d30ca622ac85c8d7f159d09361188ab3019606c48dc854701e20d3423585ad04c62e44567930315ae437c12c86ed0e1a02ac48385148463032c0d891b90462093414883ed14ee172442a88c71502151c95543ed8362032c8dc8231049a2a142a3864b07da2a243e786ed25a24464477870d12a10fb611881b1019646e41268a85052203c4540863508d60a7c1a6836d0a8e18742288e0100223b4c1f686530b96493c1acc3590c5e025407380eb194a19fc8398205214a164a1f6c23101e2004453d8457116e0e9e3f1802086b30d3432290df04b21ed405f80b92386170a148c231150a18740788a790ade148436e8a7b15120d1c1f4845704cf1114820424d819606c48dc86330b36151c118861d01e22a041338597088209342c1878b07ee29dc3298a89002222bc53d88e911a1099e31985470462187407882910ca617ec4588a89118e098c9558a7684c70d3423585ad17220bcc98186e70dfa20ec002907484b3025409e41b181e2099c0658a4503622b345678aa30c3a18d491b92b101a6150c56941b181e24ac48df8183246e034c52780cb148a099c2bf861b04c606c45729135155506c61fb861d088206c419b9139127e215a0d8caa10ee2174c21188a68197193c32384f1036215945678b0914fa4c7c551871701b6032c12c83a70c3e14ec478885a84b32b444a188f8819703c42b2931f0c8e29f4567864f09e206c430f8ab30ade032c455825881972a8c06d80c3101e0fb487f81831582101c2338359019647422b2c64f0c8e13c40d8861f046229dc22c8337129203c43238231018629e42b2817307e5159632382310c9e29dc53c85a7162a1592327c0f101860d34422464789e2186e07881b10f2e192c3e845ff880e)))) (q (q (ReplayFast.packedGroup 6 0x3aea292c525027d1ce604a834d001a002c05f84950e3a0174313855722ca1ce221dc43b10511e9630392248d2708645ab46878c0e481a30ec773242d186e3148c7b21f515f681886ed0fed13b615080b9015213b467842a38c8210cc14f82a314923592298d0890031145631592888a1f18ac940445d88ba187419b86868a07039491b42fb884a105478882fa88eb0cdc1d8445d865e0d042e4437786ee0eae321930486ef0ddc6ec8aa886ef0eac22e83771bb2155c90c8475260e3ba42f38629015e2abc2b68aa7154a14f4376902c88eb155c90c83771bb2290c5a78403088a319a22ec45d1bb22a9a22ec3ab1bb246fc0c185572432117438688090ed628f4557445d8756155c90c91bf246e190c2cd8dd908ba088c55785f915411176069863908ba281c552445d90fa418455292d1155d10be23291050c860884929855504450eae6ec8aa286ef385c6ec92b1246e46fc50b80e5033202242ab8530841b2e0c1bb88d482cf189c78c408f95220eac509808f046626ca047c08f14ea186c54a8a911bb2059c54583ab1426100c21787cd041a2a7489c853510a22a4c83082571bce17b454b442f811e29d4236861b152a3764545864320d22a4410780d123964b5c22e86c9052647ac5498b7b0cf214d454e862b049240bc3d5857d0ec90eae30d842f07562a72217c08f14ea11b430d92451532385c54783eb08ae111428a85ef085e45642388a8b069637644d9442f8c36023c53a864310a24184968904f1525023e0478474841b186c3e691931521023e2178a130c36023c10686410f9a2a4454e87950be6450c2ab87630cc22a4c3848a970c324b4437688e711de21dc54a863d0a7a140c80c42f18252143a047c42f1426186c04785e905e211d634989b285e3496430d408f952210bc509861b15321a4c4d9808f0c82375490a8a97152618843d28a9d0e120bc428a86ed11da23bc478840712963fa444788c70e1a11bc23a872c8f4b4d4430d4693845a2a42217c22915210bfe225842e85b7188c2ee421784220b6c17f8216885f27342ee41ed841e0c045ef869283cb19dc61e41e39b1e44b497941e183c607840f681e51975078e6668e4303c6377216fca930dde2b820a0c05b19b210ec21780050dce0b7c0a047998fba1e623cfcdf903b6342a3c6cd33039e395a0bac17503ce077466247598d9e1d643c5ca4f25291d6620083ef0cd51d5e1aa875180921f3a3a5c53d02b51cfe37f82d48e7714ac2a7442b889a10f419e83cf017e10aa38ec0bf24b91c6e98593130e4a40fa23fcc0f08fe3a041428ce08e0f40ac8218d8b09fa1fda380c44d125510ae2158be88dfb004437bc44520791b7685385de80230044505405d80220172024c011009102be00880ae8d9f00446004691802225c2345c01112d91a1e0088b248d0b00445a8454f8022153a337c01115e9177e00885de8cd700445b3465d80222c5a329c01114e119460088b788c9f00445a5464b80222c6a323c01115e118de0088b7c8c6b0044543463380222c12318c0111619187e0088a248c3b0044596461b80222a6a2fdc01115a9179600889588bc7004456f45dd80222bb22ecc0111389174e0088ae68b93004459f45c3802229aa2d3c0111639165e7e88e450b463ee22c2cf4d1dea09fc7ef45838bda16522bfc077224115ee26e865d09bd15e60778dca8adf212c2704565813a04a46d6454995ae08a45444547853e414484840b58efa02d22a1c5e70c7e413a111c0e5142e11b40d588b302ca088a2a0cc77212514ee30491f904f114de01883228a671dc42e7919b112e21e223bc6a11dbd11766ec8824884311ac6b243f780222b221d8c01115590eb6958894c874f4b4c0088049140906d60c7880f108606d212bc62912110866008821915e2086404782ad04ae4d4455d8af320f22a1210cc011011e086402484f3074d0d6e008835a874f0aac008804906b72bd483c8a868557004455e4219811e0ab410c82579c2e37648df82ab0332095c43f845284af48dc236820f087a437412b42198c82450c0478421055a086453f83a7150508669a8808f06b6116c873885311d208644f18438874f1bc42e785f3205e1c24385837120750d6e32084211572173c8a18421055a2ad437885f3157240bc55f87090e163692126c073084d023e008808f15e2023c1d68af3075a1174047835b1bb2385c59c864315560cdc126435b95e62a14320845b068e09361fb894923c61894575847715b9023e00883ad011e2bd4047845d075a093470b8dd9167a0fdc2208acb155e46fc3b8835b22b2060c93083b0849b023c22e83ad151209342b68438849b116c5778219074e238210cc74b0b9e4322047c45d075a023c3e784f30022017454d8a870a6608641a3824c8a67116c2a98999068e252210cc0950022116c1fb8145028e034c05f80c324222664564894902d60cdc9818aac811f11741d682190aae46fc0cc8c3b246e24a4047837d1bb2385c298c5f30262138228aca970bf22a3a10cc4210a2a155c10c45158e92387c54188ed0b9e462a10cc6410c76116c3a483f70be60254330861910b6252447388ed0652203c474814501a60862279d2d3140912668df8771217d11761d68abf1576004455e83ad151a190422e8a791c2e37645588a9f156e17e429a8ab9156a11de2aa918688bb) (ReplayFast.packedGroup 6 0x652027c011015e030c3148555009e0b3415e82c91dae0bac16a8523009a321c30a80ed099a04fc0cac0e908da0cf2076c011015e18a42aa8ee9002202bc2aa86290186013c166852314460b541758615190e0af400c85ed06ca2842027c195002202bc2aa862901860d3419480ed0c36147c16a83ed225e1394308860d0dce0b04027827504e61b540c985ed0bce452c9068a2302f60a42139c011015e030c2aa80ed225e0b54160862904ea09cc7748a2284eb103c00c841084e7004405785550c52030c076851f0f4a0fb41a6861b09d60b5402782d1058244bc1948273056200f413a83970bda05ea1cbc34d04e64834045833c84eb0d3400882c10b123674434914b003209d41b28a29102e3cbc51543658c763074510853314310ac605785550c52147c3d286e70c22139430d829105620e5c1b288ea856317b43854291815e4b0c1ce82b1230a0a445148a3514620e9e22c801e8523116c1488a26856328b456b8a5d14ca08aa139c13f12ea45aa027c011015e155407682d505a20b04061912f0c3646fc91b846d122603a421e81571252013c2f3842f252d03b600880af0aaa030c1a680ed04ae132c266813f01ca03a42488dcb04e6103c8b540ed802202bc08280ec854334f47e041058996087a076c195002202bc2aa80c3069a03b4320821f05620adc23383a7027e45ac173841106c2006448d82a10ef604141ef43a7802202bc17dc4cd043d0ac620784cd22d50a46222903d0c462882076c011015e155431480c3069a03b414886670f4a4854291860f05820b4476384cd14950a461a68011015e030c2aa80ed04a61fd40ca821f0caa09e6233934a84a70024902813e843f15544ca41f38b42168c7324195802202bc2aa86ff091e0b520c2c4291751056e3159348829b05640dd4133815e00b42a48ad1159a2d6431086ed0f31036e7d78fc709f635e205cc229159900b6057854904520ffc2228a7f127a29da00ac3cf218d00460c280db029a00b40088557002a02541a6832901721114099917102b6182430c8629017e0afc0ca8209040a0f840408455207a1bb48408ada832b06540f984db0d4a45ca0f9c4b700ee492a0cac4e109c601dc8b98677218102e60f982bf032a182405c834d029a036c2268133230610e45578a8915960ac457941f381b605340168011012a0d34099815a832b00442ab802d22e1061605c818515ad02e605c8010830b053401680110aae0d348b88629029d056e2ab813f0a4a0fe48b986770d4a15ba0a7ca7d154624e40a78acc81b70534008802d002a02541a680db02b6102420f820a82b700b4008855722e20d3404a8015005a00440a680db0aae180c0ad8467030a08141e381a507b21f2a0c2c01108ce0d3404a8015005a053406d8557224614ec925813f0096357407e40db8aae056c06d840882b7082c10481511abe16340bf414d805a004404a834d0aae4ac461d8e1702620df42704133889a00b400885570cce005404a834d0c7e485c0c890fb0c0a18243158133034e09e409f83f921120534105815b087a19a41ed90d923d6136c2de87ca82b711343dc85bf095606541728137241905360f8814d0b7e12ac0ad8431030a06566ac8253223d061622682e5026e0e7a0adc44d120a1f2c1728a031dbd05363dc85bd120a138438091e68267485c3048605032218fc2268667040a422c2e0861d02de12b43dc8e8a81b706a43be861c80230e9c0248015069a0ca406d85c90d0a004432740db869a012400a832901b618c432e85a70023004400f40db8bf601243378461002a0ca42ee801f8c46007a05cd02f005b17cc2f5805d0092005404a834d06521f3c1d3802d01721c34099814d08020ec42e980db0cba192c2d385f90c65036e06d82fb0c8e47241fb414d8b92194431b8631056219aa099c6910b92118431840b981720d3402487cf07623b342e940b9869a025400a804900ba1f3c1d3802d089a132c26887330e3a1f1421880b918d6353205cc2cb05de0e24337857d0ba614f43fb402d889a101c1b08467005a26448638b9d14962f9c60d402d88ce0d84203844d052621040f991d1032a1b3433989fd0cf2475c64d40158be200540b9841700b9005604a820b012a081400a86270c5e01743e78407017218b43038603012a0d340168cfb01ca04cc0a681390926056c27084b10e0e3b7c950415ba3ce12dc84e41398b2a460487584e2805b0054313805d080e0f8405c862d0c0e180c39c8095069a470c016821e81730054313862d0c5e186439c8095069a0ca405c813905a6082c102880707c21f3c33781850fed005639c8095069a0ca400a80c3017204e4169820b040a201c1f0815b00921f3c33787f7133206162be86ed0dfa1d2a0adc641260900561f3860b07e61ce404a834d00ba1bd410283e1080e1eac0c2923f0b26158c016801519f603940e1402d80921f3c8e283290522201c09f84c70cde1fdc48789990dda00b437e8dd70c62172406d815a830b012402e87cf069a1bd420391c5089a02543aa81850f4e0a4409f84c7121d1e9e00a801d0542070c172892907b61e9a3d5c05d0dea0254102844d00920fcc39c855f2386164c10982a1030a0b9432288008f4f1b6c054460ba4b616443058611043f4c1402485950e8a0fcc39c80950652149429c813319f6087c33787f71332)) (q (ReplayFast.packedGroup 6 0x11567ee8fc50e4a3d720f0c3e91db64cb20ebc0a5028507260f081c9039a075c65f444f8da64a1a223c01d002e03f2220c4051fc5076668682811e2d07560e581d903aa330a21cc4fd174110de3cf84370e4234140ed8df4886f34340ed8dfa834301240d042bf857e18ac0d04435917638ac0634117824a045c6ba42e18b3a0b821f4c40508020fbc529434d81b635cc27c8d7483431764880844f252a0fa420384650faa49240d080a313aa0d3407b43e987ee17642fd85d30a8a10d4878863907d2176422b834b086a43c494a8771237e060c29985dd18e21b9c4b288c1119a210c3f1909a886b4ac494a420d8bb60832078cb9101e110ce2238749194110be2028c668857157c40042358de2152c11a441f9bbe02ba106c3f10e8e08343c744178c7e053c37243ff845226c21fcc14f0b7d0fd694c818525250fce235919687db025c03684d887cb157447388ed216e1f821efc17f04090f663c59298879f1ed451743ad80e62edc6f542eb8aae0baa171c625160236ac9684263875a16b42358b9126060a7c008826305c61134276839f181a155c0a243ad8b5a11ac5c893030022098c171844d12be151c05585d30bc619bc31286ed0a0a21dc47792d10bf50e7e652842a873346fc0379236872f0aac22085fa872b173c8784371814e10f21b2c84f108612621a6c43718810cf623287d5044206ac91842ffa202207c4a642f1875a44020c4c18903162c0a175c5f301320254178814485b30cfc04742d18d4e479a160cf930e423e5215fc62b009106560ca8bfd04fa27fa15ecfdb1de20a247c942b18626455a14dc463110909de5fb804b20cd0946385817b005227ac704419594e63c720c2c5fb04ee178c0c2825125a611740ca8459011e1bbc22292370ba6034c07287170b7241bc41988370a72418442a82ff22720f943674277830a065429a85d284a711341708da105b90946128804904a613cc0574253830a4b4c12885fb038a094c34586cf08ea2664222903d0dda178a129c5fb08da094496981850092083c52780af04a611341b088b484a711144cc83b10bc60aac19b84590dda0fd481e42518bf60044061923701ca034c9698475030a11141d88553028e02448df818311661cd41fb422387a600243e54195a5a60ec20c2c0490cdd04ce96885e2813302542ab814680eb3f747ed87211f89013637f804c809f1b7c291404d891e45f2016c52b01321cea00ac68d07ad00460168011252648dc072802d00ba03a4107846d002a0d344898919106a1d5c0688a0304a6235c487402d809a00b4027834d0e1a01d43218835246e11b448991bf101203942589305030a136c0c985e712ce088c158407583a61c5c53b822915450136016804f00220d34320804d14060a4c46b8557260a09dc90c875f246e01d409a920501160244099921505aa44bc05e87bd05820b341688275067a16141b8822916ad04ce12880b91dbe0a9a03ac011005a155c026834d1406235c13b923724321904982832909ba138c09f89d10b96030c165896b02650136026802d009e155c03a8185204a1cfc1284075809a155c812802d009a155c0c2804f00ea09420c2c913237e202425884dc80eb0134320804f00221fd413c840f080a3f72026c641009e004402681930aae10cc21a846d04ea10147e4825100ea135c87d404d8d421a9c016855705aa155c320804f00220d340c2807f009a06545ad404d8aae013469982811e7d06163209305009e00441a68251246e244c8df880924de1af40c24277825e137427186cb0bce212a139c55508e509460e9853d017302e453f41d3950208a456741958b96077c0e992671c2248f472b4075809e16bc29c802d00220d34982818513a201d487784dc830b16bc0c281db03ce381c795815102f205ec12882811d5d06162d78cf91a420774663815102f205ec128827f19c9013602687d70aae1e32026c5571a66079c7e4402d8aae0614026804f00220d34194821f0c821984315802c829f1814471402d805a053c2a44185809e004413985ed099a06140bd841104ed061626685ed04e6155c026804f032a48643208185080a363a0c2c011009612ec8a99145053608f416c81530d5e42d48a583950186061495f429b889a00441a6914518ee00740a980fd07320b2c09f4195899a17b42ab804d00220d340ca84bb228a31dc00e80fd027e0a4615f8274832b004420785ed0aae0d340ca86af2432190415b875e832b004420784cd009e09cc8938195057a09d213bd32d1b1d09ce0088273099a155c026834d0bda179c26581bd196e09dc06180f3027d09de6ac8dcd0936065433b8411162245aa0cac44d190103b61cf8361081d01362ab80ed032a0134321820f0022140c20784111b961194226836100962e741cf84ef0d5e486413c89fd0b16452a076d2370022013c097829101d2140c0ca804d069a17b48df846d0c86083c14d82b10326179c71582b7228209dc30b865901da070213bc4ef0d0209dc8b542b18c86083c33d8679228213bc9598824853711b46e5849b2506280c28942918c86499c0f5829b237d06560088195085e103a0cac25701861334265804d032a094c8b542738b0e0a6a0cac0c30c86095c266813f01d2132c026834d101203b68f4916a809b083c16582bd05921acc0268c8722064594266813f01ca) (q (ReplayFast.packedGroup 6 0x129c74e87891d1a0f1c8b281bc894f1b0c2a8858d0e6e1a8c0708eed09d24ad425387fa87f33a5c2c68e950bae173c2cd83f90ca602bc246862d0b5e1b0c2d68e1b0b863a343c4837b1d3916b674b83f90b1a3a542eb80af09e2173c329848d1d1e335c017848710ce1fc42d180551d22021c25e85ac8b8743a41e38eff0b1d16be2c68e950b3615d674f92290b42386c7718e9087f33a5c66b858d0b3600ac74886c507f248a47678e1a87f33a5c1fc8cd689533a5c0578e9b0b1a133c26a807f0a52170c34384a7245d0fe60158e9107f212dc74743f980fa386c02a802b1d221b140e2858d1d2a00bc25e90eb00fe3a74091913a850f01f470d805500563a4425b8e8f005e12f403f86c5038a163474a90eb1d3a477c43387f1010e04346cc91f3049a3a643908e9a80fb00ac2588e90805701f42c68e950b5e3a3c1fc802b0b46386c1e98d15181d00ae74b83f90b5e3a3c02c81c5098e01fc2e483d31cea0a1c35f8e8d095215d44398de10fe200ac09180868b9301f42c68209040a15d62d78e8f0b1a3a5402581f11c36168c2ba8e970d4a131c8b945ad824601fa2bacea10ea2071402c85af1d1e0fe42d68e9d0b1a3a542ec85c90aea37840258123022a042403f8d550a2236622e4c58d1d2a177c44d8e972262131c252854500fd16b62c68e950d5e16b42b685df113644c425486b71d2e483c74d45ad8e6e16b485a43f98b5e3a3c02c81c50b1a3a5474f85a123ba21bc43987870f06227c3f88e8d1d3a3a5c2ef84c70ada01fc1fc838f871e16ee09185d8871f03fc02480870e1600ac1c78de087f316bc7478e9f0b1a3a540e28e97098e01fc2d091dd10de227c2ef856d0f063a74351886d111212741fc90f101fe0264023849b241e13c474d85290a9d0fe631f83f88b5f127403e81c50b1a3a5424184db0b5e155c2dd8e9f0b4247744378787113e3a3487885df0b8a15cc0f88de08b7707142dcc58d093a01f424184df0d863a541bd86d51d3a15c48ef8863113e16e22d7c58d093a01f424184df038a3a542d7885d10c644c444f91dd1d3e1b0c36a90eb1d3a15c42dcc5df0f12166c2d18e8d12ce0f1c70d45af8b1a127403e848309be3a548ef8e9d038a16aa2d6c1a10ec916ae351858d1d2a1b541bd86831d3e16848ee886f113e177c2b6925103421d7a2cec37b1d3d163674b811709ae335a08bc11709a201fa08bc53900fa16746aa8119022e16746aa811909823a442658e8f09f6163446b86d51d361ad429485b50b4f221c2a7458d89823a442f9859d1aaa04642658e8f0a721a846488e9922fa163490c89d88b3b130474885a70bda17cc2658e8f024616740e781db1c36378402191128b3b00bc02c8087015e1fa43f584f12162222489985ab0a9d1636091802f0a72016403e81450b1a167404380af0fd21f9c27890b1226244cc8a885ab8d2a14a42d545a789823a442658e8f005e14e402c807d024617640a2858d0b3a021c3f487e7216244c48a8853d0a5244cc4fa8e9a8b3b1adc35f8e9b001239d22c6ccd7028a051c0ed81cf1bc21b6470d458b94fe08b44de457d8ede1e422aed257027d0a8666a82a11f6e16a47eb42a18b460a821f6c3ed09c5148e4be88190a45151e6a3922f020242ca23cc123022232ba22fc64908bd03c623180f080bb012402e866e827311e42e9405d830a18d42fd845b0022061402e862306521a3c37784010ded01762ee805d00220ca42a383f502e6080402481850f9e19bc34786ef0be2157410287090fee35248cf88ef118e410c39891990a723d5409c82811a8e3c022aec5f1091a154c09c454787ea1bd402e444b8896023a121d23b17f61b24121445fa37e03448e592370a26117a20ac5c5097e14ea1a2c21304222e6a100c55d03ea08040fd85470afa025420a858b0b0e0d142c689bb08b60d1c817801f138d16361168acd159e14fc2c38621045a0d248178ad70b0a3aea1a2c345136110562a380950afa1574100858d082a0d168178a7f151229f422283450efd105687883e1045a2b348178ad7082a2b042038ab31b6223bc46385938a961bb475f44158b2643fc4098811082a2cd22c9c22d01aa2b3a2c6c0950a8e15f42ae820107c226f44d889bb08b60d1c81789c704cf1894133458b8c4e496c2c4c63f099212e40a785c08b0f2b44541822d138116162c2822d16b22b5a2c2c9c10e8e271a0d7c1af15ad15f61008f270ab90cd61a4833513bd15762ae80950bb115e67ba8f3904fa3b2a2b7cf351ed609f475e455d81fe4a542a3c1f5237d1266116863483e707cc24c453b8bd21872292c5550c3500562338014816b191405a451f821a1cea167c579059d11e6197847888bb071422e451580222442289c5bb0e79143e28781a08a0714540d0437786ee0612124c24903410afe15f923286ab17b40a78c54826704cc337434f869e00441aa44fd845a416c53f44f39f6a3d643928fbc89db38dc2d185a11c7507ce0f98e5d0b5240e225dce351c6e16947bd44999ca240242d2901088eb1b8c30b42f7a6aa1d02160c71b05824c4a08fd1031dd1045e0a385d880f31b4c03c863f2181042e08582f68227044c08b811e88e7100c4f4446180fe34641458f5a88bb083c1ffd16307fe26ea0f1d351009106ee0348bd9221206ea0eac20b03d602ba0e4c1c903aa078a20fc205083d) (ReplayFast.packedGroup 6 0x4ec04486871a69063602e8557069e01742f481d50412069c5db82a50426004420b846b24322f8438480b31e51061610481d509c60544973413d82c205ec5ab8e08827322ec71580ce81b7036c21c834c82674b4c1a740d980221524225805d0c824c1421780488167023c37882de815b00440d7409b8886023a024ca8304522b42019c0b3252602b42e9809b0066023c13183b10bf60124337805d01b214d442285e2815b026c0248133016618d41558901015904ce09983f70bf6026c02480b30c6a0174019808f0f9e03641a38e3d1f36063c64888d70c8e39f436a41338bf602cc31a81830452187c04d80950ba602cc31a863d0bf6116c02e804901b204f442280d3214604ca06cc5d3013601243378033011e17ec05580c305c6178a059c1850137176494c929501360aac1788647237e060c52783f7069206c42fd409b8bb24a6494a809b17760fdc2fd81a10cde11141d891bf246e060c06983308137026c0d082388137293c1fb85fb05560f8c1cb845712ae191c1a4836508e100ce01983f70bf60f6406c83b125a618d404d85fb01660aac01983f707b20cec20381a100ba17ec3e78c9c81b302cc155803307ee036420383f481b302cc15581a1030a18d402e85fb065a1f3c7b386cf01b220c409c40d981660aac0d0866f0dde17ec221882b11ce261c6f3879b049608c42ee40b3816617ec024818506b502ce2ec803307ee4a5432482fe815b0db42fd8219013708a430f40338bf600cc1a0866f03420aac1b78855118e213c42180490bb2026c23580ad20d6229c323876b0c8a1f2c38686750ba502b62fd80330cde01242ec89170931026e1d180330cde01242ec85fb06820684155836f109e210c1f18443055a0ec41a98299045a18d40568de31896102c48b906b0136301a056c5fb05560dbc427884307c60e8c627840b122e17ec8358c0b0137068c32340338bf60fac37785fb06821e5c3ca84570886179490d86f7109e21442fe862513320b6c418882d20c21e6c056818d076225cc14c898705ea00cc06c85f50d3a026c1af87110e2a1f4c3f98239016506363a285fb08ae486c427884305d208e42ec8c3f06ee18d4323818f1ac502b62fd86ef08ae0d0420c85fb04ca110c377845724362144830879b0e8a215446383410dee0b6c4cc82ab015a1c3439685d30a8a17644c18377252502b60568425052e17ec13283b108ae486c42787970bf6115c11c87cf0bb2034488c846b00ba18d40da8646815b17942fd83410dde115c90d8855118e1ae4221885120c21e6c42988e9105a213c37b82db133217f43cb8795055a0aec06c82b9015600cc1ae835f07521a74395826b09a60abc3ec80ad10f206342ec44d38e1e174a254c4eb12810df650b874306f903ce2aa80f30289129e393904285ef4d5417b8a3e894b130c260916a82fb10a40be44a38a5214ac6e3448d89a631f2170c2e10711121e2e68a570b4a168472741c983720722242c0470a210e3e07f83398b162b320e6ca81045a2b3a03ec339154501562f986270cfe12542c8854d0b2900ae02a81f519ae163474a81e9005501560fa8cd700aa015c70d8e7500fa3a348cc8e9680fb07d466b80571cea016474886d300aa386c2c68e950f121e1c74e90ed1d3d00ae0fa8cd70b1a3a5474b84851d3e1e1c3c18e8d1d3a121c015807d1d1e131c25b848d00fe3a448ee88730fe20e3a03ece970b1a3a542428e9f0f063a7435181f509060c94243858d1d2a121474f87831d3a3a5c0fa8cd7097a16ac748402b890e3a5c0fa8cd7015e00ac74884bd00fe16ec74b81f519ae00ac74884b71d1e12f403f84a51c3600bc243858d1d2a121474f87831d3a1e1c746807d01fe012404387ed113e177c0e6856d1c323782243ce97090a01f40fa84871d221b1425b84bd1d1e01fc25180af094a14ec878884b028912960fa8cd7005e163474a84851d3e1e1c746807d03e237842b981230bbe43d404344a39d2e12dc25e86c50c5216348f986870a39121e2c68e95090a3a7c3c18e9d1d2e01f40fa8cd7005602bc2a8807f241e3a6c294854314d112162428e971a2a3a440fa8cd70b723a3a242ce9700fa07d466b858d1d2a12dc74784851d3a477c2b886dc890b0dec74b41f583ea133c74b41f583ea131474b41f59d1e01f40fa807f0b1a3a5474884d9090e129474d8529094621ac85884a71d3a1e0c2428bff1d3d129e748858d03ea1364243807d00fe129474d8529094621b444486a3094e3a3439090eb1d423a6434186810f421c0c5aa875f09e22c4c2a780ff1899129e2c68e950f0e1672252ce910b1a07d426c84871d1e01f403f8e951a9e3a642528e9d0f121e0c2428e8d1d3e217476c9131229e39d2252c1f50b1a483c26c44878b1a3a5435d86b70d7e3a7c74d8e751db23a343c4920f1d3907362b981cd0bbd0fe602f852b0b4e1292143c53d137d07d626a8e9680fb3a5c2c68e950bae01f41fc84c51d2216842d18e9f1c3607d475087b5095107d604a81f50eb23a3203ec58d1d2a166c24385af00fa386c2d18e91098a0a1c66b407d8d86163474a807d19ae07d4746878921d63a72243c58d1d2a166c2ba858d1d2a175c057855100fe13c42e7859b094e386c2d18e91098a12dc66b8e8f00aa00bc24388670fe2021c08689db1b31129e2c68e950bae02bc2a886290b36))))) (q (q (q (ReplayFast.packedGroup 6 0x3e02039c033015e150c008855501d605144ed8033015e03ac2aa85430022051412682c100e6051c061816281d705240198035015e1554008821f09ae3e0201ac033015e15543148ee9006602bc07580350aaa00440a380c3028a053426e8073049a0b040b1d0c1243207920a6c033015e15540088035028e142c06081450c5205346b58928829b00cc0578555002200d40a3851902c648540a280eb0582093451187b5049e3dd462c8f990a2e16a471c806f0299093e05785190186030439382f7000a403400393030a2e16a40ac8e6282c700cc05780eb006a058c0088655094e3e6a0b1c0330aaa00440a3814509c243ec27180730c7e146421382c0806b00cc05782fb006602bc10f803502930d1c50d4035806602bc2a18091143e130c51180eb0aaa004418b8a15049e05241928f751ed60c9c29584a1093e1ed46de8f99025200243b885a9071235b47898e390a3600d413682451f2e20846fb90d70aee058a193cf750a523e52192c0330aaa00443d28a59025242f218bc033015e17b42aa9219143628841d38a2681d702bc17f8033015e087c0198011015e1554192814509e203fc26584c1064e0ba4075831b062e0abc015828f04d6107401c840f10ba219c1d180fb0fe20cec140808700b23c3219dcd0319d60cc603286bf04d90c5e05780c3147103ae0198327015e0c9450f84c1099617b406184f101fe0cc4392872701d60abc18b8cf904fa339218bc3171d820a0479b4317805e0cec43387f1010e0a1402c8f3a81d700cc0578325143e0c9c1988727002215540a280c12606084407584cb0d8e20141888317130247cc49286711d8e10441c383b6867700bc20e91331e0a3bec34d91a91e050cc601984c1015e004419885290e423df47bb86550d42479c87b43318982132c278801101fe3de46868f6f00b200bc04387e9216210741984327806602bc1928a1f099600442aa81450176030c17b832712ea285438b832d1e2e34341408331855e045a196c0330c521b044d590530e3d0c9e01980af0a86030449a8130864b00cc05784d7043d0bfe01985550022051c26b84cf0a490bd605780c305ed054601980430db205440dd918d2225077e0ef81db1a710bc62b8858685c701b421342dfa40600ca16ecd6500650b6e499803285731eec1e7428f851e00ac15c92fc851f11ec147895a85770f6c8f942b984fe0a3467542af8022154c0a380c301610aae0088144853323f417e8bf8852f338c1428e82852b14a42958f61001236ea135cf0b05023402023c0110082011a132cb6f05b9098e0f7848c84c307a4978424b8b4e4542124c0a5013a42f211cc6ab25c108c62b392b884333ee42678fa6842f135c7b94047808e051a104c46d049107561ff80ae836b16046a54185830a11d20d0c74713a5041e6b48f5b020e36ea0cec4ed0975063e0c781e703ba32f20c7ccff03b637ca0c6c3470669061e1198acc82d7234c8a8413f8022051a099c133027726f437689c6826b0ff4559413389fa0e3c3768ad6825f10a46f4412b9996071c65e4103802215544a040ed9616061c5b240e78be6276c26d40d995a608a4542405d81da1042008c05d002204cc06c405da6a20172056c75b0a05022629e8505109a1cc2008c05d011217cc0088a1a81371f3421040118136289c02e89470021026e04d845b01120174194801f0bda288204dc1331421022602e821f00230174057809b031a04ec2ab81a100ba0044044813509c6011c067801d015a06a48c683de815b022400881a1026a138c02380cf013e138492b812b069e118c2138cdd064d02261a7805d0d0e0044056813f040202248178452815b0684008812f060e0c3c27184e101ce02b4974849b178e0672056c0110342138c13084e100ba06a410c818f250a02b446240e781d6039c097801102d619fc08193028113118c09f8d35042e02220d0c1a1036a004492b813502560174333834f08c6075492581a9178e1ed429d41d5896e1a940238d2523ae25ec06741b583420d3c04a813f01ce0c3c0758bc7249606d4352802502d6126a0dac05d03420d3c04a813f01d60c04231924b00963044817801108a63fbc1f3805c831b02bc04a80af0136101c09d820903aa21640d481a5031a068466e816f09c24b8c92541a18aae01720c6c05d0aae101c02e8209034a07545db816f0336199c1a7846326060a9475a90e2827704ec057409b815e026c09dc5f300b9026e09d805d015e068431f8557012a485c304809b02bf0d3c204846b21ee232c055c4ad096208145a48080813701742ab92170c5606340088619012a0f8409983290e1a0d3c187813f0156026c56b844b0529026e04d907d0dee20bc22b845b15ed026e04d815f08e246c442a41af8a122afa0d3c63f22aa1b9495c40ada05e02b20d0c13b00ba02bc0088557012a068433b81a7031e136a0d3c1a10cee01742ab809500221a940c784e0834304cc02e8557012a0684192910322e201720d0c00d00161e8c1028bb70811067633b818fa182212c2ae418d802202ca0c2c3710c2d04ee057809500ba02bc2f980af02760174104813303aa05440e1806f00221e742ab813e82770174057813b0aae0d3c02e85e90c7e46342358095041207540c2819d1abe064c352813f09b60c3c2de90f6827702bc1a7805d0bd206440c6812f026a) (ReplayFast.packedGroup 6 0xc9c3048bb707220dfc15291ee818f0e9c06381a90efa1052063c04b074e13642ae858306b6053c1008095034e031c2de8f3d02de057c12a8e811c4e13e41d289bd0a8a2da20b7c7b500e9057e13f82550f6a1c847a540c7874e053c0d3804b02be0f7c19382010b3607143b981ef02de031c2b981f0818f380c0638dec83e300dc2458863113e177c0b7cfd11dca09fc7a1415f8d3e1a64778409f8126027a063c27f1be1027e0208201074e166c0e284bf09aa027c0f78fb91fe640247068573006e177c44e90b121ae122c34f815f1d961fe4001c36d0005027e1d384d5097e0804103809f16e6031c7dc415f9fe61a6c80740c7818e402204fc4d5097e027c765411f872626b204fc4bf040213547dc83a704622e6c92686110b8a0d1404a827f05123ce47ba8b3317ae0f441e58307240a027a063c789201d02ae1ef83a70832157c13185908083010426484188083010405586b308f6047a055c4b9099e3b2c25c84830402086426783df074e12e42648589029e06a4372827f1e7102861ef860724721ed4192409f854a34d490483228113031c06680a10b0501fe0b786c50e3214840b784ad0d8a473c1ef83a725620d6c23a82f50c321824288816f098a12dc25686c50832012c36a90eb0d2a0e3c1948011069e0d5c0f8846b053e1134172809f0156456c0af832b00fe02246648d2b08f315cc2c340898502022203fc07f08f204ec77e40899ea2022409d432b9a763bac1408f4682bf0044288832b00220ca40af80890a7d0cae195815e871f0e9c1ad804b0b3607141478d0708fa027c6f582d9005609ac01c85710dba122a044c38f039a045404486ed09fa2b5a29fcd391a5234bc27c81ff137914f678a82811a1510ae8fa841c852f0a5c145827d19ed05be1d383df029e16fc68a83a702de10ac631820109b510ae1ef83a7029e16fc1ad819100960e345cd84da82df0e9c1ef816f029e17040f784db0d4a047a154d25f05510dd61598213211d06861ef81a083f7157c2c841a1870e10aa025c47505ea0acc15d84750832068402583a706b6138c0fd81ef0a7621a48df837487171e247fc4375874e138c04a847505660dd40ff916e86eb0e9c271809508ea0acc4de83a7137e14f48b7433383fe096614389bc83ff0ce429f81cc83e3336c2c341a183420e9c1ad841908ea0acc73741a1834208041d3820708ea0acc20c823905ea0aec26c85bd06b106861d3847505660bd420c8205041606a40d08d590d5607c427085bd08120d6c20c8e6f1dbe46d462241f183421aac1d3814f07be12dc1ba41a1874e11d415982f50576138a025c04b21b1027e0f883df03fe053c2e084ad08ea0bd4304853b0a2205bc0b4838b0f72027c04090890e11057e2c281a10b0d027604c809d0289027e0f883df03fe053c2e084ad176e101c0d3816902de11d417a86090a7614440fd82590f72057c04080ab2112028c04f8145023a0ccc4ec8d0b1e2a16be140802a8b5b004476e45ab80220d5a124c0eb0f9500ce1248032846308c401945a7a3f600ca10bc2170065169684b803282b7056c019409b813600ca2ced2af0065040e0818032834f069c01940e781ce00ca121c243006516262c4803280ab01540194415882a00ca2a3c5470065164691d803281e703cc019421f843e00ca03cc07900650d561aa80328a87150c01941bb837600ca2c5d0b30065160e91780328b03248c019457ba10600ca13bc27700650bae17580328a7714ec01945258a4a00ca08fc11f006515d63d28032809b013401942a3854600ca0a7c14f0065159e8b980328abb1a1c019416782ce00ca1d5c3ab0065026604c80328aaf3a140194237846e00ca167c2cf006515562bd80328aa7160c0194551a1f600ca12bc25700651086210803284e709cc019454d925e00ca28ed1430065146e46c80328a23413c019450b9dd200ca284ce7b0065141649380328a07379401944eda5b200ca269cc3b006512ee62b803289633dcc01944a7a5ae00ca250cbf7006512669338032891b419c019447ba52200ca1ddc3bb006507060e0803288eb485c0194453a43200ca123c247006510e68178032884b45c40194419a31a00ca20bd18900650fde8ba803287eb45f401943f3a2ca00ca1f3c76300650f8e8bf803287c342f401943df8c7e00ca1ecc65500650f3e2f08032876317bc01943a98bda00ca1d3c5e900650e5e2f38032870f189c01943718be600ca1b7c7cd00650d96321803286bf155c019435d8aa200ca1adc66700650d4e3328032869b198c01943278cc200ca192c65f00650c5e32d803285f7196401942f78cae00ca17ac62b00650ace3148032849f081c100820482c7078c1ed414d8dce00144a98a5f007e3b0c1b080228293368c2088454820b3e6c253902a81d7190401940cb87e600ca027c0330d9a18a448e804f01c101ce29486b7049500d601980af0aaa004401a80eb028e052403982f501963e1450f87171429032e0198555020a0cb2039c03300e61c3400880af0aaa03ac0a280d3028e030c0a48543143e28e45118639006a486410f8b89099648bc39784e5019501ce0198073015e155401a801101d6051c06182df029228e47b88d0500b213c407f86412432087c87b92b509963e1c7b4869b005e0aca0a4c033015e155400880eb028e030c01a8a390022)) (q (ReplayFast.packedGroup 6 0x135426784c5029e49348788333090e1b0c1bd91f30a060dbc063403d807a02a407cc365255902a604a803d015214e41b8835d01d60b6c21c83e302ce1c3430c80f913760d2456b83390dda29f42c28eb281f30ce41a380f9053a271a07cc22d1d72236c54440a986e20d6a01ec09506e246fc0cf82b305ea181c1a7820102fe43c41ad8207007a069404684bf09aa03e40c882a517ae0a6438488fd02d22edc8448101015106961008207007a0d6c0cf838702fe43c489f84bf03221b2433982930f821b843c0875323a20c120cfc0eb07c506461a782a1033a11bc19a417f874e01042ab849d1cfd05ce15980eb06a505b60648c930d46006c3af410982aa056419540f18d123d02064c67b18d1028e6888115021235bc6df804322c101de0d7874905f1006e1d8838705ca064487883b102e60d54078843902fe16543ae80a3011a06940cf81f9019201dc26f81330daa479c1ed800700361dc44dc40f1883e080410340a3876205cc0bf85950eba1644309816d070e03ac1a6843903220d540e18a4f08da48d41be81930baa15541008093173603c419280a3040a113498a8252840b097447e41c3876205cc0bf85950eba16442b0861302da03ac21c819106aa070c099846706c2101c2d681930a0e081415e853104b908161ed891b0e1105fe1c383b101d60c9c21c819102e60d5424184c9092a12cc263820b040a101c0bf8213003a08445ca81590266185c40084ef201a40cc62e835082ff027c0cf811f026608ec43a88c30e521cc4990870d065222940bf423b867224543128ad7138e08b45444213880e070c012820f08da48d44c785d522c2028c1a7880d04a60b64607419182e60d541d8838707be155c27684750abe07ec0c8823b24aa1d7424a84b3004a251410981a1071903c61a78357131e03c484a447d870e0ec4212435586ba0d52175c01105d506260c48b6a82a72b3c044c233137d021e075851080af056c791908c80a70044350847d0d4a1a8c35385a513d6014c7d78ea30e423ec4196830905023c7a029c0890d4a1a841c486a3186e1a9c9068c630b4a00442c184eb0c2a13c434a802f2266219c3f88497010e01440298057176e36cc0a9917881131a9435083890d4630dc353920d18c6169400885830c2a07140448153a36e054c8fb44978cee1a54278802f2266219c3f88c630d461a842d286a50b0618542d58d5b00a231dc0e2808680731a8435186a50d4e3ac47f28fcb007216cc2448d230e4e3d8c14087211e5a3fac184832c80731a943518fb30d423f9427c86a71d6200e434a87270e423d8c7f58011137a048c69184c5240a3efc0308f2c8913135c288447d85ea4d241ab447b80120512239cf211eb20a1468b413d86be004408241358e1604f42398233026904f6385813d0466094220dc5290a5e370a16ec1c125760b720dbc1b7027904d609a813c8833004404c8371012a0274269877507ff011c92543d18b660c9a1e5c40107de27ba1dac0cd0086004404e80ce84b3139c08f409f813e152c12c409f813e26f21d2c20f0a8108c6232823104410da62b5851682db0e1c0b68368871f0ea41ec82fb07160e5c1b88c77224e2f8a11fc41d103a08fa038c07101e9098e1ab8d0f069d079e4cf9236831f083c0af417586be00441b88175031e135c2088da31eba1c9c7e2418f86e20ea40bd826300220d7c0a2813f06e200d40ba839703ce1044393818e84c70dc401a8175071e0d7c00884111b46098c3938cfe84c7098c68c4391839e076c6ed41e786be10446d181e7008609140e78e4083cf076c0f38dfe82eb05d41c7c371075205ea0bac17507150dfe24783f482eb0dfc1b8841102e90e2e1b8803486ff135c1b884111b463f6a1b9c0b11a8e125a1acc1e91c250d4600384bb0b4243c2195c371040d0c9601d916085e30acc21242e586be1092153c55f22a50a9682190450e463e6a143c5490e8e012213fc3df070e436a05cc0b90dda15220fbc1f70c2e16c40ac825484c707746604255837624a424441fd883607f401e823188ca06ac32641d780222ec40eb922c84333dac3928ffa83ff0e1c21241f18c22367c1da41a7936a08cc551417f936a0d2c551416f9a4e34a42d08d2c82bf0ffc1d0412787be147208fc1cd137d031e0998ff70b0d027e2a2854b15b1010604f8041018e049c7f9815f1d7a08047d683a707be0c9c17a835b015605bc2de820707163ff4385811f02fe09fc79a417f874e08041038b330bfe2f5a0b7c3a71ff208040b78fac82bf0e9c7fc82011f5a057c2de816f8f0e3ffa0afc3a704023eb41038b7307163ff2093c3a7013e053c1ef8127098a0b442df4127898a0e9c1ef809f029e010410085bf0b823e9c75b83d304fe3cca063c3a707be023404f832705ea01040a780ab0402025402584c50b7e2c7c2e092b503de0b441ce858706e6383c2b9900a8097031c1d384d901260f7c19382f50c12157402585830156080404a815f0a0a081c8e185bd024e0d6435887f90ece41346c941278aba03e40b78127058226f450182930ebe0a1c0d3416f86a20b2c67d4127824e0d240888f80824f37240938dbc82bf0e9c1ad804b03de10540af87b5069e0b020afc3a7018e2dcc049855d0096160c0558095131e057c0bf8e2d02de07fc0d3d01705e2409a0b7c9bd050e0a9a0afc3a707be) (q (ReplayFast.packedGroup 6 0x4bc862406d807e1ffc3fa8e49053e427c190842904c900fe01f86a70132038436086c706422dbc17f852680c703ac0c9404180f201040368f0f149e010c03584cf0d8e01bc1ae8093012a018c2d586f924ca19c42114063808601e4020806d1e1e293c03584cf012a024c1ae86c724c6118c037800300c60a7c37c80bd24ca0c8c3388d9080db01e4020804306e20acc0368003031a018c14f835d068a133c1f9809502fa0c7421892cc812b00cc82f406d80f201041ae84cf06e216ac04a82d300d90256159837107a101e6013804106ba0dc426d86a50922159a031c0430692275a020c371004e0d7426c930906ba123c1b88566804f0d7401384b505e1009e0208063004e0d741f0912f00f21574369837109861294207841108fe16ac76d834e80f301041fa8063004e1be40528095098601e2052c54319b902561ae806d8aba0f82031c6c5096e47cc1fa405d881e05640aa887100b901060368063004e16ac0208095072e337423f409580da009c0318041012a01e62d5847e808316ac1ae849d0972130c01d807907da08040208cdd11f901e626184b90b560d74159804304ae00d425885110a8615740a780790b66222c88e81e501b20ebc2e8804880db1b1403686d4812b01e4288406d898212dc1ae86a10149018e031806d0d8a1be4260835d014901b603180c3004e0d7424e809500da130c5f782010082337447e82d3014b16cc288409580c6009c1ae84e3072e33748b582e706e20a4423f4027804e018e25a8086804f029404a835d00c619dc25584af1006009c3738101000a0f8430884eb018e138c100803f012e364c0b282fd04ae0d8c0ae8bf5077e06f2063c677095e009c08086cb06ba02641b883e10c1a19dc05ac279081d009e401835d05660fd42d985830ce20114193802709d6097c12e8371004a0de47548a3b02b9018e1ae8099014a025415980e10d5a0fd42d9858300c61854193837109860e5c860884b016a031c134914c818f1ab41fa924306ba0aaa05ac2b306ba029404c80e10d5a0fd42d98327072e212c86084c3016a0aac92140b586ba1ab404c809d0e3e0b0204cc2b3013102961ae82b30d8a12dc35380e1013313a482981010b1502561ae80a5012a004405a80c301323a1c25c8524816b15742a34099812a010c00880a506ba030c17086f90da62fe42ae8098812b02941ae849d056602d403684b9007e3e8c02083f319ba0b8c860867704ba027404a818d064200cc07a40b5814a0d7427183dd091e12445fc87a905de1422055c445159502a61e58074814b130c25a839719ba2fe40088357013b0b3416583f481330d742a3806d097209cc7d1405b8422016c4f081408097012c935802b051a3422025ceab1a3a0a2c7ae403d822a35b2001c043000614e41b8803d07e60acc04f403d800614e404c80950096080401e8099190e23f41e9809c8097000c29c8099012a012c00d803d008608042c3809d07a623f46ac8127072902761b88201013243e2025c09906e23e32001c09906e2000c7c64037901248dc0688513014a0c5c951400380de027404c80a91f0212fc04981c51eea00dc7b58df70ae6177c001889c806f166c037809d013202a401e8f8106ba024c2d08f6b1bee3e642b9803707a63c4c03286bf0156000c410804b1f360e8c3da826d0e2e3e52001c0372162435c24586950d3e3a5c001825e8097080404c837105e6259c7cb8f9b06de012c8b640ab8b423e64021859b023e4544527886b2162122c34a869b0d323e5c7c98c5d0fde3e6a054c20101323d7204ec4c91f020266037804306e2080404c90f10a0a133c0fd809d09aa010c1b88f7f1ed211e46fa409d824e010c04f40998b361314021806f06e2133c26a80991efe3da46fa8f710ae616840a78f890b22479c4b38a4f0b0d0266021808d013d02561b884e30402136424e804120e243e2037c1ef0079010e1b8809506be004404c804309c2138c4bb806f013a053c03f8425056635646e680a9015602d466e86930d2d02ae1b8835f084a0acc054840905d502a61b88011013202541af814500861384271897700de02740678dcd1ab222f41d6407f86e210e2037c35f08f9010e1b8835f03fe0dc4037824f06be025400880990086087c1da404380fe0dc41af809500de093c00880990086051406189db25c901fe037835f05d614ec03f836a80df0d7c175806f035201fc204406f86e201bc21c816c80df02541af8011028a026403780a9057e22f407340a986e20bac03784070022026404a835f028a1b6421282b308320aec3d1879d1bd6037c972406f812a0d7c008814500de0bac04e84090336009402380e6807b00f4046c0eb0a39012e00d9176807b02548df8333015202541b88201040e012c25f803d082a07cc878403da37e02541b88201040e02a402584c9007a023405580c707de10043be8ac0818f161c7e88fad0ae23f7c7378fdb087204ca046c3710402081c8df80950152012c25f84c9007a0c5c17b8345011a43c43da80c702d204248e6801b0b2e0fec2008ab282d3047c30b858f21a6161c6e285cf201214bc81a40c78f6a0c5c17b873716e606d430b90d3018e1b4447e834f08d6098a063c73721e21b6c1b781331cc640342d1903280970804046902922de2dcc11e8f3d1fea1b44025888a815302541b891bf007a) (ReplayFast.packedGroup 6 0xba401f8cb519da14ac35f816b04d900361ae80010082009c27883e9001a0d3c2d5801f061e0c2401980391a3200fc65a8ced0a561afc088824a80730d740008309009a339c8b588d70072048c029404d859601343ff40339a2e3c841408ea51ac23ee200fc00d0b5601041f4835d0002009c00f8d171f6a3ef43908fb91f760b348f28ea505023c8200fc00d0b560d3c008804107d20d74000805d006601ac7e4801f134e04640868d7b1b8e3f7494684f712fd007e02083e918da0d747e480110652000401382df09461514183830b134a26a44d1897f08ae027416690c7003e321c1c082bf135d01ae020800d069e0ca41f48001004e0b7c1ae806b00da106c183830b1f8a339c07590c280db0fa452a8a5b14ce115c7e7801f06de29b2035c05909e2048c039405d869e0d7468c8d210e42347468f86a123ce032a01fc06500be33b41838cb4806701041f4835d09e20164042803f1f9200cc2518dc704960fe435a86bb0b361e047f6403380820fa4636800d0b560d3c008835d00020c1c185897f0592027416690c70922321c01980a91ace07b40dc84cb1bbd00fe0068011010a01642d5834f00820fa4000835d09e201cc63289bf08360c1c1858fc519ce0b2404e90c70922132c64380331ace07b40e4400d80820fa4000802706ba00fc036806b1ec233fc7ac8f5b00ba0032036c001004e0b7c1ae80411a4a01b46a788d702ea1a8c3538a03241a318c4f6828f18ee0c6c61a406d86ba000401384dd00962fe42478d470186013a035c06900da01ac22a406d8e4a329a035c81b0e4a1182034cd2105160a147ee8eaf10363caa01fc04107d20d740008027007e017416c8349068e27e44f7806b00d213ca035c9f90002009c16f89fb008226941ae8d25072e43c431c818b0a6501a622a8069194e206c23040698946323495e405d86ba000401384f119fe3d647ad805900ba3d8429486b70496044c08584550e4232347af8101051d01761ae8f5b004e3d640008cff09e234941cb8f5d09961ffc7ab86950d4e259c0179133051e3d9442e82950d7644c42da403f80820fa41ae8001004e063467f8f591eb600347b08a031ea6235c5fc400d80b213c429486b7049602140868a550ab22902000c2b300820d74000803f190600345ee850b0376482a01fc00106ca0034020835d05660fcc1cb8091007e007449d885f237e008e207835d05660fcc1cb8091007e055c1b281fd099a135c00888fd00462dbc06183f7188604b2011c011041e050c1fa821b004500fe12a933a80030d7417880010082057a000c0410a861334034800d06ba009c27880ff002201745eb806d0f6a01ac5b782c10202000401f8f2480bb0174036c35d02e500fe10c841d10c222242a7803f1b7a14b47ca405d80820d740068543099a01ac0618b6f00220ea401a8069004e01742c184e506de01b202ec0410116278406183d906ba004402d800d056623ac080850d06de0794931861700ba23f2035c0110952162a034c4d7010d019e8f983bf0b8e079201fd1a104fa32b46da852d1e7500361ae82b30a1600fc4c4804106ba00340088527158e0c04187803f08d2083c07c911b101200441e687b1087900fe020800d0022057a01dc6150106160a006c35d001a13341784033990e2e446a3400d80d2009c020835d007e13641cb82b3001a16cc1c4803b16de2fbc4c48865064215fc019829b0f6a0f8a019c40f07d23d748788349161e3912006c069004e010401f82e9001a01ac0388b6f00ce00cc04a8fa301ae23f420783a309e20b6404c81f480e30104013803f06ba1364006806b00d20ea40be8071081e118c1b08079012e29bc354875f0f42053203cc04106ba009c01f800d00e2103c190806b056615fc5a087b50f7e0f8a038c00d0642009c020803f11fa1ab43ff406b88220a62006c0b7004e01041ae803f09b201a41d4806b17de162c306800d00e210446d1846b00f210b419192db056a1bfc37d82d91ec6041c4f540798082009c1ae803f09b201a4035846b08220e5c5f7858b0c1a057c112807922360f4c15883c880e301ac2cc8fa300e20e7473b86a925b620ec8c84071881e118c1e1822502bd0036020835d00d201ac5f7858b0c1a219400685991f46009c01f807100120c4403c809b081e09c413d409b873a2ed436d407980820522034c02700820d7401f84d9072e4b4c034807907d2103c0de80351c8a28cc0764079808201a4013803f07d2103c857406980820d74045805b167605949698091004e00fc26c83970752118c1b3806900460e242c182d502ea2dbc2728d930716264c036c06d068e0cfc57c8b2916562b5c225822a80db074c7ba8dbd0a563e02034c3a300820d74045805b004e00fc17484f100d223f4208836d00da01e404cc56f083a217407d857906623c4a03cc27d067e08fc79a406d80563b6c16c4069804e01041ae803f09b20e2c159806d1db203ac1a987b500d101b6013804106ba00fc0458b3b02ca0d9c231805b25a6032c189843d013610fc26c838b07520124217854880d3101422a403f86ba133c01f80690ffe01b41908f0f0d8e118c29b406d96de162c306848880d31a842d9838916de01b4035832100d21a842c185b309ae15ec04580a10f6a43c416c819c80db00ec04b84d70aa100fe01f829f00da1a843368dcf0a2a)))) (q (q (ReplayFast.packedGroup 6 0xac27881050202058c8798952804f1ad435f90f31e9d00360088009099a0ea41cb84d70122010c1af85750716050c12a83e1048a40046c58e1509f6077456d8fe30aee003482490fd12a500360ac8043076e2392004c4d7001a009c1c5802f027a00447cd8725038e07448228e151fc600244a986ad1005009e006801f072e135c1c5920b004e00bc0168dd30a56065c825402f86be40aa016c4411ba60d7c008852b03120f040a68104804f135c1cb838b0986110476c920b158a036200fc4c309ae404a006ce67003e396c26a8cd3003e396c2688e6103d2007c72d84c71c9a134473084bd001a1b0c1bd8e7123be15c44318789113e032436a8e4b0bbe1a9c2cd8e310f020a041e28e32801b394c00f8e5b06be39cc2e2800d21e1007e0138e4d0a72007c1ad402b80be00b2013c02b19a6399c01784c11ca600c47368027090614e4019852b1b2a00e471e87271a9e39aa01cc30f065900ce0188e6d00b2009c2788e67090614e41968421006638c420e885d10c244c444491510a9e147c35f81251b2a38cc1838e3c80670b44733403180b2009c2788e670a521adc03985b5024a04644358e3d1aa242c4946841d1c6100be25880268057009c10b8e66804f027c0088e3d0e4e39ac73387251a9e39b200fc4cb1ccd00560758616801b16a42d08e60800b0dc417840018eee0004002802706ba138426d86a5008203ac69286d5001a1a0405a40058002009c002803f06ba010400f801502bd007e1b28001000a009c8f883a9008200342078465266e08848a08374802f0d9411840158022001400080152006351a00ac011027e0514008851908fe00241604005800a0ea4000804109960d741cb800d002a10442078033003e00d4017802b00721a848f38031254e119400b835d0566051c0a283530176143407e8447071d00c68a0803106ca03ca018c2b30c2e2ec409f402f8082003400f840f002a0d742658001078a113c1de91f30b6611ec3e5401f86ba132c00a80330082003420780050002119c03186a1005e19f4015832d0062163429e8721003d00be8cc91bf02bd001600a804b000a00ec006400586ba206c265804b0002040409f8005005e00ac0c6404b8dce012c94692a480971b9c26583f506ba02c401982c3008209d4006403b808200141ae84cb071202c41618274805f00ec002802709e200340258f771e2a3e4c02c835d09961a9c46b8f8307123db47ce8c7f005e01cc7cf869b00c1012e08086ad0002010401388030096096c6a38979070a0de401f91f307c20794287802b081e25f43ea8067055e0e441d0404b858a010413a403b8002342c080803b0996342201dc0270002340c01d803f86ba137201dcceb00ca13c401d835d1a1a341408e80728077353c46b8d0b1e2a1a9c140811680730d74013800109ba0054019802b0072063416a8373006219f201cc35d0566414c2d980270002137400a803300560cb426d8041001a10441b6840f09e200e42c6826b047e0ab429184670f9602041e38391025500e635382788067185403d858280631c9c14b402b86ba00540008041001a1044207846306c241d401384dd00560e24058867d05d2136c1b683a309e20b642c6826b083a08fc42e886101f6222419d82811e1a3c5428f87210dde052c78b8315241e020415f8def03b6289a015c041001a103c231800106ba009c26e86a100c5007e0ec858c802f0f640ca401580820034207841106c20d3c23185ad002201040c7400d80020d740068015069e16ac00b801f0062043c01540318566132c212402ba2d63b6c643401f801a00541a785ab002e010400f80110002009c16f835d09b6137401d809d19ce3b6c6d180570246094200bc46306ba00040138309060e09c413787f5017a1be4070837f091e031426d803b23f2009200ac01f001a0d740008027002a00ac00b827104de016c01c881b23e6249401f803080570d74000802709e200cc366826f00b600e401980091a4a353c40d84cb124a00ac01fc28b24f500ae0158c13051a3d6c7ac8f570856147a01cc4dd0f0a012a018c81b23e62494015828d18e63d6a00bc46317f20a3c2fb831f0d4e1b0c0184015803e00341ae80010082009c2788039002e2fe414786a70daa1a0401f8361002900fe1478ca717f2368c64a811308e601640398069009d005e01c8001004e0b7c1ae804109e200fc8eb86a121de49bc00b800b00a201346d1810b009e1a940c6817509b5013e7ac8f5b00e63d82026c17918c500fe01c801f0002009c1ae84f109ba00fc09f818d1eea016422a8d6d168e04640398f94807f146416040398002009c16f835d1a4a00cc50180eb072e416446b804f002e137406e8368803f0034000802705be0d7402082b3003e368c01c803f1a4a0e5c02680330d9a014c50191eb11ae0ae4082405386ba0acc0208001004e0b7c006801f1b4600e401f8d25072e01340198009028a26240af404d86c20d3c2d58309061a0c0c22683d707aa1ed43648181231e0e941cd403f9b460d8401f8011069e16ac5e9815e807f00fc0268ca7168e341440d874c809b14a43928d02807f3434144828319ca34fc40d8cf8807310142008a5a803f00341d18001004e0d7468c801f1a4201743928cfe803f345c68c801f19fe34746a787271a3d00ce5fc8d61051d007e1a7830f0612) (ReplayFast.packedGroup 6 0xec4e185d700a626f426a80590dda1bc4006808f0afa235485c805b0c72127c389801080b700244f982471419016669c81df039e384c72f882723323b9c1408f44801b00840068c71082100360048049137a1ba437586ed0a72008405784030076270c2eb856d121a283402c87930f221db43e988cf001a1d3a02cc009009226f437686f1011e008405788dd118e08a482a89d313ce083c14f827480a3002407580210076270c33b868100b21b0402d80b50012012401080af0bae100c4de8fd30dda1bc4028405b81d60e1c1a6804906de0f6a02cc0090092016c1ed86770d0600ec4e1805d0ef601640248021015e002402489bd034e022429a89c680bb00240248021015e175c02989bd13ee1bb4819405b80121a0433b8049004202bc01d89c30bae100c056836f0b023f6201dc0eb0abe00ec25587790b7d00ee0048049004202bc22e843900b603ac004805300920084057840313ee111411788f30fc60ecc4ee88ef10ee26f431286ed0abe0e1c4f98915090609fc235803b094209040c2839301e208a45a992371395016e00480490872008404f80430abe0e1c0578403137a2f1c3be827f0406119c98b870d1aae1b7c5bd84bb09de1c7c053805b00ba019c81484bf00c9019e0048049137a12f425b80da80cb07a468e405d9f863f4c6bb84b30a023eaa02dc0eb0012012404f8021015e26f470e83b9063a0614194843f11b6016a029c00900a643c403283cf08720172032c00900ba00a63cb80291381017602e806108ae0d1c02a4061801200a4507405d8012115c02e808f068201544e3405d81d60024024805321e2017410780430abe0e1c22b805f00aa0ca419b8617136a0a7c2349069035a2d4c59880f104ed017e00489c680bb0024024802103a9016e11489d280b31ffc0654057801226da02ac00900920084057840304ce26f2029c009009200840578457080626f41a38267068e012401080af0ee2175c22b840300a611c442988e910f1014e0248021015e110c028c08f04520142014c0210051014600480511361013e236854c805315b40144021801200845278049137a26e422b85a7138e1bb40294021801201244de83710872271c96888f30fc626c422d804f004226da027c0091362116c02489bd06e210e44e3813b009e006c2c38053137214844e182590455014e0048049137a18941f583470ded00a6004802900920752014c0090052023c028c46d0a9a271a014c009009202bc1a082ad0806271c004836f041205ec014804a809303ac024404f80124baa024c5110012013c1d48013009a271c0248445085e013e0048371133501361ae84528097002406891cb1bfa382c6588be52415012600489ba80630fc4018404781d6105a022c40b036d002e0058054806f00dc8df4043879e0682020c3a925d900fe1b8820a80770f3c0fd403986e20fca01ac389015d00ce15983e4806308342098b82805f2b3c43e90b910ea23040188acf154600b438b802f15ad00c62358031011e15342c98ad680631bcc11a8ad70e1a0dbc16d402f85ea42e4460854b046a023c228851b06de01f46cd92c8805b2b3c8368aa28057123425083cf092a12cc3b4802a804746fc00489bd0696293c0d18ac3036243c200fc58f0aa6158c00ec06f02ed005e2d68410802700244e0823315a1004627388f68013010c01a835f002200240758453080a0f9c00f82870092188c21785db0f3210fc22586e701724d341598ed702050046004835f01d60f9c02485db08a6007c3118287080a10bc3cc844b018602e2007c0eb07cd0026004800f002e129c12b838b0a860acc9698365041e010c1af8013073246fc236923706fa06fc0ac89cf06ee004406181290a2e1554196801d065e023a008c009001e005c8df804306be4b4c45f80110046051a00ec35f002204a45d88436801f0d7c00880910182051a004c00f05ea0d7c008801d05f600240a3802d002e02fc384801106be003c00e82fb0012051c0168017008a46fc0218175005e30dc1e382dc805f0074016800f07560bd4008835f05f600240a28017008e0e5c8a5884b09ba4ad40e0402d80220d7c007801d05f600240a28147237e086c07480e5072e010c969820f027206fc0ab802d02ea0a8c1cf402d858e3b8200ed1bf003a010c96983ab06be48dc072802d01220fa420781b306fa04c426c849b0472280c03a402da46e003c17a8043015e0d7c008802d028e0df436c92c70e1200bc05981db06b100be00782f50e12010c05780b303be331200ec35f123e005c929809107fd003e1af83f3001e00bc0ba400f806235ac018800f003a00441af8033028e033c226836306ca083c308846d030900ce018800f002e00741af850b006613bc36f933e8067003c1af83f306ca083c0fb800f002e0d8c1d58365041e010c8de8429081e185c8a9856903c62102018c35f0a160eac02180110062078c1cc91bf246e079c0df80e512522d4c1e3877702ca19e43af8c37028d00c61af850b07e64b4c1d58365041e010c1cc91bf2546450415b81be805f0d7c28583ab03ae078c10781f1254500b61af84db0756095c02392e480570a9c9264027992a3aa4058401f80861524513400d86da1042004c35f06b60d7c26b902b0012007c26b804306be0034094838b02a20d7c00880ff1ba638540ee8fe3004e)) (q (ReplayFast.packedGroup 6 0xf200fc001001200148df8183159a008c55a4003802600240008005001a015462e8967003a11b4001801f00420e1c014807900fa1b0c00740218012015400e801f00061ed40088001001a00141cc923706fa021c030803725c9007e0098005001200340008967237e263c1be802923ce00ea00ec0110026002400284390776472c8b68c5d104a354c002800900aa0eec03b8fa4802b0c5c0148014801700440028013001246fc0cc92370872263c077801912ce473400d800a8033001400980010012003402a8041246e11b41248319061e3c6c0518d11007e01947cc8d6f004e16ba009c009149e0012008c3710013000400480ae80030d740048005056600e400882f107520e5c000801908da289c8df92370732004c3858a4d17ca287c0288da31f950066002804f000301340088001000a0024159803908da0bc41cb801112ce31743828a1f012a01440538035099a132c0378d308023002400282b30072006451c801100a2472c236836f0492289c386923701a641bc0474019800a0024159803900220bc42e583a9072e02148e5846d06de092402a8a27237e48dc1cc80130e162994510879500a21d1c3118f871916379c2068032802700141598039002606fc5c880888023001400482b30072287a006c20f000b003453e800d00222a2475c805300ea003453f835d001200340028a10802300441b78009001a284411b8a7e802300242788010802f010491b8809049a3492007c02100be01746554009805e48dc004800f092a00ac012803106de00bc1678059016200b456b400f805e0024012931706fa02142eb8031075211b410781c50032003c2aa86a7237e026c66f8d070772005a007c04300120ea40178025262e003c26a80850bae083c0e28091053e078413a8fd080330114012803106de00bc1078009237e06ac00e836100862f4c0498018803b0ea41c3801f003a1d842b08590808b00bc0048025262e0df4018846d00c61552021c02b00620dbc024402b808e0022012c009008e00240178387038a0094236923700f62d4c62e81e6804b00c4004802f038a0094007820f04fe0dbc015923701e22d4a012c02f001200c41b78025009100c604c8009801200be0e2807080130164004802f15a200c40288ace8063023c56b8c2311de231c37780570e5a2e9c56b87470bb6188c04782d707e22b042198ab3184623b444788e711021f0c04281710396466c31c8ace80130164004808500620114009c465246a11341078edb010e027a004c543005e002402c80130162494c56b85db0c461bb4560874707e21e62018c02f15a22b5c5608771031600c2004c20f005e010c2328d8d246a0024385914b026e11341b093390096038c1e190eb00fe15942d6808a80970714040807e801336342328bf3005e0714004844d06c2012c1e193390dae020404b807f00b2004c1ed91f315ae1d1c34b404b86c231d45904045805e01640098ab309022b5a004c02f038a10440044043805e07148df8399037e055c0218bd30e1600bc0e280590089010e0e291bf11760e640309236805f0714038820f005e0bd41b7845e805f0dbc006805914fa00bc1fe8209156500be006805905da023c02b8a7d038a08240b0817b0095009623683a9089a083c1c3855f262e010c13f809d014225a41b1802f00d61254249805b004901ae2af85910482128202dc20f04fe0ea424a849301060e340d9402f841e11b42268387014203448e58d5700e619a4121400d80b601ac235806d14360234566800d0e1a01a41b78ad70c4a1bb4017805100aa01d475984490152006c559408d80da023450d406b80da016c50d805b154600bc38b800d011a2b32006c02f00d618f40068a06805f085405240258976157c1c384ab095a03840598024801b00bc006402d805a0032004c0090269028e0068009014502ce07582a88163061c00640ad80121212054c0090b09029e0048434814b073400640a181d6061204fc0eb06790276075843a813703ac111409981d6059a04bc0090b310256004821c81270024451409180122f72045d30f001902260048fa0810f00246174085801243c2041c00912c502060048dd080ff00242db407d81d61f7a03dc0eb139d01e60048c3280eb1dfc006407381d6497a038d163001901be8a4800c80db089c006406b81aa0032034c0eb0f91019e00480cc80cb04540064061801203da02fc1210019017608d800c80b708b400640598466003202bc343001901561a4800c80a70d2c00640518a8a0032024c009001a08cc0a9818715ae2d140474041801a0d240498003007b263c1a7403b81d60dc404980412612144c2ce402981d648dc23681e720ae2d4a010c00d007a3422006c009001a26ea008c07f015d0036006834700210036004800d00510046004800d009226f403086ed25a223bc46380090092027c398400d875203ac1c3834d0012012401080af0076270c00683290452175c1b785ab0022017c02a874908b2015c22689b1070626d2008c009009200840578403137a271c37686250f310036004800d00920084057803b1386175c1a38f8c801b01448f9800900920084057803b138601442eb8403137a00347e986ed0de2023c0ff84c709aa3eac68d81eb0a0209841148d770db21b540ad923713a5003607584990012012401080af0806) (q (ReplayFast.packedGroup 3 0x1c4b3800300820df48f384e08007004c00280090006006c00391bf0332473462e8967001a0024002800108da010400a8069104a26346a9806711ae003a003c01100120014001801b237e066423691cb0492005c00a856b00160a4a001c009000200140088055073210e42368085003a000c12480170e1a109c29c8015003e01042ad802108ee131c3978007118e0094011801900f10096008850100ca05ba011c0111796361c6c08bcf1afa167c27f84f50c0100860048005008248dc2aa80ad1b1201946a140038026259c8f38002802b0034002800900020052001c005001a002400091bf000600741be80290076) (ReplayFast.packedGroup 1 0x800525620022000c00500120044009800100aa000c3b580170a7211b4124870d010a1dc421c8ac101562b2c46d8ac28007004c0088009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35967 : (runProg 6 (evenMask 217) (s35967,get4 s35967 0) p35967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h60 h64 h78 h80 h84 h96 h100 h103 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35967 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R (R Z7758 u52 52) u64 64),(R u1 Z4 1)⟩,⟨Z611,(R Z4868 u103 103),Z611,Z611⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6238,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2312 45),Z7241,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u20 Z153 20),Z3684,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z992 20),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7495 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,(R Z4006 u96 96),Z354,Z354⟩,⟨Z1177,(R Z5247 u96 96),Z1177,Z1177⟩,⟨Z1943,Z6819,Z1943,Z1943⟩,⟨Z2780,(R Z7560 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z511 u78 78),(R Z4390 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,Z5809,Z1342,Z1342⟩,⟨Z2172,Z7007,Z2172,Z2172⟩,⟨(R Z3049 u124 124),(R Z7661 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7802 u64 64),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),(R (R Z4914 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1475 29),Z6354,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z7311,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1783,Z6682,Z1783,Z1783⟩,⟨(R u113 Z2549 113),(R Z7511 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4122 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1197,(R Z5423 u103 103),Z1197,Z1197⟩,⟨Z1973,Z6835,Z1973,Z1973⟩,⟨(R u56 Z2843 56),Z7579,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z544,Z4737,Z544,Z544⟩,⟨Z1359,Z6002,Z1359,Z1359⟩,⟨Z2197,Z7087,Z2197,Z2197⟩,⟨Z3195,Z7680,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R Z7835 u52 52),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4971 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z6422,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7345,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z286,Z3826,Z286,Z286⟩,⟨Z1125,(R (R (R Z5127 u14 14) u78 78) u96 96),Z1125,Z1125⟩,⟨(R u100 Z1852 100),Z6756,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2602 113),Z7527,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z402,(R (R Z4154 u14 14) u78 78),Z402,Z402⟩,⟨(R u56 Z1216 56),Z5552,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2038 56),(R Z6871 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2939 113),(R Z7611 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,(R (R Z4761 u14 14) u78 78),Z563,Z563⟩,⟨Z1393,Z6070,Z1393,Z1393⟩,⟨Z2237,(R Z7117 u64 64),Z2237,Z2237⟩,⟨(R u127 Z3255 127),Z7703,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,(R Z5007 u96 96),Z934,Z934⟩,⟨(R u29 Z1567 29),Z6494,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2483 u80 80),(R Z7382 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z323,Z3864,Z323,Z323⟩,⟨Z1144,(R (R Z5163 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u100 Z1869 100),(R Z6800 u52 52),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2720 113),Z7544,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,(R (R Z4182 u14 14) u78 78),Z475,Z475⟩,⟨(R u93 Z1281 93),Z5645,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R Z6953 u52 52),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2994 u124 124),Z7639,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z579,(R Z4818 u103 103),Z579,Z579⟩,⟨Z1413,Z6138,Z1413,Z1413⟩,⟨Z2269,Z7203,Z2269,Z2269⟩,⟨Z3335,(R Z7721 u52 52),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z7776 u52 52),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),(R Z4877 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z6246,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2317 109),Z7245,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z172,Z3691,Z172,Z172⟩,⟨(R u20 Z1000 20),(R (R Z5071 u14 14) u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1735 u36 36),Z6614,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2515 113),Z7499,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4027,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1181,(R (R Z5260 u96 96) u103 103),Z1181,Z1181⟩,⟨Z1956,(R Z6823 u52 52),Z1956,Z1956⟩,⟨(R Z2784 u120 120),Z7567,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z519,(R Z4520 u96 96),Z519,Z519⟩,⟨Z1346,Z5845,Z1346,Z1346⟩,⟨Z2178,(R Z7025 u52 52),Z2178,Z2178⟩,⟨(R u60 Z3068 60),Z7665,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R Z7806 u52 52),(R u1 Z36 1)⟩,⟨(R u16 Z783 16),Z4923,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1484 93),Z6370,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z7315,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨(R u93 Z1088 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1789 u36 36),Z6723,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2553 113),Z7515,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,(R (R Z4131 u14 14) u78 78),Z380,Z380⟩,⟨Z1201,(R Z5457 u96 96),Z1201,Z1201⟩,⟨Z1983,Z6841,Z1983,Z1983⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),Z7583,(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z548,Z4744,Z548,Z548⟩,⟨Z1375,Z6018,Z1375,Z1375⟩,⟨Z2209,Z7091,Z2209,Z2209⟩,⟨Z3199,Z7689,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R (R Z7841 u52 52) u64 64),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4979,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z6442,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7351,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z295 u78 78),Z3830,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1132,(R (R Z5133 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u100 Z1857 100),Z6761,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2612 113),Z7532,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,(R (R (R Z4159 u14 14) u78 78) u103 103),Z406,Z406⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5566,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2045,(R Z6877 u64 64),Z2045,Z2045⟩,⟨(R u60 Z2959 60),(R Z7618 u52 52),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z567,Z4770,Z567,Z567⟩,⟨Z1400,Z6086,Z1400,Z1400⟩,⟨Z2241,(R Z7146 u52 52),Z2241,Z2241⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7708,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z943 20),(R Z5030 u103 103),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1593 93),(R Z6510 u52 52),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2487 u80 80),Z7390,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨Z1148,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z6805 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2737 56),Z7548,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z488,Z4196,Z488,Z488⟩,⟨(R u93 Z1293 93),(R Z5672 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z6971,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2998 u124 124),Z7644,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4827 u96 96),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u20 Z1418 20),Z6170,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2275,Z7207,Z2275,Z2275⟩,⟨Z3352,(R Z7726 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7785 u52 52),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4904 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z6258,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),Z7268,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3716,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u20 Z1011 20) u52 52),(R (R (R Z5091 u14 14) u78 78) u96 96),(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u100 Z1751 100),Z6634,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2519 113),Z7503,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4051 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1186,(R Z5286 u103 103),Z1186,Z1186⟩,⟨Z1963,Z6827,Z1963,Z1963⟩,⟨(R u56 Z2791 56),Z7571,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z533,(R Z4590 u103 103),Z533,Z533⟩,⟨Z1350,Z5966,Z1350,Z1350⟩,⟨Z2184,Z7039,Z2184,Z2184⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7672 u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R Z7811 u64 64),(R u1 Z40 1)⟩,⟨(R u16 Z787 16),Z4930,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1489 93),Z6386,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z7319 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3761,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1108,(R (R Z5115 u14 14) u78 78),Z1108,Z1108⟩,⟨(R Z1817 u103 103),Z6735,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z7519,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z386,(R (R Z4138 u14 14) u78 78),Z386,Z386⟩,⟨(R u20 Z1206 20),Z5475,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1998,(R Z6857 u52 52),Z1998,Z1998⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7587 u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4751 u14 14) u78 78),Z555,Z555⟩,⟨Z1383,Z6034,Z1383,Z1383⟩,⟨Z2219,Z7095,Z2219,Z2219⟩,⟨(R Z3208 u125 125),Z7693,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z926,Z4986,Z926,Z926⟩,⟨(R u93 Z1535 93),Z6454,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2453 16),(R Z7364 u52 52),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1136,(R (R (R Z5141 u14 14) u78 78) u96 96),Z1136,Z1136⟩,⟨(R u100 Z1861 100),Z6775,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2616 113),Z7536,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4164 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5579,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u100 Z2067 100),(R Z6931 u64 64),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2978,Z7624,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z571 16),Z4778,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1404,Z6102,Z1404,Z1404⟩,⟨Z2246,(R Z7160 u52 52),Z2246,Z2246⟩,⟨Z3317,(R Z7712 u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z5037,Z980,Z980⟩,⟨(R Z1628 u64 64),Z6538,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2498 49),(R Z7396 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨Z1158,(R (R Z5178 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1924,Z6810,Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R Z7552 u52 52),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z500,Z4316,Z500,Z500⟩,⟨Z1329,(R Z5720 u96 96),Z1329,Z1329⟩,⟨Z2150,(R Z6981 u64 64),Z2150,Z2150⟩,⟨(R u60 Z3009 60),Z7652,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z594,Z4840,Z594,Z594⟩,⟨(R u60 Z1423 60),Z6190,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u100 Z2283 100),(R Z7221 u52 52),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3359,(R Z7731 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3471,Z7798,(R u65 Z26 65)⟩,⟨Z750,(R (R Z4909 u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1471 29),Z6274,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z7307,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3724,Z194,Z194⟩,⟨(R u29 Z1044 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,(R Z6666 u52 52),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7507,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,(R Z4091 u103 103),Z366,Z366⟩,⟨Z1192,Z5296,Z1192,Z1192⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,⟨Z2803,Z7575,Z2803,Z2803⟩⟩,⟨⟨Z539,(R Z4632 u103 103),Z539,Z539⟩,⟨Z1355,Z5986,Z1355,Z1355⟩,⟨Z2188,Z7083,Z2188,Z2188⟩,⟨(R Z3179 u64 64),(R Z7676 u52 52),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R Z7821 u52 52),(R u1 Z45 1)⟩,⟨(R u16 Z797 16),(R Z4955 u96 96),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1494 93),Z6406,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),(R Z7337 u52 52),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨Z1117,(R (R Z5120 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u100 Z1848 100),Z6746,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2588 49),Z7523,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z395,(R (R (R Z4145 u14 14) u78 78) u96 96),Z395,Z395⟩,⟨(R u56 Z1211 56),Z5526,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2030,Z6864,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z7599 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,(R (R Z4756 u14 14) u78 78),Z559,Z559⟩,⟨Z1389,Z6054,Z1389,Z1389⟩,⟨Z2225,Z7103,Z2225,Z2225⟩,⟨(R u127 Z3244 127),(R Z7699 u52 52),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u84 84),(R Z5003 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1555 29),(R Z6470 u52 52),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,Z7375,Z2473,Z2473⟩⟩,⟨⟨Z315,Z3860,Z315,Z315⟩,⟨Z1140,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1140,Z1140⟩,⟨(R u100 Z1865 100),Z6795,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2708 113),(R Z7540 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4169 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,(R Z5603 u96 96),Z1254,Z1254⟩,⟨(R (R Z2080 u103 103) u120 120),Z6949,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2990,Z7634,Z2990,Z2990⟩⟩,⟨⟨Z575,Z4804,Z575,Z575⟩,⟨Z1409,Z6122,Z1409,Z1409⟩,⟨(R u60 Z2254 60),Z7174,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3325,(R Z7717 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z986 u84 84),(R (R Z5060 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z7491,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z3978 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1171,(R Z5211 u96 96),Z1171,Z1171⟩,⟨Z1936,Z6814,Z1936,Z1936⟩,⟨Z2770,(R (R Z7556 u52 52) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z507 u78 78),(R Z4338 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1335,(R Z5733 u96 96),Z1335,Z1335⟩,⟨Z2157,Z6987,Z2157,Z2157⟩,⟨(R u127 Z3042 127),Z7656,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z601,(R (R Z4851 u96 96) u103 103),Z601,Z601⟩,⟨(R u20 Z1427 20),Z6206,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2298 45),Z7233,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3376,(R Z7748 u52 52),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,Z7761,(R u1 Z5 1)⟩,⟨(R Z612 u80 80),Z4869,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1432 60),Z6239,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),(R Z7242 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u20 Z155 20),Z3686,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u20 Z994 20),(R (R Z5066 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1712,Z6586,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z7496,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4015,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1178,(R Z5250 u103 103),Z1178,Z1178⟩,⟨Z1945,Z6820,Z1945,Z1945⟩,⟨(R Z2781 u120 120),Z7561,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z512,(R Z4392 u103 103),Z512,Z512⟩,⟨Z1343,(R Z5817 u103 103),Z1343,Z1343⟩,⟨Z2174,(R Z7008 u64 64),Z2174,Z2174⟩,⟨(R u60 Z3055 60),Z7662,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7803 u52 52),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R (R Z4915 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1476 29),Z6358,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),Z7312,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5104 u14 14) u78 78) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u36 36),(R Z6686 u64 64),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2550 113),Z7512,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4123 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1198,Z5424,Z1198,Z1198⟩,⟨Z1974,Z6836,Z1974,Z1974⟩,⟨(R u56 Z2844 56),Z7580,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z545,Z4739,Z545,Z545⟩,⟨Z1360,(R Z6006 u52 52),Z1360,Z1360⟩,⟨Z2198,Z7088,Z2198,Z2198⟩,⟨Z3196,(R Z7681 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R (R Z7836 u52 52) u64 64),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4973,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),(R Z6426 u52 52),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z7346,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z289,Z3827,Z289,Z289⟩,⟨Z1127,(R (R Z5129 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u100 Z1853 100),Z6757,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2603 113),Z7528,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4155 u14 14) u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1217 56),(R Z5559 u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2039,(R Z6872 u52 52),Z2039,Z2039⟩,⟨(R Z2942 u125 125),(R Z7612 u52 52),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z564,(R (R Z4762 u14 14) u78 78),Z564,Z564⟩,⟨Z1394,Z6074,Z1394,Z1394⟩,⟨Z2238,Z7120,Z2238,Z2238⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7705,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,(R Z5010 u96 96),Z936,Z936⟩,⟨(R u93 Z1590 93),Z6498,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),(R Z7383 u52 52),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z325,Z3866,Z325,Z325⟩,⟨Z1145,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1145,Z1145⟩,⟨(R u100 Z1870 100),Z6801,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2726 113),(R Z7545 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4183 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u93 Z1286 93),(R (R Z5655 u96 96) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6954,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2995 u124 124),Z7640,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z580,Z4819,Z580,Z580⟩,⟨Z1414,(R Z6146 u52 52),Z1414,Z1414⟩,⟨(R u100 Z2270 100),Z7204,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3339,(R (R Z7722 u52 52) u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,Z7779,(R u65 Z19 65)⟩,⟨(R Z617 u80 80),(R Z4878 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),Z6247,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2318 109),(R Z7247 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3696,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z1001 20),(R (R Z5088 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1736 u36 36),Z6617,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2516 113),(R Z7500 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z4032,Z359,Z359⟩,⟨Z1182,(R Z5262 u96 96),Z1182,Z1182⟩,⟨Z1957,Z6824,Z1957,Z1957⟩,⟨(R Z2786 u120 120),Z7568,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z522,(R (R Z4522 u96 96) u103 103),Z522,Z522⟩,⟨Z1347,Z5954,Z1347,Z1347⟩,⟨Z2179,(R (R Z7026 u52 52) u64 64),Z2179,Z2179⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7666 u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R (R Z7807 u52 52) u64 64),(R u1 Z37 1)⟩,⟨(R u16 Z784 16),Z4925,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1485 93),Z6374,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z7316,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1091,(R (R Z5109 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u100 Z1799 100),(R Z6725 u52 52),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2554 113),(R Z7516 u52 52),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,(R (R Z4132 u14 14) u78 78),Z382,Z382⟩,⟨(R u20 Z1202 20),(R Z5458 u96 96),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1984,Z6845,Z1984,Z1984⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),Z7584,(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z550,Z4745,Z550,Z550⟩,⟨Z1380,Z6022,Z1380,Z1380⟩,⟨Z2211,Z7092,Z2211,Z2211⟩,⟨(R Z3205 u125 125),Z7690,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R (R Z7842 u52 52) u64 64),(R u65 Z70 65)⟩,⟨Z883,(R Z4980 u96 96),Z883,Z883⟩,⟨(R u29 Z1509 29),Z6449,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z7352 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z296,Z3831,Z296,Z296⟩,⟨Z1133,(R (R Z5136 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u100 Z1858 100),Z6767,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2613 113),(R Z7533 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1221 56),Z5567,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2046 56),Z6887,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z2962 60),(R Z7619 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z568,Z4772,Z568,Z568⟩,⟨Z1401,Z6093,Z1401,Z1401⟩,⟨Z2242,Z7148,Z2242,Z2242⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7709,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z944 20),(R Z5031 u103 103),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6514,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2490 49),(R Z7391 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨Z1149,(R (R Z5172 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u109 Z1906 109),Z6806,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2746 56),Z7549,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z489,(R Z4210 u96 96),Z489,Z489⟩,⟨Z1304,(R Z5681 u103 103),Z1304,Z1304⟩,⟨Z2133,Z6974,Z2133,Z2133⟩,⟨Z2999,(R Z7646 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z584 16),Z4831,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1420 60),Z6178,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u100 Z2277 100),Z7208,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3353,Z7727,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R (R Z7786 u52 52) u64 64),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4906 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),Z6262,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z7273,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3719,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R u20 Z1013 20) u52 52),(R (R Z5093 u14 14) u78 78),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R u100 Z1752 100),(R Z6654 u52 52),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2521 113),Z7504,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z363,(R (R Z4052 u14 14) u78 78),Z363,Z363⟩,⟨Z1187,(R Z5287 u103 103),Z1187,Z1187⟩,⟨Z1966,(R Z6828 u64 64),Z1966,Z1966⟩,⟨(R u56 Z2793 56),(R Z7572 u52 52),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z534,(R Z4592 u103 103),Z534,Z534⟩,⟨Z1352,Z5974,Z1352,Z1352⟩,⟨Z2185,Z7054,Z2185,Z2185⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7673 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,(R Z7818 u52 52),(R u1 Z41 1)⟩,⟨(R u16 Z794 16),Z4931,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1490 93),Z6390,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z7331 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3762,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1111,(R (R (R Z5116 u14 14) u78 78) u96 96),Z1111,Z1111⟩,⟨(R u100 Z1845 100),Z6736,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2558 113),Z7520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,(R (R Z4142 u14 14) u78 78),Z389,Z389⟩,⟨(R u20 Z1207 20),Z5476,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1999,Z6859,Z1999,Z1999⟩,⟨(R u49 Z2895 49),Z7588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,(R (R Z4753 u14 14) u78 78),Z556,Z556⟩,⟨Z1384,Z6038,Z1384,Z1384⟩,⟨Z2222,Z7096,Z2222,Z2222⟩,⟨(R Z3209 u125 125),Z7694,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R Z4991 u96 96),Z927,Z927⟩,⟨(R (R Z1552 u78 78) u96 96),Z6458,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2456 u64 64),(R Z7369 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z300,Z3856,Z300,Z300⟩,⟨Z1137,(R (R (R Z5142 u14 14) u78 78) u96 96),Z1137,Z1137⟩,⟨(R u100 Z1862 100),(R Z6778 u64 64),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2617 113),Z7537,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4166 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5587 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u100 Z2069 100),Z6946,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2979,Z7625,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z572 16),Z4782,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1406,Z6106,Z1406,Z1406⟩,⟨(R u60 Z2248 60),(R (R Z7162 u52 52) u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3318,Z7713,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z983 u84 84),Z5042,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6542,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2503 49),(R Z7397 u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨Z1167,(R (R Z5181 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1925,Z6811,Z1925,Z1925⟩,⟨Z2754,(R Z7553 u52 52),Z2754,Z2754⟩⟩,⟨⟨Z501,(R Z4326 u96 96),Z501,Z501⟩,⟨Z1330,(R (R Z5726 u96 96) u103 103),Z1330,Z1330⟩,⟨Z2151,Z6982,Z2151,Z2151⟩,⟨(R Z3025 u63 63),Z7653,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z595,(R Z4841 u103 103),Z595,Z595⟩,⟨(R u20 Z1424 20),Z6194,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u100 Z2286 100),Z7227,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3372,(R Z7735 u52 52),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,Z7799,(R u65 Z27 65)⟩,⟨Z767,(R (R (R Z4910 u14 14) u78 78) u96 96),Z767,Z767⟩,⟨(R u29 Z1472 29),Z6278,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z7308,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3725,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1056 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1763,(R (R Z6670 u52 52) u64 64),Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z7508,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z367 16),Z4094,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1193,Z5298,Z1193,Z1193⟩,⟨Z1970,Z6832,Z1970,Z1970⟩,⟨(R u127 Z2828 127),Z7576,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z541,(R (R Z4733 u14 14) u78 78),Z541,Z541⟩,⟨Z1356,Z5990,Z1356,Z1356⟩,⟨Z2189,Z7084,Z2189,Z2189⟩,⟨(R Z3180 u64 64),(R (R Z7677 u52 52) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,Z7824,(R u65 Z62 65)⟩,⟨(R u16 (R Z798 u14 14) 16),Z4957,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u93 Z1496 93),Z6410,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z7341,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨Z1119,(R (R Z5121 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u100 Z1849 100),Z6748,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2589 49),Z7524,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z398,(R (R (R Z4146 u14 14) u78 78) u96 96),Z398,Z398⟩,⟨(R u20 Z1212 20),Z5527,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2032,Z6866,Z2032,Z2032⟩,⟨(R u113 Z2928 113),Z7601,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,(R (R (R Z4757 u14 14) u78 78) u96 96),Z560,Z560⟩,⟨Z1390,Z6058,Z1390,Z1390⟩,⟨Z2231,Z7107,Z2231,Z2231⟩,⟨(R u127 Z3245 127),Z7700,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z931 u84 84),(R (R Z5004 u96 96) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1556 29),Z6474,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,(R Z7376 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨Z1141,(R (R Z5158 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u100 Z1866 100),Z6796,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2713 113),Z7541,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4170 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1255 29),(R Z5606 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6950,Z2083,Z2083⟩,⟨Z2991,Z7635,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z576 16),Z4811,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,Z6126,Z1410,Z1410⟩,⟨(R u60 Z2258 60),Z7176,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3327,(R Z7718 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨Z988,(R (R Z5061 u14 14) u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z7492,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z3979 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1172,Z5230,Z1172,Z1172⟩,⟨Z1937,Z6815,Z1937,Z1937⟩,⟨Z2777,Z7557,Z2777,Z2777⟩⟩,⟨⟨(R Z508 u78 78),(R Z4340 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1336,(R Z5736 u96 96),Z1336,Z1336⟩,⟨Z2159,Z6988,Z2159,Z2159⟩,⟨(R u127 Z3043 127),Z7658,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z605,(R Z4852 u96 96),Z605,Z605⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6210 u52 52),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2299 45),Z7234,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3380,(R Z7755 u52 52),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3390,Z7769,(R u1 Z8 1)⟩,⟨(R Z613 u80 80),Z4870,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6242,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2314 109),Z7243,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3688,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z995 20),(R (R Z5067 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1733 u36 36),(R Z6606 u52 52),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2513 113),Z7497,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z356,(R Z4020 u103 103),Z356,Z356⟩,⟨Z1179,Z5253,Z1179,Z1179⟩,⟨Z1948,Z6821,Z1948,Z1948⟩,⟨(R Z2782 u120 120),(R Z7563 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z513,Z4396,Z513,Z513⟩,⟨Z1344,(R Z5823 u103 103),Z1344,Z1344⟩,⟨Z2176,(R Z7010 u52 52),Z2176,Z2176⟩,⟨(R u60 Z3056 60),Z7663,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R Z7804 u52 52),(R u65 Z34 65)⟩,⟨Z776,(R (R Z4916 u14 14) u78 78),Z776,Z776⟩,⟨(R u29 Z1477 29),Z6362,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z7313,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1787 u36 36),Z6719,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2551 113),Z7513,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,(R (R Z4124 u14 14) u78 78),Z372,Z372⟩,⟨Z1199,Z5426,Z1199,Z1199⟩,⟨Z1975,(R Z6838 u64 64),Z1975,Z1975⟩,⟨(R u56 Z2850 56),Z7581,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z546,(R Z4740 u96 96),Z546,Z546⟩,⟨Z1368,Z6010,Z1368,Z1368⟩,⟨Z2199,(R Z7089 u52 52),Z2199,Z2199⟩,⟨Z3197,(R Z7686 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7839 u52 52) u64 64),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4974,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),Z6430,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7347 u52 52),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z292,Z3828,Z292,Z292⟩,⟨Z1128,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1128,Z1128⟩,⟨(R u100 Z1854 100),Z6759,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2604 113),Z7529,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4156 u14 14) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u20 Z1218 20),(R Z5560 u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u56 Z2040 56),(R (R Z6873 u52 52) u64 64),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2946,Z7613,Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4763 u14 14) u78 78),Z565,Z565⟩,⟨Z1395,(R Z6078 u52 52),Z1395,Z1395⟩,⟨Z2239,(R Z7122 u52 52),Z2239,Z2239⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7706 u52 52),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z941 20),Z5027,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1591 93),Z6502,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2485 u80 80),(R Z7386 u52 52),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨Z1146,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨Z1871,Z6802,Z1871,Z1871⟩,⟨(R Z2731 u125 125),(R Z7546 u52 52),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4184 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u93 Z1287 93),(R Z5657 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6955,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2996 u124 124),Z7641,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z581,Z4820,Z581,Z581⟩,⟨(R u20 Z1415 20),Z6150,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2272,Z7205,Z2272,Z2272⟩,⟨Z3341,Z7724,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R Z7782 u52 52),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4881 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6250,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z7259 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3708,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z1003 20),(R (R Z5089 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1749 100),Z6618,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2517 113),Z7501,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z4041,Z360,Z360⟩,⟨Z1183,(R Z5263 u96 96),Z1183,Z1183⟩,⟨Z1960,Z6825,Z1960,Z1960⟩,⟨Z2787,Z7569,Z2787,Z2787⟩⟩,⟨⟨Z525,(R Z4536 u96 96),Z525,Z525⟩,⟨Z1348,Z5958,Z1348,Z1348⟩,⟨Z2182,Z7029,Z2182,Z2182⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7667 u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z7809,(R u1 Z38 1)⟩,⟨(R u16 Z785 16),(R Z4926 u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1486 93),(R Z6378 u52 52),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z7317,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z250,Z3759,Z250,Z250⟩,⟨Z1095,(R (R Z5110 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u100 Z1800 100),Z6726,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2555 113),Z7517,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,(R (R Z4134 u14 14) u78 78),Z383,Z383⟩,⟨Z1203,(R Z5459 u96 96),Z1203,Z1203⟩,⟨Z1987,Z6846,Z1987,Z1987⟩,⟨(R (R u56 Z2864 56) u64 64),Z7585,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z551,Z4746,Z551,Z551⟩,⟨Z1381,(R Z6026 u64 64),Z1381,Z1381⟩,⟨Z2212,Z7093,Z2212,Z2212⟩,⟨(R Z3206 u125 125),(R Z7691 u52 52),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7844,(R u65 Z71 65)⟩,⟨(R u20 Z894 20),Z4984,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1531 93),Z6450,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2448 16),(R Z7361 u64 64),(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R Z297 u78 78),Z3832,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1134,(R (R (R Z5139 u14 14) u78 78) u96 96),Z1134,Z1134⟩,⟨(R u100 Z1859 100),Z6768,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2614 113),Z7534,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4162 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1230,Z5572,Z1230,Z1230⟩,⟨(R u56 Z2050 56),Z6896,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2965,(R Z7620 u52 52),Z2965,Z2965⟩⟩,⟨⟨Z569,(R Z4773 u96 96),Z569,Z569⟩,⟨Z1402,Z6094,Z1402,Z1402⟩,⟨Z2243,Z7150,Z2243,Z2243⟩,⟨(R u127 Z3293 127),Z7710,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,(R Z5034 u103 103),Z962,Z962⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6518,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2492 49),(R Z7394 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1154,(R (R Z5173 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u109 Z1917 109),Z6807,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),Z7550,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z495,Z4236,Z495,Z495⟩,⟨Z1307,(R Z5682 u103 103),Z1307,Z1307⟩,⟨Z2136,(R Z6976 u52 52),Z2136,Z2136⟩,⟨(R u60 Z3002 60),Z7647,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z585,Z4836,Z585,Z585⟩,⟨(R u20 Z1421 20),Z6182,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u100 Z2279 100),(R Z7209 u52 52),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3355,Z7728,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7789,(R u65 Z24 65)⟩,⟨Z724,(R (R Z4907 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1469 29),Z6266,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R (R Z7282 u52 52) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3721,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R u20 Z1015 20) u52 52),(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u100 Z1753 100),(R Z6658 u52 52),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2522,Z7505,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z364 16),Z4067,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1190,Z5292,Z1190,Z1190⟩,⟨Z1967,Z6829,Z1967,Z1967⟩,⟨(R u56 Z2794 56),Z7573,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z536,Z4595,Z536,Z536⟩,⟨Z1353,Z5978,Z1353,Z1353⟩,⟨Z2186,(R Z7067 u64 64),Z2186,Z2186⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7674 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3539,(R Z7819 u52 52),(R u1 Z42 1)⟩,⟨(R u16 Z795 16),Z4935,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1491 93),Z6394,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2384 45),Z7334,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z1114,(R (R Z5118 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u100 Z1846 100),Z6737,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2575,(R Z7521 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z391,(R (R Z4143 u14 14) u78 78),Z391,Z391⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5501,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z2000,Z6861,Z2000,Z2000⟩,⟨(R u49 Z2901 49),(R Z7591 u52 52),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z557,(R (R Z4754 u14 14) u78 78),Z557,Z557⟩,⟨Z1385,Z6046,Z1385,Z1385⟩,⟨Z2223,Z7098,Z2223,Z2223⟩,⟨(R u127 Z3242 127),Z7697,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z928,(R Z4994 u103 103),Z928,Z928⟩,⟨Z1553,Z6462,Z1553,Z1553⟩,⟨Z2467,Z7370,Z2467,Z2467⟩⟩,⟨⟨Z309,Z3858,Z309,Z309⟩,⟨Z1138,(R (R (R Z5143 u14 14) u78 78) u96 96),Z1138,Z1138⟩,⟨(R u100 Z1863 100),Z6793,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7538 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4167 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z5593,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z2071,Z6947,Z2071,Z2071⟩,⟨Z2982,(R Z7626 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z573,Z4799,Z573,Z573⟩,⟨Z1407,Z6114,Z1407,Z1407⟩,⟨Z2249,Z7165,Z2249,Z2249⟩,⟨Z3319,Z7715,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u84 84),(R (R Z5058 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6546 u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z7489,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3881,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1169,(R (R Z5185 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1930,(R Z6812 u52 52),Z1930,Z1930⟩,⟨Z2768,(R Z7554 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z505,Z4334,Z505,Z505⟩,⟨Z1331,(R (R Z5727 u96 96) u103 103),Z1331,Z1331⟩,⟨Z2152,Z6984,Z2152,Z2152⟩,⟨(R u127 Z3037 127),(R Z7654 u52 52),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z599,Z4843,Z599,Z599⟩,⟨Z1425,Z6198,Z1425,Z1425⟩,⟨(R Z2291 u124 124),Z7230,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3373,(R Z7742 u52 52),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7800,(R u65 Z28 65)⟩,⟨(R Z771 u80 80),(R (R Z4912 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),Z6282,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z7309,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),(R (R Z5100 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,Z6674,Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z7509,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z368 16),Z4096,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1195,Z5305,Z1195,Z1195⟩,⟨Z1971,(R Z6833 u52 52),Z1971,Z1971⟩,⟨(R u127 Z2831 127),(R Z7577 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z542,Z4734,Z542,Z542⟩,⟨Z1357,Z5994,Z1357,Z1357⟩,⟨Z2191,Z7085,Z2191,Z2191⟩,⟨(R Z3181 u64 64),Z7678,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,Z7825,(R u65 Z63 65)⟩,⟨(R u16 Z802 16),Z4964,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6414,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2397 45),(R Z7342 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z283,Z3773,Z283,Z283⟩,⟨Z1122,(R (R Z5122 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u100 Z1850 100),Z6752,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2590 49),(R Z7525 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4147 u14 14) u78 78) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u20 Z1213 20),Z5530,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u56 Z2033 56),(R Z6869 u52 52),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2933 113),(R Z7606 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,(R (R Z4759 u14 14) u78 78),Z561,Z561⟩,⟨Z1391,Z6062,Z1391,Z1391⟩,⟨Z2235,(R Z7112 u52 52),Z2235,Z2235⟩,⟨(R u127 Z3246 127),Z7701,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),(R Z5005 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1564 29),Z6478,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2478,(R Z7377 u52 52),Z2478,Z2478⟩⟩,⟨⟨Z321,Z3862,Z321,Z321⟩,⟨Z1142,(R (R Z5159 u14 14) u78 78),Z1142,Z1142⟩,⟨(R u100 Z1867 100),Z6798,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2714 113),Z7542,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,(R (R Z4171 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1266 29),(R Z5627 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z6951,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,(R Z7637 u52 52),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z577 16),Z4814,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,Z6130,Z1411,Z1411⟩,⟨(R u60 Z2261 60),Z7177,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3331,(R Z7719 u52 52),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3682,Z141,Z141⟩,⟨(R u20 Z990 20),(R (R (R Z5062 u14 14) u78 78) u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6570,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z7493,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3980 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1173,Z5240,Z1173,Z1173⟩,⟨Z1940,(R Z6817 u64 64),Z1940,Z1940⟩,⟨Z2778,Z7558,Z2778,Z2778⟩⟩,⟨⟨Z509,Z4348,Z509,Z509⟩,⟨Z1337,(R Z5738 u96 96),Z1337,Z1337⟩,⟨Z2165,Z6999,Z2165,Z2165⟩,⟨(R u127 Z3044 127),(R Z7659 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z606,(R Z4853 u96 96),Z606,Z606⟩,⟨(R u60 Z1429 60),Z6214,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2301 45),(R Z7237 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3382,(R Z7756 u52 52),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z7774,(R u1 Z12 1)⟩,⟨(R Z614 u80 80),Z4874,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,Z6245,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z7244,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z163 u36 36),Z3689,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z997 20),(R (R Z5068 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1734 u36 36),Z6610,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2514 113),Z7498,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,Z4023,Z357,Z357⟩,⟨Z1180,Z5256,Z1180,Z1180⟩,⟨Z1951,Z6822,Z1951,Z1951⟩,⟨(R Z2783 u120 120),Z7564,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z518,(R Z4518 u96 96),Z518,Z518⟩,⟨Z1345,Z5838,Z1345,Z1345⟩,⟨Z2177,Z7020,Z2177,Z2177⟩,⟨(R u60 Z3062 60),Z7664,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z35,Z3508,(R Z7805 u52 52),Z35⟩,⟨(R u16 Z782 16),(R (R Z4919 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1483 29),Z6366,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),(R Z7314 u52 52),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u36 36),Z6720,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2552 113),Z7514,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4130 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1200,(R Z5455 u96 96),Z1200,Z1200⟩,⟨Z1976,Z6839,Z1976,Z1976⟩,⟨(R u56 Z2856 56),(R Z7582 u52 52),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z547,(R Z4743 u103 103),Z547,Z547⟩,⟨Z1369,Z6014,Z1369,Z1369⟩,⟨Z2204,Z7090,Z2204,Z2204⟩,⟨Z3198,Z7688,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R Z7840 u52 52),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4977,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),Z6434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z7349,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3829,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1131,(R (R Z5132 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u100 Z1856 100),Z6760,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2605 113),Z7531,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5561 u103 103),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u56 Z2044 56),Z6876,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2958 60),Z7615,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4766 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1396,Z6082,Z1396,Z1396⟩,⟨Z2240,Z7124,Z2240,Z2240⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7707,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z942 20),(R Z5029 u103 103),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6506,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2486 u80 80),(R (R Z7387 u52 52) u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z329,Z3873,Z329,Z329⟩,⟨Z1147,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1147,Z1147⟩,⟨(R u45 Z1873 45),Z6803,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z7547,Z2734,Z2734⟩⟩,⟨⟨(R Z485 u14 14),Z4194,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u93 Z1292 93),(R Z5658 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6957,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2997,(R Z7642 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z582 16),Z4824,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1417 60),Z6154,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u100 Z2273 100),Z7206,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3351,Z7725,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7784 u52 52),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4887,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z6254,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2321 109),Z7262,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨(R u20 Z1006 20),(R (R Z5090 u14 14) u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z1750 100),(R Z6630 u52 52),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2518 113),Z7502,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4050 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1184,Z5280,Z1184,Z1184⟩,⟨Z1962,Z6826,Z1962,Z1962⟩,⟨(R u56 Z2790 56),Z7570,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z531,(R Z4546 u96 96),Z531,Z531⟩,⟨Z1349,Z5962,Z1349,Z1349⟩,⟨Z2183,(R Z7030 u64 64),Z2183,Z2183⟩,⟨(R (R u60 Z3075 60) u64 64),Z7671,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z7810,(R u1 Z39 1)⟩,⟨(R u16 Z786 16),(R Z4929 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1487 93),Z6382,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),Z7318,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨Z1107,(R (R Z5113 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u100 Z1801 100),Z6734,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2556 113),Z7518,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,(R (R Z4135 u14 14) u78 78),Z385,Z385⟩,⟨(R u56 Z1205 56),Z5474,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1996,Z6856,Z1996,Z1996⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),Z7586,(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z554,Z4749,Z554,Z554⟩,⟨Z1382,Z6030,Z1382,Z1382⟩,⟨Z2215,(R Z7094 u64 64),Z2215,Z2215⟩,⟨(R Z3207 u125 125),Z7692,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z7846,Z87⟩,⟨Z908,Z4985,Z908,Z908⟩,⟨(R u93 Z1533 93),Z6451,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u16 Z2450 16),Z7362,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R Z298 u78 78),Z3842,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1135,(R (R (R (R Z5140 u14 14) u78 78) u96 96) u103 103),Z1135,Z1135⟩,⟨(R u100 Z1860 100),Z6772,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2615 113),Z7535,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4163 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5575,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R Z2052 u36 36),Z6918,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2971,(R (R Z7622 u52 52) u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z570 16),(R Z4776 u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1403,Z6095,Z1403,Z1403⟩,⟨(R u60 Z2245 60),(R Z7152 u52 52),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7711 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z5036,Z979,Z979⟩,⟨(R u16 Z1623 16),Z6534,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),Z7395,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z340,Z3877,Z340,Z340⟩,⟨Z1155,(R (R Z5176 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z1920 u103 103),Z6808,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2749 56),(R Z7551 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z499,Z4314,Z499,Z499⟩,⟨Z1328,(R (R Z5717 u96 96) u103 103),Z1328,Z1328⟩,⟨Z2138,Z6980,Z2138,Z2138⟩,⟨(R u60 Z3007 60),Z7648,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z593,(R Z4838 u96 96),Z593,Z593⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6186,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2281,Z7215,Z2281,Z2281⟩,⟨Z3357,Z7730,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7797 u52 52),(R u65 Z25 65)⟩,⟨(R u16 Z729 16),(R (R Z4908 u14 14) u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1470 29),(R Z6270 u52 52),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7285,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z3722,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,(R (R Z5095 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1755,(R Z6662 u52 52),Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z7506 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z365,Z4087,Z365,Z365⟩,⟨Z1191,Z5293,Z1191,Z1191⟩,⟨Z1968,Z6830,Z1968,Z1968⟩,⟨(R u56 Z2797 56),Z7574,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z537,(R Z4625 u103 103),Z537,Z537⟩,⟨Z1354,Z5982,Z1354,Z1354⟩,⟨Z2187,Z7082,Z2187,Z2187⟩,⟨Z3158,(R Z7675 u52 52),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R Z7820 u52 52),(R u1 Z44 1)⟩,⟨(R u16 Z796 16),Z4952,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),Z6402,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z7336,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3764,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1116,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1116,Z1116⟩,⟨(R u100 Z1847 100),Z6743,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2587 49),Z7522,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,(R (R Z4144 u14 14) u78 78),Z392,Z392⟩,⟨(R u56 Z1210 56),Z5516,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2001,(R Z6863 u52 52),Z2001,Z2001⟩,⟨(R u113 Z2921 113),Z7593,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,(R (R Z4755 u14 14) u78 78),Z558,Z558⟩,⟨Z1388,Z6050,Z1388,Z1388⟩,⟨Z2224,Z7099,Z2224,Z2224⟩,⟨(R u127 Z3243 127),Z7698,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,Z4997,Z929,Z929⟩,⟨(R u29 Z1554 29),Z6466,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z7373,Z2469,Z2469⟩⟩,⟨⟨Z310,Z3859,Z310,Z310⟩,⟨Z1139,(R (R (R Z5146 u14 14) u78 78) u96 96),Z1139,Z1139⟩,⟨(R u100 Z1864 100),Z6794,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2682 49),Z7539,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4168 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R Z5601 u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u100 Z2074 100),Z6948,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2989,Z7633,Z2989,Z2989⟩⟩,⟨⟨Z574,(R Z4802 u96 96),Z574,Z574⟩,⟨Z1408,Z6118,Z1408,Z1408⟩,⟨(R u60 Z2252 60),(R Z7166 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3320,Z7716,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z985 u84 84),(R (R Z5059 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z7490,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3975,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1170,Z5210,Z1170,Z1170⟩,⟨Z1935,Z6813,Z1935,Z1935⟩,⟨Z2769,(R Z7555 u52 52),Z2769,Z2769⟩⟩,⟨⟨(R Z506 u78 78),Z4336,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1333,(R Z5732 u96 96),Z1333,Z1333⟩,⟨Z2156,Z6985,Z2156,Z2156⟩,⟨(R u127 Z3038 127),Z7655,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z600,Z4847,Z600,Z600⟩,⟨(R u60 Z1426 60),Z6202,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R Z7232 u52 52),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,Z7743,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7801,(R u65 Z29 65)⟩,⟨(R Z772 u80 80),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1474 29),Z6350,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z7310,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1782,Z6678,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z7510,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z4115,Z369,Z369⟩,⟨Z1196,(R Z5420 u96 96),Z1196,Z1196⟩,⟨Z1972,Z6834,Z1972,Z1972⟩,⟨(R (R Z2836 u103 103) u120 120),Z7578,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z543,Z4736,Z543,Z543⟩,⟨Z1358,Z5998,Z1358,Z1358⟩,⟨Z2194,Z7086,Z2194,Z2194⟩,⟨(R Z3182 u64 64),Z7679,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R Z7833 u52 52),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4968 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z6418,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z7344,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨Z1124,(R (R Z5125 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u100 Z1851 100),Z6753,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2591 49),Z7526,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4148 u14 14) u78 78) u96 96),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5537 u96 96),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2034,(R Z6870 u52 52),Z2034,Z2034⟩,⟨(R u113 Z2934 113),Z7608,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,(R (R (R Z4760 u14 14) u78 78) u103 103),Z562,Z562⟩,⟨Z1392,Z6066,Z1392,Z1392⟩,⟨Z2236,Z7116,Z2236,Z2236⟩,⟨(R u127 Z3254 127),Z7702,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z933 u84 84),(R Z5006 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1565 29),Z6486,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2482,Z7378,Z2482,Z2482⟩⟩,⟨⟨Z322,Z3863,Z322,Z322⟩,⟨Z1143,(R (R Z5160 u14 14) u78 78),Z1143,Z1143⟩,⟨(R u100 Z1868 100),Z6799,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2719 113),Z7543,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R (R Z4172 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1267 29),Z5633,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),Z6952,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2993 u124 124),Z7638,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4815 u96 96),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1412,Z6134,Z1412,Z1412⟩,⟨(R Z2264 u36 36),Z7181,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3333,(R Z7720 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3683,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z991 20),(R (R Z5064 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6578 u52 52),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z7494,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,⟨Z1175,Z5245,Z1175,Z1175⟩,⟨Z1941,Z6818,Z1941,Z1941⟩,⟨Z2779,Z7559,Z2779,Z2779⟩⟩,⟨⟨(R Z510 u78 78),(R Z4378 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,(R Z5745 u96 96),Z1341,Z1341⟩,⟨Z2170,(R Z7000 u64 64),Z2170,Z2170⟩,⟨Z3045,Z7660,Z3045,Z3045⟩⟩,⟨⟨Z607,(R Z4854 u96 96),Z607,Z607⟩,⟨(R u20 Z1430 20),Z6237,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2306 45),Z7240,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3384,(R Z7757 u52 52),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35967 ok35967)
