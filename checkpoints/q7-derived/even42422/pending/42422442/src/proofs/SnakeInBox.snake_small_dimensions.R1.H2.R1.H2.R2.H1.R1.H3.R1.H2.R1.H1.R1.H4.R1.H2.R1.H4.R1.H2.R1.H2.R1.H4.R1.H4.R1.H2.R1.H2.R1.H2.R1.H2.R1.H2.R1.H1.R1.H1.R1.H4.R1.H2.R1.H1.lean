import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s35119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 1153029267752779812) (lf 57349)) (node (lf 84122774184073) (lf 6198808649475800924176) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543159) (lf 7896071249239915102252) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1062957274601717828) (lf 761931) (lf 761931))) (node (node (lf 1122313) (lf 3506497) (lf 1153051260267364422) (lf 1122313)) (node (lf 8412526040113757855906) (lf 7895918115857467949080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 8265060184905422045248) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 8781316786604770230280) (lf 843877) (lf 843877))) (node (node (lf 112711552868493) (lf 878285499884830736) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772000427) (lf 94568469331996) (lf 15772000427) (lf 15772000427)) (node (lf 13490512009) (lf 1062934733606715404) (lf 13490512009) (lf 13490512009)) (node (lf 7047028777) (lf 17181016076) (lf 7047028777) (lf 7047028777))) (node (node (lf 10182836929063844724740) (lf 810742494416699427) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16308936883) (lf 117658348077086) (lf 16308936883) (lf 16308936883)) (node (lf 123158994157712) (lf 13288824902) (lf 123158994157712) (lf 123158994157712)) (node (lf 139104664576181) (lf 1153056754604359702) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597579) (lf 3211543) (lf 972885282792177702) (lf 1597579)) (node (lf 253979) (lf 6346436645261274316816) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 8264952088618760306734) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1130534361642156102) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370119) (lf 3162443) (lf 1153051262549065832) (lf 110511187370119)) (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922744) (lf 9298167931624653324364) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 17180983304) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750407) (lf 9664225296) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739076749) (lf 7896071240443822080028) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 1130531059349127182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 130851414065166) (lf 1941613) (lf 1941613))) (node (node (lf 12147990677) (lf 11677319203) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 7379481348182792060968) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449541) (lf 16510050422) (lf 16443449541) (lf 16443449541)) (node (lf 1112522164304265398) (lf 130853024677926) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 1153052357631524902) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 6715398548333900709904) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499739) (lf 8265060175009817395246) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 1108013062084804712) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999399) (lf 8265042148516679974936) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940559313576148996) (lf 1130494775062216712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 6420223629252828135454) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980293) (lf 1130531059751780372) (lf 13758980293) (lf 13758980293)) (node (lf 139104127393965) (lf 1071975468100337678) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834835) (lf 12214362166) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258023) (lf 9298023796645367906344) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 1130504672680280102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020088513050675347516) (lf 135253084520516) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 1044953873959944260) (lf 2617368583)) (node (lf 1466531) (lf 8265060158517142978576) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 8265105214304626065460) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 8707493781512778776584) (lf 1827031) (lf 1827031))) (node (node (lf 24740957888517) (lf 3424633) (lf 24740957888517) (lf 24740957888517)) (node (lf 128105521160359) (lf 86871887822876) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 1130538755527983112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 8781713103371979554824) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 774711505823563816) (lf 1204243) (lf 1204243)) (node (lf 3020234769) (lf 95668115193886) (lf 3020234769) (lf 3020234769)) (node (lf 1630351) (lf 1044920335768289302) (lf 1630351) (lf 1630351)) (node (lf 202317522370664) (lf 91269531746326) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7895918115861830975622) (lf 1008918479804039244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 7527055302971760164908) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 1130512370469748792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304157438144) (lf 17181769832) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 9002902910864219226148) (lf 77978150488493595035746308)) (node (lf 119309428007063) (lf 7526974222785304559632) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542185) (lf 7527172396562072010796) (lf 35737953542185) (lf 35737953542185)) (node (lf 778267) (lf 1098986071620747332) (lf 778267) (lf 778267))) (node (node (lf 40134926016521) (lf 3195205) (lf 1099005866923688040) (lf 40134926016521)) (node (lf 1368103) (lf 6641584554839210524696) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 117660629778496) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 972859992011096072) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 774708755769425936) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 698140415144149006) (lf 14564270277) (lf 14564270277)) (node (lf 128108541542600) (lf 1153052355886694412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268876947) (lf 918841537910636588) (lf 10268876947) (lf 10268876947)) (node (lf 8929043885775664726162) (lf 6420241649148895789096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 1769627) (lf 1728659) (lf 1728659)) (node (lf 16443547829) (lf 108862657576996) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 3424537) (lf 1153029267886997542) (lf 1089541)) (node (lf 1269899) (lf 9297915697060171284496) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 7527091332868290822190) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 127557845606504) (lf 1728667) (lf 1728667))) (node (node (lf 92919001325701) (lf 3359063) (lf 1153055660998295662) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 9297942723055982067736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 878300893584719896) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062944631225090188) (lf 8265042150715703230492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925323) (lf 1130537656418992142) (lf 1925323) (lf 1925323)) (node (lf 7315693645) (lf 7305649321597894688782) (lf 7315693645) (lf 7315693645))) (node (node (lf 30238650343447) (lf 918841538447507508) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 95668786282536) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832672917) (lf 747687708499165220) (lf 14832672917) (lf 14832672917)) (node (lf 7852597305) (lf 108863999754296) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 1044953873154637880) (lf 11074117765)) (node (lf 855771350710796430) (lf 7895990169053459496976) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516123) (lf 9298167915131978907694) (lf 516123) (lf 516123)) (node (lf 2072797) (lf 1130534364192292972) (lf 2072797) (lf 2072797))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 112160387203096) (lf 7046766629) (lf 7046766629)) (node (lf 15369543813) (lf 1130512367248523272) (lf 15369543813) (lf 15369543813)) (node (lf 16443547813) (lf 8781541966586139164680) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 918841536836894748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 9297915704756752678942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738501) (lf 140754333892628) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930401964) (lf 1153052356020912142) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118208171548823) (lf 963875879145463872) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 8265060171711282511912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 1130512369261789222) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 129755660517446) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 123154966773776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 138550545711156) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818524) (lf 6051171642093026263048) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 6715371533333206204444) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 698139315498287116) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 9076870015751124008968) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 878307491728326696) (lf 12013707411) (lf 12013707411)) (node (lf 368657) (lf 7527091324072197799966) (lf 368657) (lf 368657)) (node (lf 13624729743) (lf 1130537656955863062) (lf 13624729743) (lf 13624729743)) (node (lf 16443662515) (lf 135249997512726) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 95669054717996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1130533261190987832) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 17181802604) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 140751985213476) (lf 1335429)) (node (lf 119309428007049) (lf 6420178585559972954128) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825639465) (lf 7896125292435443646508) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608356753915930) (lf 140754334285892) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 140753327816812) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 8265060189303468556360) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582794) (lf 819734300642795536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3020201997) (lf 8264952078723155656732) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 828747553117241358) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541313192) (lf 1153003977508569102) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 86321931657349) (lf 1135014320024813612) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 7379472340983537303592) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352197) (lf 15570264168) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 135250937036836) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 1153030367398641702) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 6715389541134645952528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7084382990303170461848) (lf 100067235512366) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810525) (lf 138005085618292) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3539287) (lf 110511187435657) (lf 110511187435657)) (node (lf 2751782949) (lf 7527082313574408159256) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 7231871349203642138632) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387271) (lf 1008913529116033048) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154436111) (lf 9298077833243826683932) (lf 3154436111) (lf 3154436111)) (node (lf 59928551710733) (lf 738675560972320788) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429645) (lf 972868788506902542) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098979476296319124) (lf 8264952085320225423400) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269854691476) (lf 1130512369127571492) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 206715971502136) (lf 135252279214136) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 140751985377336) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 98965710602256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 8264961099116549947444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 1130537662861443182) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 3825541129) (lf 9298167903037351002136) (lf 3825541129) (lf 3825541129)) (node (lf 12027736542807803314182) (lf 1130531058946473992) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 1044953869933412360) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973577) (lf 13087506460) (lf 1140973577) (lf 1140973577)) (node (lf 385069) (lf 7527046288075924013086) (lf 385069) (lf 385069)) (node (lf 130306960629957) (lf 1130494776001740822) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 127553281785876) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 117659019165736) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 1062940781927301158) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910172) (lf 15571026024) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 1044953874094161990) (lf 13355786375)) (node (lf 95119098552453) (lf 7084252369413516525592) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 23623114846) (lf 8781289765007005958152) (lf 23623114846) (lf 23623114846))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044928033423917192) (lf 92369446043676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1477237857281687560) (lf 747682759690207244) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 918826693899681832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532497) (lf 7379562407478526738462) (lf 532497) (lf 532497)) (node (lf 1071978770662473870) (lf 16845684774) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224480056519836713138) (lf 7305658333195195957270) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 16912769148) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 1130538758749208632) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326211) (lf 17181884534) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 972878685722312742) (lf 1335431)) (node (lf 7969822186296669536392) (lf 7526983229984559317008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 1130531063107223622) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432583) (lf 3293511) (lf 140753864687732) (lf 84122371432583)) (node (lf 96218610196615) (lf 7895981166252251250712) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 9298167929425630068808) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204107) (lf 918841536031588368) (lf 17043571204107) (lf 17043571204107)) (node (lf 90673421238057828838834188) (lf 9297978754052024352796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906121) (lf 1130512367651176462) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 819750800632234030) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337380) (lf 9297933724652820332584) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14161584277) (lf 15973179502) (lf 14161584277) (lf 14161584277)) (node (lf 135805928259766) (lf 108862791794726) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 8707908129171172032550) (lf 2483200005)) (node (lf 120956816408716) (lf 8264916043329066860560) (lf 120956816408716) (lf 120956816408716)) (node (lf 864792845495894168) (lf 9298023799943902789678) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8389369933) (lf 1062977065811017832) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 100065759117336) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 16845438984) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 9002758780282980319240) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745239183) (lf 13087473688) (lf 11745239183) (lf 11745239183)) (node (lf 61026049777679) (lf 117658213859356) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 891797948303196180) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307900154029) (lf 972886380693209102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371463) (lf 900827140072210486) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772796951) (lf 8264961092519480180776) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 1071946881670430756) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 127556503011396) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 1153056756886061112) (lf 1543577607)) (node (lf 417827) (lf 7527136352371890192400) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 105565196386356) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 1130538762775740532) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 3178869) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716168335525) (lf 7084261378811794538524) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 1130534357481406472) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1108004264716713992) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956877) (lf 963877533244899358) (lf 9731956877) (lf 9731956877)) (node (lf 4362461201) (lf 7084333437505344225310) (lf 4362461201) (lf 4362461201)) (node (lf 1958091) (lf 1130511268676403222) (lf 1958091) (lf 1958091)) (node (lf 7449976937) (lf 9002893894868871446548) (lf 7449976937) (lf 7449976937))) (node (node (lf 118208171532423) (lf 13422362691) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 6641611587432091074604) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 140754334040102) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249042624) (lf 16510550134) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 140751985492038) (lf 11208417415)) (node (lf 99517413499013) (lf 6420178589958019465240) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 123157516910646) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 6051198663690790535176) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485291) (lf 7084324429206577840156) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 118757658820620) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274537) (lf 14496661516) (lf 7047274537) (lf 7047274537))) (node (node (lf 29139004465171) (lf 13087604776) (lf 29139004465171) (lf 29139004465171)) (node (lf 7717969971) (lf 105563719991326) (lf 7717969971) (lf 7717969971)) (node (lf 1843401) (lf 13153894427) (lf 1843401) (lf 1843401)) (node (lf 8389566517) (lf 1153022669743390742) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683667218452) (lf 6420151563962208682000) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339772813337) (lf 7527091331768779194412) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622395033) (lf 118760410406980) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 8560036937906308562980) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 972886382169604132) (lf 90117)) (node (lf 101715094462613) (lf 6420169578360718196752) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 8265006130714777223212) (lf 31339772715033) (lf 31339772715033)) (node (lf 778323) (lf 1130533261996294212) (lf 778323) (lf 778323))) (node (node (lf 13745036271621) (lf 3522881) (lf 1153052359779008582) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 8264852997332330070040) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 9298077853035035983936) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 82472499068936) (lf 843843) (lf 843843))) (node (node (lf 95118293049477) (lf 878287698908119056) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452171) (lf 6641611578635998052380) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 1071941932861472780) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047028777) (lf 972867688861040652) (lf 7047028777) (lf 7047028777))) (node (node (lf 10182836931262867980292) (lf 864785690750451747) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 9298167906335885885470) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 13288562758) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 91270471270436) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335443) (lf 3277079) (lf 8707745999584586399782) (lf 1335443)) (node (lf 1286299) (lf 6420223621556246741008) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 9297969756748374245422) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826971) (lf 1130537660177088582) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111943) (lf 3391821) (lf 1153056760107286632) (lf 110512261111943)) (node (lf 127005875364007) (lf 7084333434206809341976) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922744) (lf 123158993305676) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819))) (node (node (lf 81604190059559036492267526) (lf 13087408144) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119165653132) (lf 8265006121918684200988) (lf 95119165653132) (lf 95119165653132)) (node (lf 1679563) (lf 1062934733740933134) (lf 1679563) (lf 1679563)) (node (lf 8389501035) (lf 134149948997646) (lf 8389501035) (lf 8389501035))) (node (node (lf 12147925125) (lf 11678277678) (lf 12147925125) (lf 12147925125)) (node (lf 134702322573461) (lf 7895990182247599030312) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564237461) (lf 16846340214) (lf 14564237461) (lf 14564237461)) (node (lf 7986913385) (lf 135251071254566) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 1153029269094957112) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 7084333429808762830864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007677) (lf 9298077843139431333934) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 140753058881640) (lf 16980386013) (lf 16980386013))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 109961363914776) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940561512599404548) (lf 828747552714588168) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 878296495806578716) (lf 10671480967) (lf 10671480967)) (node (lf 1071952929991475342) (lf 6715371534432717832222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480331) (lf 1071941933398343700) (lf 15906480331) (lf 15906480331)) (node (lf 1135037413930598604) (lf 140751985033230) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118207768879251) (lf 13087719478) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 105564391079976) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 882796796832153638) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020088513050675216444) (lf 17181474884) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 1062968272469459012) (lf 4764852231)) (node (lf 1351717) (lf 9298077826646756917264) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 117659824472116) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 5460875831733246869512) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932933) (lf 3449251) (lf 42333143932933) (lf 42333143932933)) (node (lf 128104447402121) (lf 6346436651858344083484) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 140747891343368) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 9003074032256896827400) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 878296496611885096) (lf 1543675923) (lf 1543675923)) (node (lf 368681) (lf 8264952079822667284510) (lf 368681) (lf 368681)) (node (lf 1958111) (lf 1130531059885998102) (lf 1958111) (lf 1958111)) (node (lf 7986913395) (lf 14496743446) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900690) (lf 1135019269370642508) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 7895990184446622285868) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 138003206307896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 130857722298476) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 9076689887159191650340) (lf 1106053)) (node (lf 101715094446217) (lf 85771570872336) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 8265042159511796252716) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1130537660042870852) (lf 680011) (lf 680011))) (node (node (lf 40134926082057) (lf 3227973) (lf 1108013066178445416) (lf 40134926082057)) (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 9298167925027583557696) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 8781325793804024987656) (lf 1925349) (lf 1925349))) (node (node (lf 6346382602072256233604) (lf 878296495001272336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8264925057125391384604) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 10403037198) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542568) (lf 82472901722126) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626131) (lf 1008900885470511148) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 6641602578033813061672) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1769595) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 14496858148) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 872488965) (lf 3490073) (lf 972886382303821862) (lf 872488965)) (node (lf 1286173) (lf 92368640737296) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 7896026214343152943150) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 138004280311912) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370117) (lf 3408215) (lf 1153056760509939822) (lf 110511187370117)) (node (lf 8486322021408760414342) (lf 95667712540696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 138552827412566) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 8781388844198808289288) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 864774695634100248) (lf 96216999387275) (lf 96216999387275)) (node (lf 129753983254668) (lf 109961632350236) (lf 129753983254668) (lf 129753983254668)) (node (lf 1663115) (lf 1130485979774369812) (lf 1663115) (lf 1663115)) (node (lf 8389501005) (lf 1153011674090078222) (lf 8389501005) (lf 8389501005))) (node (node (lf 47830836387863) (lf 963869282075697204) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 6715425583125804515368) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443285653) (lf 828752501791981604) (lf 16443285653) (lf 16443285653)) (node (lf 206716105818216) (lf 14497022008) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 1062968271664152632) (lf 13221601413)) (node (lf 999886538786652302) (lf 9297942718657935556624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1007679) (lf 123156980039726) (lf 1007679) (lf 1007679)) (node (lf 1810589) (lf 1099008061853302892) (lf 1810589) (lf 1810589))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 31338833158153) (lf 8265105198911463276568) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 118757658787848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 9002902895471056437256) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 1187857) (lf 1187857)) (node (lf 3154485289) (lf 92369580261406) (lf 3154485289) (lf 3154485289)) (node (lf 15906480325) (lf 10403102742) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 1153056754067488782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834823) (lf 1135012667535654947) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 9298077839840896450600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653084887) (lf 138003206160422) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224653533) (lf 134153707094086) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 1153049061109858372) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 138548129792016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 9298023804341949300790) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818524) (lf 7305550239107557474312) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 128105521160329) (lf 7084306414808068325404) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 10403020812) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1153052355618258952) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 900812289282998307) (lf 14161191059) (lf 14161191059)) (node (lf 4362412049) (lf 8264961087021922041886) (lf 4362412049) (lf 4362412049)) (node (lf 16040681615) (lf 11007123492) (lf 16040681615) (lf 16040681615)) (node (lf 16577880275) (lf 17181098006) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 6715425585324827770924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 1071957876786708536) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 135255903092846) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 8707908128071660404772) (lf 1597573)) (node (lf 828746454143238280) (lf 6641539514444890226704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 8265060173910305767468) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 118760544624710) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869319544422404) (lf 3162439) (lf 1108016364713328750) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 6420241640352802766872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 9298077857433082495048) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 864770297587589136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315234853) (lf 98966515908636) (lf 7315234853) (lf 7315234853)) (node (lf 15638143177) (lf 1130504671069667342) (lf 15638143177) (lf 15638143177)) (node (lf 128108407095464) (lf 91268994875406) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 99516339658901) (lf 11544059948) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 7527046293573482151976) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443449555) (lf 16846225512) (lf 16443449555) (lf 16443449555)) (node (lf 135805995245751) (lf 17181212708) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 1071975469710950438) (lf 1409392645)) (node (lf 85837127663780156267462668) (lf 7084324422609508073488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992488) (lf 7379562416274619760686) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321741) (lf 138005219836022) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261177481) (lf 3359067) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833174565) (lf 8264952076524132401176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 1130481580922486792) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 7305658325498614562824) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956871) (lf 10200834072) (lf 9731956871) (lf 9731956871)) (node (lf 7449468967) (lf 112160655638556) (lf 7449468967) (lf 7449468967)) (node (lf 59929625468997) (lf 1130494775867523092) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 1153012773601722382) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371475) (lf 13087703092) (lf 47830836371475) (lf 47830836371475)) (node (lf 1098977826827436180) (lf 9297969753449839362088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070428668052) (lf 118758262923300) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1024123) (lf 17181376568) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 1153049060304551992) (lf 7231862348606289805445)) (node (lf 303139) (lf 7084369458605781860368) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 9297978767246163886132) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1130538762373087342) (lf 1826911) (lf 1826911))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046897705) (lf 123155503644696) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1062934733338279944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1062968268442927112) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957193) (lf 783715955963707422) (lf 1140957193) (lf 1140957193)) (node (lf 4362461225) (lf 9297933719155262193694) (lf 4362461225) (lf 4362461225)) (node (lf 130305886822541) (lf 828744803063103510) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 9298167911833444024360) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 1071947981182058534) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054703836) (lf 15839461484) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 1062968272603676742) (lf 10134610055)) (node (lf 125905692598437) (lf 7526974227183351070744) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074909) (lf 8265105215404137693238) (lf 4094074909) (lf 4094074909)) (node (lf 23623114844) (lf 9002650693891923230728) (lf 23623114844) (lf 23623114844))) (node (node (lf 112710479093899) (lf 3441021) (lf 112710479093899) (lf 112710479093899)) (node (lf 1044936279962468488) (lf 6420241642551826022428) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1477237857281671176) (lf 882790748511567884) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9076870068535266164902) (lf 91268860657676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 918841537642201128) (lf 1220629) (lf 1220629)) (node (lf 11215908652483279650832) (lf 7527136360068471586846) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1679561) (lf 12349300792) (lf 1679561) (lf 1679561)) (node (lf 2007157) (lf 972868789043773462) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 16912449603) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 140754334187576) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 8560118003799113007142) (lf 1597575)) (node (lf 972878684850667656) (lf 8264852992934283558928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825541145) (lf 9298167914032467279916) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 1062958374113345606) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454791) (lf 3342663) (lf 140753998905462) (lf 92918464454791)) (node (lf 127005338443943) (lf 8264916047727113371672) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 123158724870216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204103) (lf 1008913528579162128) (lf 17043571204103) (lf 17043571204103)) (node (lf 95119232770189) (lf 100066027552796) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 118757658837006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 14496677902) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147957909) (lf 900827139535339566) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 94569274638376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443400341) (lf 16846274670) (lf 16443400341) (lf 16443400341)) (node (lf 135805928128694) (lf 14496874534) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 1153049059096592422) (lf 4630683653)) (node (lf 990878240020267148) (lf 9297933711458680799248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845361676440) (lf 105564793733166) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241755165) (lf 1130533264412213352) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2751782921) (lf 8265006119719660945432) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1153012773199069192) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 123155772080156) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124496039062568972) (lf 1130512368053829652) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127590605) (lf 8707754993589701623822) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 918834384642424867) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 9297978760649094119464) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1098968479434702884) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 129755526299716) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 972886384317087812) (lf 2617319431)) (node (lf 1351843) (lf 9298023783451228373008) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 109963242962996) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 140754334679156) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 92919941079177) (lf 7526983236581629083676) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909063) (lf 1098963530357309448) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 140751984984072) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956873) (lf 10940039198) (lf 9731956873) (lf 9731956873)) (node (lf 532527) (lf 7895990176750040891422) (lf 532527) (lf 532527)) (node (lf 1663119) (lf 891797948437413910) (lf 1663119) (lf 1663119)) (node (lf 909421) (lf 8707754996888236507156) (lf 909421) (lf 909421))) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 6715398563727063498796) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 882806692436803640) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 2097368) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 1153049061244076102) (lf 13355901063)) (node (lf 125906229502117) (lf 6641539518842936737816) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 138550679928886) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 6124985639985762959368) (lf 17248821469) (lf 17248821469))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 7181033515) (lf 7527046286976412385308) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 138003205947404) (lf 110514274869385) (lf 110514274869385)) (node (lf 860261) (lf 127552744914956) (lf 860261) (lf 860261))) (node (node (lf 29139004497941) (lf 783720896249823267) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 109961766567966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1646737) (lf 13154607172) (lf 1646737) (lf 1646737)) (node (lf 7852564533) (lf 1108004265656238102) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428896601853558792) (lf 7084234350616960499728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655861) (lf 9297978762848117375020) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905540248) (lf 138003206406212) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 8707610890496253411364) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 8707755005684329529380) (lf 90119)) (node (lf 101715094462601) (lf 6715317483540607893520) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655849) (lf 9298023798844391161900) (lf 3825655849) (lf 3825655849)) (node (lf 778315) (lf 1071964473856475204) (lf 778315) (lf 778315))) (node (node (lf 22541666230281) (lf 3547567) (lf 1153056757825585222) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 86871619387416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 112163071557696) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 6124994647185017716744) (lf 843811) (lf 843811))) (node (node (lf 112710479093893) (lf 756694357259911184) (lf 112710479093893) (lf 112710479093893)) (node (lf 15772016811) (lf 6715398554930970476572) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 140747891376140) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608430249) (lf 1062968268711362572) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321931657363) (lf 900827139401121836) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308953267) (lf 123155906297886) (lf 16308953267) (lf 16308953267)) (node (lf 1761491) (lf 16845946950) (lf 1761491) (lf 1761491)) (node (lf 139104664461493) (lf 101166076067876) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597587) (lf 3375385) (lf 8781532975879558823974) (lf 1597587)) (node (lf 1302683) (lf 6715371526736136437776) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3457357) (lf 1153052362329145452) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 7527055291976643887128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17181450430) (lf 138552156323916) (lf 17181450430) (lf 17181450430)) (node (lf 8929278100447367282850) (lf 7305649318299359805448) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448974183116652550) (lf 878296495538143256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 129753983303844) (lf 9298023790048298139676) (lf 129753983303844) (lf 129753983303844)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 135249460641806) (lf 7315742797) (lf 7315742797))) (node (node (lf 6641530511650192507012) (lf 13087653934) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 8264925063722461151272) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449493) (lf 2097307) (lf 16443449493) (lf 16443449493)) (node (lf 7986913337) (lf 17181229094) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 972886383511781432) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 7379481334988652527632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516147) (lf 112161863598126) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 140754334580840) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 7896125281440327368728) (lf 3825541157) (lf 3825541157)) (node (lf 13758963909) (lf 882790748243132424) (lf 13758963909) (lf 13758963909)) (node (lf 15906676901) (lf 972886380290555912) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 7084306415907579953182) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980237) (lf 1130537656821645332) (lf 13758980237) (lf 13758980237)) (node (lf 1135037413930598572) (lf 8707908115977032499214) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87421443301511) (lf 900827140743299136) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 8265042157312772997160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248573974) (lf 1130511269750145062) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020088513050138345532) (lf 14497136710) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 1071975471724216388) (lf 2617434119)) (node (lf 29140078370853) (lf 112159850332176) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056347) (lf 9298167918430513791028) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 5534662808028219293704) (lf 1826975) (lf 1826975))) (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716168319113) (lf 6420223628153316507676) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 140754333794312) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1153051256106614792) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 783718705078321192) (lf 3422740499) (lf 3422740499)) (node (lf 4362444817) (lf 98966650126366) (lf 4362444817) (lf 4362444817)) (node (lf 1958031) (lf 1071941933532561430) (lf 1958031) (lf 1958031)) (node (lf 7852679219) (lf 127553416003606) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026202252887867526) (lf 13690830915) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 8264925065921484406828) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1044936279022436408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 134156257230956) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1153030367264423972) (lf 1138821)) (node (lf 119307280490633) (lf 6198817656675055681552) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543157) (lf 9298059827641410191404) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 1130538759554515012) (lf 1007691) (lf 1007691))) (node (node (lf 79790579942186610048679940) (lf 3260741) (lf 140753059381352) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 7084306412609045069848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885))) (node (node (lf 7526974222789667537028) (lf 878297594512916496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403964941) (lf 9297942725255005323292) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490495625) (lf 738675560569667598) (lf 13490495625) (lf 13490495625)) (node (lf 1049465172316979368) (lf 7231799294908138962958) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537312403) (lf 1008913530458210348) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864371) (lf 6715389554328785485864) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 2056408) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 127554355527716) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 8707755006783841157158) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 6420241635954756255760) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716973658265) (lf 8264961095818015064110) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 130856380489838) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111941) (lf 3424599) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 9002749773083725561864) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 7896125283639350624284) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 9932333076) (lf 15772246155) (lf 15772246155)) (node (lf 8389500973) (lf 7231871352502177021966) (lf 8389500973) (lf 8389500973))) (node (node (lf 47830433718279) (lf 1008913530995081268) (lf 47830433718279) (lf 47830433718279)) (node (lf 828761849185206420) (lf 7084360464600666636328) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1098999269854691524) (lf 882795697320525860) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 206716105818168) (lf 127555697705016) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 1098997068683182136) (lf 11074183301)) (node (lf 999903581552459926) (lf 95667175669776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 417835) (lf 138550143057966) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 1130537662727225452) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 57728185999397) (lf 9298122867041077215256) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 138003205914632) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9076689871766028861448) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 10940022812) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461229) (lf 6420241643651337650206) (lf 4362461229) (lf 4362461229)) (node (lf 13758931085) (lf 10067337238) (lf 13758931085) (lf 13758931085)) (node (lf 1135037413527748780) (lf 107762072190996) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118207768879239) (lf 12885426211) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957927) (lf 112161460944936) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 1044926383417786406) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131228) (lf 135253218738246) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 1153051260133146692) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 5829873772398985314328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 105565330604086) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818524) (lf 972855593964519432) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 828755251310133384) (lf 7379454319987958022172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1477237857281687620) (lf 16845471756) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577781959) (lf 1153056753664835592) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 900812295390167080) (lf 12013723795) (lf 12013723795)) (node (lf 532521) (lf 9297978755151535980574) (lf 532521) (lf 532521)) (node (lf 14966907023) (lf 16845668388) (lf 14966907023) (lf 14966907023)) (node (lf 16577880243) (lf 6789140491931134230550) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7084360466799689891884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 1130534360702631992) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 17181818990) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 1153051257985663012) (lf 1138823)) (node (lf 972861642219094152) (lf 6715326490739862650896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 9298077842039919706156) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 138003206422598) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209030) (lf 3211591) (lf 140753462034542) (lf 79791760605869320014209030)) (node (lf 88859811120685952352403462) (lf 7084324427007554584600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 108860778528776) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582788) (lf 900809545336029200) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7315234829) (lf 7084369465202851627036) (lf 7315234829) (lf 7315234829)) (node (lf 14564270217) (lf 882790748645785614) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 101164599672846) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537345173) (lf 13087637548) (lf 10537345173) (lf 10537345173)) (node (lf 64324987297813) (lf 7895981175048344272936) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352149) (lf 15838961772) (lf 14564352149) (lf 14564352149)) (node (lf 135805189939383) (lf 101166210285606) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 1108004266729979942) (lf 2483134469)) (node (lf 86321998758028) (lf 7379472327789397770256) (lf 86321998758028) (lf 86321998758028)) (node (lf 864792845495992472) (lf 7527136368864564609070) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 17181638811) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261243017) (lf 3391835) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 1130485978969063432) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 972868788104249352) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938927759) (lf 10939990040) (lf 96217938927759) (lf 96217938927759)) (node (lf 7449468943) (lf 8265105201110486532124) (lf 7449468943) (lf 7449468943)) (node (lf 59928551661581) (lf 882790749048438804) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1153022669206519822) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832446984211) (lf 864791188308672547) (lf 47832446984211) (lf 47832446984211)) (node (lf 1098979476296204436) (lf 98967321215016) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098999269451923604) (lf 1044925283906158628) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1007723) (lf 108864805060676) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1105927) (lf 3309863) (lf 1153051259327840312) (lf 1105927)) (node (lf 319523) (lf 9297978747454954586128) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 100067638165556) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 140753461534830) (lf 6510338135) (lf 6510338135))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 7046766601) (lf 138548666662936) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504384708614) (lf 1130533257969762312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 1071975467697684488) (lf 7449927751) (lf 7449927751))) (node (node (lf 1224988445433233416) (lf 864777994370547742) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3154452497) (lf 94568603549726) (lf 3154452497) (lf 3154452497)) (node (lf 8707854107422429315212) (lf 1130504671606538262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 135249863294996) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 123156577386536) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1130537658029604902) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224555201) (lf 15973679214) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 1071975471858434118) (lf 11208351879)) (node (lf 99517145063557) (lf 85772107743256) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107765) (lf 117659958689846) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 9076437670186895654920) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 1044936279962452104) (lf 6641602571436743295004) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512069) (lf 1130511268005314572) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 107761535320076) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496403) (lf 1008913530189774888) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 1843405) (lf 12349038648) (lf 1843405) (lf 1843405)) (node (lf 8389566579) (lf 972878684648570902) (lf 8389566579) (lf 8389566579))) (node (node (lf 10330428896601853558792) (lf 16913031292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 98967589650476) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272217) (lf 891820488761327684) (lf 15101272217) (lf 15101272217)) (node (lf 3449251) (lf 7231871364596804927524) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1153022670817132582) (lf 1204363)) (node (lf 972878684850651272) (lf 9297870661063897497616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719541) (lf 123156845821996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1130533262130511942) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499207) (lf 3408201) (lf 8781713156148537688168) (lf 110510650499207)) (node (lf 127005875314855) (lf 9297933715856727310360) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197744825) (lf 138551887888456) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 9663963152) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 7379562406379015110684) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 138003205963790) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 127552879132686) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 918841538044854318) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 6715398561528040243240) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482329) (lf 16375832692) (lf 16443482329) (lf 16443482329)) (node (lf 1112522164304265398) (lf 127554489745446) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8781713119864653971494) (lf 4630814725)) (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 7527172397661583638574) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1071984265065775208) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7046766631) (lf 9298023787849274884120) (lf 7046766631) (lf 7046766631)) (node (lf 42336097181701) (lf 1130493675550572552) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 1153022668803866632) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 756694358065217564) (lf 10671480971) (lf 10671480971)) (node (lf 131403384938639) (lf 138548935098396) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 138003206012948) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590573) (lf 9076689875064563744782) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546404981246148614) (lf 963870381587324982) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 100066832859176) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 1107975678689460260) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072701) (lf 130855037943876) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 9002902928456405270596) (lf 4764803079)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 8265060178308352278580) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 140754334695542) (lf 1843423) (lf 1843423))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 1130537656016338952) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940489) (lf 10603749406) (lf 9731940489) (lf 9731940489)) (node (lf 385041) (lf 8264925058224903012382) (lf 385041) (lf 385041)) (node (lf 1827015) (lf 1130512368188047382) (lf 1827015) (lf 1827015)) (node (lf 909417) (lf 140751985082388) (lf 909417) (lf 909417))) (node (node (lf 118209782145159) (lf 963882483530252364) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 7084333445201925619756) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 1130511270958104632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304157438144) (lf 129757942218856) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8781713137456840015942) (lf 13356032135)) (node (lf 125905692565637) (lf 6715326495137909162008) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 7305577260705321746440) (lf 17248821465) (lf 17248821465))) (node (node (lf 95118293082253) (lf 112163272884259) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 7895981168451274506268) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 1044920335097200652) (lf 14564270279) (lf 14564270279)) (node (lf 860233) (lf 129751768203276) (lf 860233) (lf 860233))) (node (node (lf 29138736029701) (lf 783720904101576748) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282405043) (lf 9298077834343338311710) (lf 12282405043) (lf 12282405043)) (node (lf 1843345) (lf 13154345028) (lf 1843345) (lf 1843345)) (node (lf 13724936101522781798452) (lf 140751985098774) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1261038683667218440) (lf 83572547584016) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 8560118002699601379364) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155659) (lf 3178765) (lf 8781541981979301953572) (lf 155659)) (node (lf 119307280507017) (lf 7084252365015470014480) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655833) (lf 105564659515436) (lf 3825655833) (lf 3825655833)) (node (lf 1007711) (lf 1130534361507938372) (lf 1007711) (lf 1007711))) (node (node (lf 40133852274697) (lf 3178821) (lf 1062977069904658536) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 6346436649659320827928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 7305586267904576503816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 878294295977984016) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 7084333436405832597532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 698139315632504846) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 140751985016844) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190675) (lf 918828892922937388) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308920467) (lf 138549069316126) (lf 16308920467) (lf 16308920467)) (node (lf 1990867) (lf 1769499) (lf 1990867) (lf 1990867)) (node (lf 16980549813) (lf 107763145932836) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 9076680881059448520742) (lf 7158066364012550996100)) (node (lf 1269907) (lf 7084306408210998558736) (lf 1269907) (lf 1269907)) (node (lf 101717107875993) (lf 7084369475098456277038) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056403) (lf 140754334302278) (lf 2056403) (lf 2056403))) (node (node (lf 92918464454789) (lf 3490125) (lf 1153055660864077932) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 7895990173451506008088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17181450424) (lf 9298167937122211463254) (lf 17181450424) (lf 17181450424)) (node (lf 1876069) (lf 972867688592605192) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879765196806) (lf 783715955561054232) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 129753983303820) (lf 105563585773596) (lf 129753983303820) (lf 129753983303820)) (node (lf 13758980235) (lf 1130534357884059662) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 17181032462) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 900827139937992756) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 9297942731852075089960) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482309) (lf 2097403) (lf 16443482309) (lf 16443482309)) (node (lf 7986815033) (lf 107764488110136) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 1153030368606601272) (lf 10000375941)) (node (lf 86441664369572064459407374) (lf 7527055287578597376016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 117659421818926) (lf 516139) (lf 516139)) (node (lf 1810637) (lf 1071986464089030764) (lf 1810637) (lf 1810637))) (node (node (lf 5033271307) (lf 3162467) (lf 5033271307) (lf 5033271307)) (node (lf 2751766537) (lf 9298077831044803428376) (lf 2751766537) (lf 2751766537)) (node (lf 13758931077) (lf 891797947497889800) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 8707754990291166740488) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 819740898585133084) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 8264898036627138740254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 1130538756333289492) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1153051256509267982) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985504407) (lf 963875879145439267) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 109962437656616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 891803996086911014) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 127556637229126) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 140751985475652) (lf 4764917767)) (node (lf 88253503491431971867082756) (lf 117657408552976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126004372394033306) (lf 123157382692916) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843297) (lf 78074452492296) (lf 1843297) (lf 1843297))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128105521160357) (lf 6641584557038233780252) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 698136016963354636) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 9003083039456151584776) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 819747494782369827) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 7084369466302363254814) (lf 532525) (lf 532525)) (node (lf 16040681671) (lf 1130534358420930582) (lf 16040681671) (lf 16040681671)) (node (lf 16577896691) (lf 129752439291926) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 13691805772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 9297942734051098345516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1130531062167699512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 135255768875116) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1062968270321975332) (lf 1204357)) (node (lf 119309428007061) (lf 6346391609265000529936) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638497305) (lf 109962706092076) (lf 31339638497305) (lf 31339638497305)) (node (lf 614427) (lf 140750642962500) (lf 614427) (lf 614427))) (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 1099008065946943596) (lf 79791760533807327459983364)) (node (lf 88859811120685952419553314) (lf 8264898033328603856920) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 138551351017536) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 878300893047848976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094009381) (lf 95667980976156) (lf 4094009381) (lf 4094009381)) (node (lf 128107668906181) (lf 747682759824424974) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 7305586271203111387150) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925139) (lf 1135001672419213347) (lf 12147925139) (lf 12147925139)) (node (lf 31339638464533) (lf 7084324435803647606824) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 15570526312) (lf 16309182611) (lf 16309182611)) (node (lf 7986798679) (lf 129753378816036) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 8781541983078813581350) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 6641602564839673528336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288604825) (lf 9297978763947629002798) (lf 106115288604825) (lf 106115288604825)) (node (lf 9224371956932425629850) (lf 138004682965102) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001391241) (lf 3490135) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 7084360455804573614104) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 698134917183275016) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1153011673687425032) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 918841536568459288) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154468879) (lf 8265060165114212745244) (lf 3154468879) (lf 3154468879)) (node (lf 1679437) (lf 10403086356) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7305658328797149446158) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 12080930868) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098979476296319140) (lf 7379508369780556333096) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 990910679371776148) (lf 891802896575283236) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 206716105719864) (lf 129754720993336) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 1108004267937939512) (lf 13221666949)) (node (lf 999903581552459918) (lf 6715425569931664982032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1007667) (lf 7084369478396991160372) (lf 1007667) (lf 1007667)) (node (lf 14832738461) (lf 140754334613612) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 3391851) (lf 11476787339) (lf 11476787339)) (node (lf 57727112224777) (lf 117657945423896) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687899719) (lf 1044920334828765192) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 1153030365385375752) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 10469531676) (lf 1140973581) (lf 1140973581)) (node (lf 3154485265) (lf 7084324430306089467934) (lf 3154485265) (lf 3154485265)) (node (lf 15906480269) (lf 738675561106538518) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 14496727060) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8265105207707556298792) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1130531060959739942) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975708) (lf 17181491270) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 1153052359644790852) (lf 11208302727)) (node (lf 99517413531813) (lf 6420169582758764707864) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389140541) (lf 109963377180726) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818524) (lf 8707502788712033533960) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 1044936279962468516) (lf 8264898035527627112476) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1477220814650114056) (lf 738675560435449868) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781927) (lf 78074720927756) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 900827139132686376) (lf 14161207443) (lf 14161207443)) (node (lf 335889) (lf 100066161770526) (lf 335889) (lf 335889)) (node (lf 16040648847) (lf 11141341222) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 6789149499130388987926) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301653) (lf 15033983072) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 1130537659237564472) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293443) (lf 135256305746036) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 1153052357497307172) (lf 1204359)) (node (lf 972878684850667668) (lf 7084261372214724771856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543145) (lf 112161729380396) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 1044943975603830854) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605869320014209028) (lf 3227975) (lf 1108019663248212084) (lf 79791760605869320014209028)) (node (lf 100617059377319) (lf 7527046284777389129752) (lf 100617059377319) (lf 100617059377319)) (node (lf 864796144030826654) (lf 117661166649416) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892547) (lf 14496628744) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 7527091322972686172188) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 891797947900542990) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176133265261412394) (lf 107761669537806) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516071190661) (lf 810743601377476654) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 8264916056523206393896) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443400389) (lf 16846258284) (lf 16443400389) (lf 16443400389)) (node (lf 135805928259798) (lf 107763280150566) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 140751985229862) (lf 4630618117)) (node (lf 120956816408724) (lf 7527046280379342618640) (lf 120956816408724) (lf 120956816408724)) (node (lf 833265998702641304) (lf 8265006131814288850990) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321693) (lf 17181925592) (lf 6510321693) (lf 6510321693))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 7084369463003828371480) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 10402988040) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671497359) (lf 10201096216) (lf 10671497359) (lf 10671497359)) (node (lf 25841409253391) (lf 9298122869240100470812) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285601153092) (lf 1130511268542185492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127639725) (lf 1153029266276384782) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327047) (lf 864791188510081078) (lf 30238650327047) (lf 30238650327047)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 1098999269854576788) (lf 1062939682415673380) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2072827) (lf 14497120324) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1153052358839484472) (lf 1006706695)) (node (lf 352291) (lf 100065222246416) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 8265006135112823734324) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 140754334629998) (lf 6510338079) (lf 6510338079))) (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999369) (lf 6346391615862070296604) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 1071941932593037320) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 1098997065461956616) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 385065) (lf 6715398556030482104350) (lf 385065) (lf 385065)) (node (lf 1663175) (lf 882790749182656534) (lf 1663175) (lf 1663175)) (node (lf 131407344877742) (lf 17181081620) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488007) (lf 1135017070347386952) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 138549740404776) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 1130538757541249062) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249042656) (lf 16376332404) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 1108004268877463622) (lf 13355835527)) (node (lf 125906229469349) (lf 6198817661073102192664) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094009373) (lf 9298167919530025418806) (lf 4094009373) (lf 4094009373)) (node (lf 17248821471) (lf 1152999579059339272) (lf 17248821471) (lf 17248821471))) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 891797947766325260) (lf 119310502125765) (lf 119310502125765)) (node (lf 860263) (lf 108861046964236) (lf 860263) (lf 860263))) (node (node (lf 29138736029715) (lf 11275624488) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 9298023791147809767454) (lf 3691421747) (lf 3691421747)) (node (lf 1679505) (lf 16845832248) (lf 1679505) (lf 1679505)) (node (lf 7852679221) (lf 9076626829067826954262) (lf 7852679221) (lf 7852679221))) (node (node (lf 1261021641035644936) (lf 5829855753602429288464) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 31339772813353) (lf 7084369473998944649260) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564270233) (lf 1130512371275055172) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 7305793449980110340134) (lf 1335435)) (node (lf 237595) (lf 86871082516496) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 138550008840236) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 1071965573368102982) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325703) (lf 3457353) (lf 9003074085033454960744) (lf 92919001325703)) (node (lf 127004935774343) (lf 94568200896536) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953567416) (lf 117661435084876) (lf 12953567416) (lf 12953567416)) (node (lf 1925283) (lf 135249057988616) (lf 1925283) (lf 1925283))) (node (node (lf 25840603750411) (lf 10939924496) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739125901) (lf 7527136358968959959068) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181279307) (lf 1044920335231418382) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 129751902421006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537312389) (lf 963877534318641198) (lf 10537312389) (lf 10537312389)) (node (lf 101716973740181) (lf 7084333443002902364200) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836757) (lf 16846323828) (lf 14832836757) (lf 14832836757)) (node (lf 135805122822326) (lf 129753513033766) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 1153051258119880742) (lf 9463472261)) (node (lf 10551816850382935736334) (lf 6641611572038928285712) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499763) (lf 109962840309806) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 1099005862830047336) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793767399558) (lf 3473761) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 747682759421771784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 972885280778911752) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 878294296783290396) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 6346436652957855711262) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601103884) (lf 1044920335634071572) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307497500845) (lf 1153030365788028942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87421443301523) (lf 12215148598) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 8265006128515753967656) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 828753601303609382) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050675347548) (lf 134153572876356) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1153030369411907652) (lf 1543626759)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 112162266251316) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 76974940848136) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217707533) (lf 3375481) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716168335497) (lf 9297870667660967264284) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503777927) (lf 1107970729612066824) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724123619464) (lf 13087522846) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362444841) (lf 9297942726354516951070) (lf 4362444841) (lf 4362444841)) (node (lf 1958087) (lf 138003206029334) (lf 1958087) (lf 1958087)) (node (lf 893033) (lf 8707908119275567382548) (lf 893033) (lf 893033))) (node (node (lf 6715326495144419672198) (lf 1008918477656555596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 7379481350381815316524) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 891813891691561016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248813248) (lf 135255500439656) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 9003074066341757288518) (lf 7305658333200028598407)) (node (lf 6641602578041397330052) (lf 7084261376612771282968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 7896125303430559924288) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 8707529810309797806088) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112710479126669) (lf 123158389325859) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234443) (lf 9297933718055750565916) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 1130531059214909452) (lf 15638012103) (lf 15638012103)) (node (lf 860201) (lf 135249326424076) (lf 860201) (lf 860201))) (node (node (lf 29139004465157) (lf 878297596391964716) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 13758963857) (lf 16845930564) (lf 13758963857) (lf 13758963857)) (node (lf 16980549875) (lf 1153052356557783062) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261038683667202056) (lf 5829873768000938803216) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 35737953558553) (lf 7527136367765052981292) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 1130531062973005892) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 1153022670682914852) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p35119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25638c8746800302540008096a43f13e4384521d87b60aaa90dc6dd230d48662559218a317462c44452198062130290bc2550db60f0c149521584aa1b74149521386620a42908c3b70b721e72907c8791136466a906c5850bcd482e89188948bcb179442b5209916e21523f2c7e5110d481e37388d5240b1a6c3ab520386660a42900c4ab0d6613022f2c879113613422f1c5e30c3a17928ffc5ed0b4d47f63b386c70d4947ee36c85bb09a547e60498803916e200a8fbc20700da02f21f7c6ed00e213821f6c3ed08a60fba8fac03f02ae46fa8f9c6bb0e1d459e1299166a3d709548f548dd90a2204e46e8812a3e3173c27051ef801e002c0ef51ed801607828f5c6d300ca0a4a468c25502c607bc1dd8293037a214c411c8d1104547a61758519017d479e13a81a30769479633084d70bb9448603e9120a3c7142c35e870883cf3eac0f98f4e83c7079c00b81e2a3c347848f18f8d05963eb28f1c2cf05ae3e128f0ce991d220b3474651df84b6012413f43f7881e0fdc2048ab6a3bb106c20b8aae8e9b059c0d247498e9a1a2c3a451db8d960a1a2ccc5990c5d476638c8756a3af032408551d58ece1e2a8e9c7670d8e1e2a8e8c13d004d0f5e1eb83d108cd473e24883e6a39b1a8c01351cb82ce07828e4c689238f1a2c3ab4239844608e2134c253006a0c5c13442398c9608e28e2c1a10761470e0648148a383198431751bf8192043a3cfc7b70fb51e6e3cd86950f3d437e11290df0c5d46f60c691b0a3770974156c6ef055946e62469130a36f1154252487788a2221443b486991c621a28dac791157146ce32585ab216146c632590b0a35f0c9419582ff0219093e24a824ea35b1e643cb83e50bbd46ae1ee85dea353032408651a78452088c08651a584be0bfc013518780ba461a8d1c3bd05254686246849ea33f0174017918691271ff43f2c7e5112613428cec0190d49466e36e84d1895a134284bd0970f52413a8ccc4ad00d2134a46dc05b00d23b2a136c6b504da1df442388d111b5465e1be8466a32b1e94824519388c20c8a8c8c25d0dd61a928c7c84d0ff9463604888439086462e47587fe90b7237442d51898b2218ba8c3c4ad09a202448c2c89311d21ff28c1c2fd067d460635287b90ed618ba8bfc50f0e1145f636f870aa2f722ec336517988da126a470c8f30f5a1fd63fa88e0a2ef18d43df44bf895612fa8bac8e9112545ce8b98f9d05623e328b9c2c9057a3e0a8b8c25304d145be03680b88b27164c31747bf8f661efa3e0c7b308ea1f028b6c6df0e1145ae12e86eb0d4a006c1555169901621128b3c38f0d5a00e413540cf85fa033c0a441158f0e1f3a088c111001a0452862c4932189459611084870352090a399c7830efe1a92300c4790e661f1229fc8c111862202126c225049914ee29d86010a7d458e2e09161915a20f23e8c64d0fa1030612d80430d920e9c1728284817f030400580be8fd315842ef47e780121fa43f3515f819a151408745d78bae18ba414c8e3105145763568268a28f12d48a3515b8abe3c822d3c5850bc1165e2cb85a70c5d452e1f2914aa2b30e14233515786fa0fa28aac4b304b6014401351538b0a18ba8a8c6470c5d206e475881a8bab155c2ae85d50c5d349e6938d250c5d453e36580510995223e45b888ea29b23ac421514b8ece1e728a4c3f51511451e2e784fd09c1446e0b48466909717343ce47f38fe6212a069c22901a520e688d8838a28b09c4013483f8ac2157c1a247fb907e19bc3fd88c4a26f44dc41c51438d8a1d1a8a0c6ef055544fe12e82aca27b05b40ef513b82ce077a89cc645047144de47d88b8a26b067c0c68026a26706240cc8026a2630bf41a242378c9608da897c6470b5d44b688e866e849f19941128147049d44661119118a257097437882aca253222c405c8dd1015449e1118238911b0604446881d91a22072892c7b70fa1448e4758888a2431bc415548a991f622a288fc82f117521664788858a23b23bc45d511b91f623b2457c8c3115d22b63fa88aca223088c88851198c9e08e288bc88f116e212288ac64d0aa920d63278834a227218c4718830a223194411c510f85fa4382886c77908ea1f0a885c7190e89442643188e311e5441e17e8340a20b1b84384510385fa1cfc1398324a2031a243cc47139fa21ea47d547118e221a2438950ff8ff223da87ec0d50e4243c246ac6e70f311fde3fb88d4a1b311dc86c50fb91de439e23990e6a1f310bc24f50f78856127a87ac105047143ce12f826108cd43c617e8326a1df073c10a50ed8f4a3eaa875c7b70e821f4a864c7b3219143a63d18fd0a1cf1ecc31e87790f854396867849aa1c721f4417c8f1105d43861378322a1bf05bc126486191e2218286ec4b7097218ba48ac917122a009a86dc39d21a9436631e872d0f89435e1be90d585fa119a869c21f0c7a08ba868c17303f1433e477887ca19b064c85850cb86ee0f1a864c63d0f85431e0cd821ca18b08940e3824ca1872104426c8e91099220e3fd8882918f1f944638686a18312343ec50bf82ce009a85ec225049d42ee2c285b091df23c447750b990f642de47d8838a16b035419350b38852127a41ac223021208e23fcc7f9106908de1118195046d42c61118236a15f087c31b846d045d42b611086570906090a339c0b5043919c633985fd0ce1) (ReplayFast.packedGroup 6 0x1f8c40380e8a5e7081c8b752f18ab64702977c06125cd4bb601a831122e14bae01d838f04d54ba603283bb05254b9e062814f23294b963648284a5c70df424883eaa5c31a2414152df833642ea96ec1c302e12e8615e833117414b6e35f828291131acc01d8888a38316148e052d9807a1adc260838f11221fcc13552d7807a1adc92352d580d21b7490152d3a5222102968c58902e1211e423881d03014b3e35b9171222e1302966c6e50d7e4b2e15582a9050a435c14152c98d960a12963c49f258b115419352c3808a143405d52c18d960a0a95fc04304fd4af68a6826a9113222426052bb8cca093295cc1930c9e42c295bc03d09814ad636982c305214ace33387dea5631b74034833322fd4abe19e86eb227d457619e915c8b2b167c2ca514b8dde452a956c425093d4aae24584a0a55319b443888baa47b018c90a833524794a9e1be83aca54b1bbc15452a3860a1a92950c6930e85492e377924a860f032c183529f891e1292894c6af018a00dc18a80e9225212fa94ec48f21b14a6e36f92998d721c2a3e6c6430f994a5e42a8294a52b0ea42d652938c7e16ba948d17522cd233638c88cca51f0a4c90484d2a51b0cc4148528b85c602f23f5c7eb02494a2602292878d7a132a8cac33123294a162478248a50700ec9005281892609227fec3bb241d3fe61bf81709fe73fe47fe82bd1fe51fae40987eaa417482c269527f89961b1c2d8527d80e223aa93dc52701a536c66d78db10c5d49e6332824aa4b71fbc42a5247a246130246ec06106621b4c148412780c20cc414888dd024d48b690491daa453018c8fd517fa2fe459a909c6c3099547f60758026a3f7459c36e833122fd46b632f90bca32b049446e8290a2ff226c42b82909ff30b4c15c8ff8a2bb1bac154510d903a002287ac1e103ca124c86cc665217923ee35c870891e31bc427048eb8dc61382474c6ef235909b6129826c8e271c4c7eb48e3896649e246bc05724b5233e02d9212919b12cc8fe48cb80d248b2464c4ad23f5230e034924691831e8c8ca48b784a64572300c7b30c0104563db8114916b1af48bf422f843e08ba11fc221047d091611082449167193c87a47c78f661f1a133c25304cd09ae129826a8463087c1184233843e08ca116c21f0459130e25584c2848f088412342438442090a120c22104810a5612a8294851b095414644d3895a134a148c25505210a3e12a828e914f1ecc86c48858f6644323e1c7b30f85135625684d48f8b1ecc3e2486d910a21b241bc885106d229646188c090f3230c453482b918620aa3f8c8790fe1201643c88048fdf22dc3f74899916e226240ac8b71029203645b880c9147235c452489f91ae227a431c8e310c521d6478887490e323c443847ed91e21fb2450c8f111451c5e47d87168c2323ec308486591f621921bdc8eb06f5202647588088a4323a429047e391d21f8a38bc8cd0e2d21d646787168d0f232c343487391921a1a308c8b30c2121c645a86108a432284290445190ea114242ec87308a11fb6438845086f721741bd40098fda00223f5c7eb00111f8e3f180088fdf1fbc00447f18fe2002290ac063245147a610891e8a3b701a490a43ef896a0fba8cdc25b23b509a63588268a2cf01a48cd47d18f6e1f42166c2cd22cd451e03d9146a273088c89c4171844e05c23b8c7b90ee10c1e12f83068553097415442a784ba0a9a11ac223046908ee111823a850f096c143428584b60a12140c25b05010a0e12d8282854b0974152471f8f761c7a3e7c7b70f9d1f363db87cc89c312d4270438984c20e2213fc25b04fd092e112824a84a308941284249844a09223e9c7b70fa5432623d90c8899712cc26543e580f20f9292ac6ed24a944ae03e912aa29f12cc8a750eb8c9a43aa93cc54d099549de22d845507d149d60138697055149ce2c285dca4e306fc013526f8a5618ba936c0c50249141628284b50b9a0fba915c6c32455435e24890d690af21e442b526b879a119a8a0c6e70f2d179636885e487cb09741f29140a4d318942f3526784ba0f6c37782a6a43b097490e45a9871606022ccc5a90b31499612a83390521130625584c0852709541495263829a0242156c07904ba0f9415652618da21342890c25d2241497e09f8026a4070954901525d89561aac260512187b2448292dc6d3242549660a98090a43b1bbc90e52578e3618ba926c20b249917668c7808c8ba717642e951f180f647c22cac5950c5d15b62b6862ea4ab12d403d85db09c1234603288d0a4a7191c2d852518a4618ba407c8e9101d493e106924d808202f2437c8fb10de114290fc6e3243d484e12a82bb2425492e3b38796a4931ae404a524787764852922c20d008202e2907c069241e4852921c25d224116de10080bc8b6716cc30a85b6a41f483c42b52418d7645f291fc4d1247b04944098896a3471b84385461f8c4a187c2ee4889911223ac03491a2a4771b7403485e4a4731b9417185112441207e474881ea46f18942ee522b8966012c9155235873e119a04bc255012d48ce3b68798a3e31b8c25a850323e148c634b8699004d48be1e78466a45b12b41e191fb242a48269048898a457154c265521f8d7a487a2e9c5d30c5d48a636a84d0a44f017426852258ed2119a911c7c90fb10aae12e82aaa4431af438751a3912a466a04bc6db2345)) (q (ReplayFast.packedGroup 6 0x12d47008e1b006e1b740348e4b1b6e0c4435b82b122e221044269465a51a15946914e4b9ba212d470d86dd0966380401b868f05060a1c1578e4b1c720ba4669815309ce461a725c2af1ba212d470d80690dba12cc70084e51c96519444c84d0a8cb01a436e8229044a215446e82911a460cb4a30c15b0291392e2598e01096a386c27286f5055e3744034803719a60bcc0a983a70122392c3ff9123240125fe31682270c3608a412e8027096612d4347855512fe34047008e1b006e51846db8283055e0b6c16e8cd31c72054c27594638da2461aa30c4b31c0200dc34786eb04460c444c4894301ba517c71c945d055e0b1c386851719a551762598e010d6e0c4401b84b51c36258c1718cd309ce5172a2fc90b096a386c2598e0109ca0b2445b898512c62124059880319a60174048497f8c3618b4259855528b20c4c4c4945f12fe186c31684b30aaa0c4c4c4945f0dd61cac4c887d32622144c67c545f86261ac434784b509661bac30d80350a6a37d43af8dfd0e5626443e9917d26220abc17184e3198a517602e934ea8b31a3c2599459062a262429a8dad05060b74a2dc75f1bf95166677828305ba25fe3af8cfc92fb089c114897f12fa009aa2bc31319dd51560d58240822b192408a53358de201f499a5453874e0a02a28c0e50461513e14b842705e5513636186c10b59512e23f83c5093621a6434887ea893097c12e833ea88f18dc9cc5445a222011ca12544383a6076401354418b0a17ac2d7478586060d123c0c7810f0a1a92a1fc4930cc6076c126543d8caa3222a1dc493038e0922a1cc6630392092aa1bc66303920932a1ac49303ae0922a19c637285550c631b942b285f447c3375137a26e19c2082c105047550b63fd8244a4d319849348570a85711dc06d8230a853195c5bc54278ca24492a12c6512161508e14b82ec9ff73aa480982c31ff5508607f941ca83f1b2414343478ca243321a1c34708aa0d0aa0ec1950469506e05782f48c0318cc8968600a8330a5c1f65417852e505693b8340a82703fc888541181fe08ea123c377048d4fee32193faa81f12341a0540d8dde0a9aa05c635110950262c68170a80f123487c540580ea0a9247dc6e511f5500e29580d2a803064c11a53ff8d8a0a0a9d3c173274d4ff624690f6a7f71f5489252058d2a48129fcc6390f894fde14c82a1086d4fd63b6934ca7e710fc1e251098d8a0a021ccd10907314e0e31f9382a7e3457c2ca53ef852e0d023e0c7790f814fb614093eb8d921b143e953e981fe44629f3c6490f9d4f9631c8600a7c71c843e9412d8a5604b29f0c2a1239d4ab624592aca7bf0bf49eec139067d4f6e3bc93c6a7b3108c24f53d78cd2229447253b586ee0fec9da53b781fa08d40c28191013202bc8d293b6a7a303e49e853d584de0eb29e9c6e50e114f460768026825b04b406953cf84de0bb29e6c37d07614f2e32187ce90f321e429b53c98c8a44e4858804701e2061401353c786ee4ed623a93b4848f121c32c81bb0f22091c1e393c590d220f29e1c6c709954f0637582a6a77f01d41a253bd854204c419f48e79106239a9ddc64526e94ede07e8235064e0c8c0c893b6a7730c9c19193b78d8a0a129dac39b10c623cc3e153b3885e027c10d53b184de4eb49d7c7c906494eb613783aea75716142ef53a981fa44429d3c77307614e9607e8234a747066c1d853a180ea009a9b3c68d26cd4e7e32e867ea73b0404193539b8cbe43129c3c495270d4e660bd822ea72f116c1925395893e4e4e22a8324a7230684858538f875e453c2d6538d891a12929c5c64521614e260d783c6a707196c9c1537ba6f614e29c3c13523594e1621784a6a70717a433f5381826a0d129bfc6e5054d4df629e937b914620ca43cc87911ed4de63648280a6ef23cc3fa87b0a6eb03f489353738d864dc6191936f86021d0a9b6c5b126d716b49b4c04f24254d9e34d8742a6cb122c20e849ea6c7013413f5361834e1e341f5535f852e0cfa9aec6bf05013dc6245842509453a1e7b88e8700d2019c7424e879ee23acc0328e869ee3016402d805d1ee14d6e35b92eca6b3010c1415357858a4bb293ec50724f94d5602b815101194d4e0f992eb1086000285fc073217d4d4636e8290a69f4bb40a9918ca69b05a41c4534b805e054c8c6932aa693054c00053478d7e1c2a947c5b9076e4a3a9a2c6cb0a12238a8aec07522b94d0e3fe884d11ad4d060248282a67f0e3c1335317809a4c5a95bc6b7256d4cf633190bca677002c142533989c61c2299bc76907114cd6365805125954cce15490d705554cc603c83d905554cbe02686c907560a12996c151230d4cae35692eca653122c87b53278056461a992c0310125498e015805724c5448616c9120a647155c2e4c5c90b8e18ba423c84704d54c8627a88e2a63f1af428588e2a59b014496648e38096238a98ec031230d4c6e35a92eca59b0b7496653198d7a4bf22b6c5690ad9480e36b9202a62f0b9c35f9315874a0a12989c6d7119d4c361c8930ca6231aec384530f8d6e12fa986c6b504d51496292871ea6170df41f553099126024a983c16704994c1636b8290a6070604429c81d10a51c3e35e850f0e1d4c0628987108a071b8c281870ea48f491c3ff52ff8dca1c3a97ec4f909954bee37882a8a5f3015c90a9185011d4bde03780bca5eb) (q (ReplayFast.packedGroup 6 0x4abe3ae8cb705aa00ac0a992af0abe3662957d46305aa1bd431686230c3618a46d8934b0eba016c02b80591c3e371c68b8d5b22ba4abc1ec82f4a8e3054c675546f80562422a36c15102a6339a91ec0c5029e48f291fc063247d4cae164932aa8d7157c6fa54618a960252a2fc05d09a5517638c9190a8b712cc25a851aa52b16bc11382230c3618a494a81a4a8b31b0c9205457844e08942e781e08fcb00dc3f284c0a39b089c11486a123994b6e36185092483152c26552318f9216b2910c227045248c2894c5730e19391e35c8e398a261c22287c6bd0a1e4bfa6e8c8430119242616a9462800b00146ca48b580b207b40464005921222d400286290c36305602280410b5d001600288b51995250e062814f01d122d623083271212250c0028cb7116a01146bd861b0c5a01142aa8041062a14d460a85350c3618b42aa85150abe302469c84e51a7e1b7c9888e46982b14542af8c09182a34066c084e51b1d305602280411c8e1b7c8f9822315f60104021845d01520bac54b83ad02f62fba45accaf008a01043af8cfd116a391a4a2c61b0c5216ba45ac6df0a2e4c42002cceb1286242400288b5128a1d7c2b28d1e928b01742568153062a00a4062875f128a37f4028804f1b6a34fc12982c704d2210442288490fc6202c40180e702ea02324a2c15309ce38e245ac55f0ebe385a002cc15058e1ac497688491006250c48480290abe00149a7926300ba159468b4005800a0b1c35892ed1082213436f831508c20c9c4a284e7116a478c6fc48b58dbe340445a8e089a03017416386df1a024c0417088b51b861b7494685651a29340630d87d304c618b422e83af1a020e446e88bef116a1552680c8b51bb5251616386b125da212444780291c2622d44a28df4800b0b1c35892ed108a202c36f8153062a00a435d8d0101d2001499c934e9a0300a46808d238dbe478a680c5350d761ac436f8709058e138c27f934f00ba37d260ac9430dbe2424113861b0c5208a46808d23182a455402686bf0e12144c2d74e478c3618a42da4dd18e562fca60ac31500521184193861b1b52016c72387d31b76374436f80810c5a186c60a91e30aa9305660a91e30ef2014c0d18bee9c8f0abc0a986bb1ba21b7c8f187091b5a138c35784bf231602426e8c6df1c8d348e6808153062a02044a18461064e348c7258a2124821b7c316861b0fa62e643958b930aaa15fc9104d23a252250a680c943121211841938dd11a02348c894c6bf22f9348e36f82a9065a0b441f98153062a117469188012482216c1d78373081a2e2a680cdd112861b7c0a98315121200a416e85651a1a031468087ff101203a4723c53523c636b2680c05705a200a40488d0126a937466e882dd05c236aa6e8c9430dbe4d1c6e84e398a6a44a26e8d3011b6536de0218d6a9a630f648f74d2382a600a431686230c3618a4691809100ba01646d88d4f23e236ca691c153005218b4311861b0c5234049aa808d1a1a01742b08db09a0307cc0f88d311b66353c02791f11b5a139c6d74cd38cae50b24cec229044a51824c3c1750fdd251629a84c292871d6c6cc4941911e130a484c461064e089c11489091282096c8aa9467004e250c4a2831525b5251630d862d0aaa118411184571a02391c4c383411ba20ccc4ce80e51289261e16e875d1c71250e6ca8461064e186c3168229044e25048aa855504b6009c131890908ae51641a0945b28ad25064848461064e089c22b8229128247ec4c38d23068a0d0412e802712864b6c25985351af5250e8fd8223128634046db80dd01c6242ca2f8e3902b651741638cd29a4747ec1138229044a25f4a2b945b1c8e36dc1998335006a3744691825d0292009c0a5869728be0aa471c82af28b9516e4be89870a6a516c31682270c4608a4700825d004e12d42b8545b844e08a411281490af651ac01386910996516aa35c4b328b71d6c70254579a024b6e3ad8d02a3f747eca2b8d009283242423083270c5a089c22b861b04521554259802704ba0d044bf8e0112fa47ec4a08d00a3f70c4418a8db69c03380419a83311ba5380631686230c3618a468783331a4d25fe11482250aee0522484c461064e18b411384570c3608a44bf8e010aca0cfc96d890904b64554a3380270aaa12d4a2d8cf119ce33cc67b806123f613942738cfd05d232baa2dc31528b625f2484c45708c20c9c4bf8565067e380431682270c3608a44a08315121225f401384b30aaa516e4c385351b860cc468a494199e2339c6778331062625f2484c45708c20c9c4bf8565067e380418a897d28d625042bb835d12112506111831512821a444c3853501ba24242bd84cb28b551ae18a897d0d321a441ae890928d315ec38452db92fe4b6c18a835712f9519e113822928cd4b6e1578cf105620af467792db19f9519e141825b0d1e009aa32c4830935261e1138229130e26240134e4b9c960ac41638cbe9c9736a415d8cba9c37386c16482bd1b51386e6da82b11b993806230832712fe089c1148dd11c96009c12d8db705625194700855f1c361b74680825b1b6e0c444b08223128200d43489467130e132c06e84e31212461c0598cd2a8cf340412d8db7062215dc2b28909029e348aa32cdd104b636dc1588d0126b6210442694650abe386aa32c6dd00d25192725c461064e25fc6e88d010966) (ReplayFast.packedGroup 6 0x89c49e80270d3a00143a38ceb0452089c49e8027096a001440f8907120a0abc31684610c46115c19182db05ca258c49f8df51b861b440349475120e370c2b292e71a29258e25a8dcd1c2e1b7403489630aca4b9c68f4963896a18b4230862308ae51d249fc4b508c2115c49f8341133a38044cd84e528dd24fe25a846108ae159419f893f09ca371c68b86d325dd25860309194927f115c4cd835b093e271249ec00508c2096c34f921a920f1b0c022850d24812416a3b881f08c2115c483825b04ba0c8c70d8961120a0c4449e899d0aca0d0249ec25d19e2115ca248ce706622592482c223127a096c67780e501b625c42bb8904920f24fc230881f120e010c191947d28ee36dc6758d7b0622362428a8b911a02157c6b2493f903e241c021947d059235aa483d47d103e089c1148027120e0b4c16482bd12c602dc347893e92c751f41148227004e241c169868f103e001423089630a2a52041918d730c3618a406085ac92c70af416482d3017a24fe9108d6b1ade35cc14284210555241e34784b528ee207c002893f050a258c483896912de51fe6808d7a92d31a74347861b0c5214542bf8743246236924b1c81f08ae052c05b837112d124fe111893f096a51f4230832312c633cc6d884e512de51fc67554818d3a1a3c2bf8746a8ff039406d89730afe241aa3ecd8f28ef207c002862d08c2188c22b86b90a2e1c3436f86e50dc651d61a0899d0ae1445e88b84bea8cf010ca33535799fa0c446da4cf3a6ae33caa38cd6b058a35ca6d8c62d0c46186c3148cf7062236c2a35cd1f06623732a29cda9066234329aeca2d014e2e229abc3111b59489e2308457045208940a4856f068125a687b896892c7089c114896112c6009a90dc3230e8d45566e8933e9c1f0aec90d4de5885a0bb266fc6b922d9331e170929a995f02448c792028bb3016c2ec92029867057c511497f844e088c02683a5041e0692486c2d11bc9207e40f8d8f28d60014230822708ae08a435c890d0646096c4bf8caf19ae30cc7078cc70e1609c416e8027197e0d041999339247a266c66f8cb0986708a41139155244209c40269301128925fe4bf946b0c5a188c61986e30ae130ce4bf846128d6243419180050d72383c619512999e2374c6e3923d1a1d383e12d8227045212d427f802704e21c324bfc461121a0c8c00286b912fe138c38882711b5748843844d05805600c4679497f8ac208a41138461121a0c8c8aa80050d7251ac6bd8d8119d600c402e815312fe226c402809105760b446b78d730dca44a24bfcd990ac2360436a9226921b51ac002890d0ae61ae4230845712fe4f4c1a04cdb9af6139c6c04ccb88ae127a4bfd46b000a24342b986b912fe30cc3718708986718b4311857097bf2f7c1ad835114652f7e5168367148525065ef836718652436002861b121a25043148ccb0a2616b2486c229044e001435c87470d3a1a7c01380290d261d244a0890d28d6118422b87c91996138c28984ff19b6337c1a09477225236ac9ab94711a0a383a9abccef1b7236bc0a991698daa461a707c09100ba384a682cd050ffe4534a3a8e0e9b570b1c1688daaa2530b843854cdf845208942bd814899b7332c27f862328d618b42b84ccb800a330e35c87470d261c224a0c6b90a961d1c34991e2921b51ac66b8caf000a1ae4230822708ae08a448687450e921a7434f8693004e25046658cbf06821b5c4bf8cb1018a053c0309195055e0ae472594531985332ea3580050d7232bc48687490e8a1a4c11482270d3e1a7401389410ae61c341148227000a1ae43a2869f0d3a009c34d82dd00a6068c3c54cc5a2d203a24a0ccc5199614bc4a082e1225125064a082dd26b925066618cdb0d6600dc65d935712822122665ccc519b61acc66b846108ae186c3148cbf068225fc658806112fa32fc65d8e4b25da430c901490d998a335c35c846108ae186c3148ccb28ee0d0448682e728a64c5c2da490d8d7251dc65f83331986338c3e48cdb121a1b843d28cde921b096c30d8629121a25f602685b4921b1ae41138229004e25f434e83690e8e24342bf8708a6bb11749ae9467009a0ec2a3bc6e5228d332e66b94771c8e332aa3bccbb0d9a1b943718cbf1c96331c199806926b651b68618290a8d70014a35947728d951ee70984e71bf151e6017802b19dd51de35c80950dbe15cc3845475858e4d6aa36c81f1b1d51ae40f946b1b1d515e230845728ad51ae36f80050e32118419186c508ae1c2c16e94578aca4abe19f8756a28f0b74385481f800a11841138229103e3594716915506465182716c55f1c5a13ac274946a9c5b331c2728cc49acb1d746cc49098eba381240fccb705aa4abc484802b02a651b440f946328dd207ea368cb7255e2424114822704b612d4013804d02a60b5423084570ac220fca2b87fd109a207c71684fd0eba349402b88d71ba61bc447891470b7234946a18d6511ae058c0f68dd3037a0edc89f4e2d8eba38b2684c05700b2346c8a38d08a8af00ac9a49263012207ac68d805928ae3422a37c75d1c3d51b665b92af121200ac114822722aa0b54a36946b0d5615942af8d17248e498aa36ccb7255e24240a9946e921308a4113915519e61d74681803112114abe65b875d255e33bc681802f1213157c67b946d121151ce67994618d865182a36c56528d9)))) (q (q (ReplayFast.packedGroup 6 0x45340d88d351b5a1ab41358747072a1b0470441b1a2464972091c09d28c501fe002807f00ea048c4b8809d000a01fc03a81231b2a06c44cd87e7101e00ac3ae8d02901f001402a881f013a02443fe884d256a0ccc04e86d3103e461c70f47e7800a015440f8cfd1b9a38f40158cae8247159403fc1b1000a015440f809d1b2a048c03f8e171a2e33dc06287e724c61ff4426880f11ba371c092832d066a387c6ca86c5000a006c38c920523211f9e27184eb0d0a37d203fc00500aa207c04e807f09d21b4499386d109d202746738893112d01fe00280550016207c04e8d9519fa347c015897f01221ff4426807f1ac201e46e6845d8dba233a03fcd951a3e33f4002800b12fe48f471e881f036202040d3807f0dd6117419691d888bb3654005897f00aa027401580910ffa203c93641238362001402a881f013a36542308457044a464ca3c8c3301221ffc3fe914d22ea2324256845d065a0cfc150834500f20a640918db519fa347c6b08253269e0c4406287e70d022cfc0d984d2824712b440f800500aa0274a3c80910ffa203c8ba91930da2134c4668d0d19de353c0628123036606ec4b387e2919b207c0028055013a1b446ca934b263a51ca464ce171b6222dc6d7445d88ba207c04e94791b2a06c46199463000a0204178829f00f2207c02a809d28f236540d88c3301221ff48ba87ff229a00646da8cfd1a3e35849ad934f247a23246fe86b51c7a39044668e3e9867464c002800b12fe385c2758df528c251ba4bfc4e909ce38a496d8dfc91af343490a8db888bb020440f809d1866464c40f808102be0d4451041b18102001403e81b105e2115c03b8461067e0154005809d1b2a157c486845d1b9a36a467888d71b85243627a945888bb001402a845d1c7a36e46818e0511af13ac9a5445da8f2464c0028055103e480c42a88030122243419c8b8919e613ac9ab41b1800a01dc03e807b00aa207c040845d05e6157c04e81b111ae34943ae8d1e91af225c3fe884d12e2235c9898e3c92e337343ae8dd2927b13d434241b1813a365427186851a0a24340d884eb12e2370c6ab897f11ae34d442a8803116906c64868d0519fa35846e6946b018a06c2486cd1f09d634520d8c1b11c521ff44bf88b51a7d225e9318cea8ee344b43e246858a96453a22ec00500ee01f404e845d0abe380222ec457000a01dc230807d067e207c0408c32813b3654157809d239a25048ca8d73000a01f4047c2af013a47348ca8d73000a250403a91cd0c5a188c2b88719013a0abc22e862912821bac486933105aa0b1c70b8d1f1ac236d4256805d02a21b146b9800519fa006c005802b018a46441428283074a0e9c1848d3f0ee207b40b19267065a0494408881310121f9c44b880112861a146fc808f0a5e37f4271914e921b0b54486409d855e4c0497d86e525ce0abc35c8d73000a002c142809d196e24f41d393170c52186c2d8493d857624f297dc2af253135ce0248d72a5cf027472582af0dca4a62920c46108ae499c9df921ca39b027465b51959ad60b3c6c7518f839e085a6b9c6c506420a0a04ecd731ade01bc04e82af000a463ca384d73813a0ae46b949458a9e469a0abc1570009027604e82110416241c4a2518f8642519a04ec09d231b002c01f8004927f089c114893e813b46340ae8005013a01bc157871112d1463648382af0c3618a405f85152529211e35a8395108d140e1738502a22f0aec19881f107764d548c7828ca21b430c8b84e1b809615348d34e1388c2088c114810d022201241924df989ce13426dfc2230452042c2bb81129b6f0574680c03f01752e76113822904ba01f40134b918d6e00f48c691708d070e942d841b184aa203c4268291051a048c34181b10fc5271631e847b0f89267685c849a933700140058d8f09d613a46fa92db1c2525c62758df892df01f497d49699b1e0af46b7494185760b546e6493d85a236fa48ac3e705720eec5ce4905a21a060240fc00519d6053c0a98d0b00d632da002c81f000a14546c44005800a207c483890508c2115c49e8941064609cc138826f0e72096c17482e52442473435284b512d2127ca3f8227045224544d389c51ae602bc205892c92d3001440f8907120a11844a0832304e24884139825b239a24f439c86a5096a0b941748457093e51fc1b889c49283001440f8907120a089c22b822912d2096c362804305b60ba41438027096a2504859947f138a0d944c24941896a241c1138229128251fc48a494188c2115c0ad8d0b067e42cca3f8d6f066225024b4c005103e241c6bd881f000a241c48282af127a33ac4b7852f08c2115c01b8d6b06224d6c422880b128625a24b7c52f1ad635ec01e86b7222e4d6a4b4cd0b133a15942b0834105c634024b1c49f17bd24f60028461103e24f4021832312c602544838905055e115c6758d9912de0d04171896892df010c6b58311133a342c0a7833526b925a66b28d8e92c7001436086b90d161a24230881f127a010c1918907120a029c30d87490b021f3c3ea8ceb014e010402182af08c2115c4b1883f12de25a4a2b496f8082010c157846108ae0d044b4c2df1b1e35ac6c08d2f1af635cc27292d892c726745ef814f1a1524f61138229127a24fe3478691004d24f6002881f120e24142308227045224f4013869d127e0ba490d493f8452) (ReplayFast.packedGroup 6 0x449ca22810e9a6b42c489380c92269349e0cf823a9a4b11ec31e882f11de08bc9d390c89a3f066c3c383b09a370a5c8e74cc78c76331a68ac495028e0942688c0fd2801343e32b81bb0b8242b42ff87fa9a1b088c07e90d70c3208ea685c1a9215933ee32a86370cd933e667d8cf90c5d34260ed92809a0f458c1214905818a00cc4824d058cb206ac1214d038cca33f609b90bc99ef12449af4cf3838e124c1f34cf188b633be137832499d30d041a280c92741339e9cb83ae99bf18f411847d18e821f42663c0dd046130ce319866e8aa3012419082868a8f151c2a8862e87971b04a2e43c9879611141e44ba182d24cda5c8c05b256929162808db68a0f49f433085072512191c2c2925092ff1af427c92fd00fa23ac4b8c6470a4647024b3c06d02ce08040f24123844e08a409149638b9a1e6a4a2c7c911af19f43eb4897872a09aa407c54b0e851b5621782ec82af01ac0ab40019b121b540008071231a00144078d948d0306a46a5407f817202ec10882ee8003000465b918d11ae225c03f8d9508c2115c483880f0d020014037806b067e25140358d0a928b01bca3f8d6f17420cc404d8a4491af01fc6c748cd80d230ca44bc5150da901fe000807f0a3232da03fcd950d724f4c6ca8cdf013a118422b834100fe1b540358e01112e233446b809b0e21235e40f8461145a288c1748322919b207c22b83090e22026c1758962912f365403f800b0daa203e0ae89448dab000465b4095807a1adc8b8407f9b2a25fc6ca86b91b5500066ca809500fe225c000833d19b51a060a58945103d01fe6ca80010d721a04371807e8d03360436a8681005600b46748d050b4633e236ac681005e35ac6ca80950d0200c411182290642203c089468180ba0254000809d1b2a088c11486d50d020cf42a7894502b2044c0a58309064202443fe917511ae2e4468a92151c091a0636a8d9500021ae438c86810a9e1d0a340c0950daa3654466805d013a052c04887ff229a36548c386811b7e0c2419091711ad523361118229021a1d0408547e78036467236acd950002001446686d50e321b7c3f3807528ad1f9e36f871908c2115c95787e72535224e2b987428fcf0b748c9857324911b5602e809d103e02443fe9175109a365400086b90fce224c37291870d021b54681934f228e235a466cd950002337c02e809d103e02443fe884d0d721f9c9e98893899a44a470093508fcf017440f80910ffa213400280751b32480c6b7433d8a16516204ac00b000a0124023804b0052000404e8d9508c2115c44b89710dca025419e87e7068a0aa4170889300ba331c46681f319ce024c4b387fd22ea235a673ce051a2a054497c48cd8016001402380291a8623348b44cc79bd63444657c6d52659259e48481f323f22122449cdf51a7236bc68b8ddf0d6e05449a947e78446002c002804b112e36540008971067a05642a7811106120124014809d1ad64b3c6bd433d8dca002c002804b1c8e51ea04ac00112e21b9444b800b000a012c6ca8e4728f6365400089710dca002c00291d9067a225c35c8e470a9e025407c87e70612331c0248047009600a404e8cef0ffe45344498d351b5a4cfc6ed48939b2a00044b886e5001600148ec833d112e004c35c854f012a03e43f383090e9e01240258029013a224c0a88966912702744498b911b5d224e04e8d950122461c3ff86810db2448c8a69171112636b24b8ccaf112e3654000809d19ce002c002804b1b86371c27380291ba625c436a932d1a1d32be44b800b000a012c000809d1b2a0a2402d8caf28f6339c4b88e0119de1ff4426920305221b7470f4cef805202440a88d1a99cf1c6436f9456995f0a2444b8d9512fe0002619c6dd22fd25fe005862d0c46391c36f857112e3118422b8341000a08a411281590291225e00086e3112e3652484c6b725d5232637188978d7201fe27f8708800302046ca807f0002138c9158d8f09d638b4484412384b6012401340019b1e01fc0408d95000212d444b8029006200bc0168b9d1866048a44bc0010abe01fc0008897096a23245ce804b1211232603f8001112e232404e8d951866370c4bf805b1a2a05444b8809098671b0c99049719c0225c2464cd950a9e0274005805500fa01dc8d3814b121a02446e193431a29225e000807f013a365411182291192225c005805500ee153c2af89450226052c184832101222e44a298970912f00042af88c9000201fc04e897f1c02225c02b89711337054404849718ffa213495a897092ff056491348c9800223242af8151112d259e9678d0c919b054468348c9813a000435592470de2024402b8d090ade225e3ae862d0c46186c31485611a4d224e9008db91b7a36ec38c87670d824642091cdad1a6a1b146b98321050e0e94179400180fe35940008029006200bc091480f8aa635ea091cd95044608a42a78113064236b496d8db280033654000812302962512091c001024602746ca82230452153c4a281590226345c184832100ae36bc0488843116d00066ca8719101e153c000480f8092002c04e830901f2203c8a688b71ad5203e3f3889524c236023f3c229044a017402d80571b8e345c19e814880030124023804b013a088c112811102961f9c3ff80910002017402d805903d637d469c8daf1b8e356c35593531a62377a3f3c09d1b2a)) (q (ReplayFast.packedGroup 6 0x543618180f324f5241623d90d3120a337aa85c829107954265ea8361183944be2f58585098a44baa83c3032805541612f825d0681540e29491c0aa030eb4a758282a9ff1b143a254fd85360d0aa7dc7530eaa1a92a7cc5850bd6191c26285aca6a31fb49a841d783ae074401354f7a93e01e419f519b8f72466aa4fd49f068953d637582aaa2a7191c8a954f39d323a3c15b8e8ca98f531c6d453898f224e22a78c5850b6a16c42f5922aa9df163431754518cca4374a2851c58f0e4712a76c83d13c320a40fc481791de205a4efc9df13c2009a9a0d4eb26820eb2a75c3ad0d920ec2716c37d1c5953a60b99424a9cf0bbc17a806f227d53961ae8c4aa9c71b1488554e180e6077aa6fc41b010a07faa6ec66304a1536e30585c0a99f312c1a794cea9b3123c85e54d7883607f2a6ac6ed0f31534e2428c78a18b199486254d18dde1e6297dd2fb1bf9533e86a8c1ca997123c87b54c98c4e18642d7548ba9163a447ca82c31f59531e1d49424a1ab4354a5cd3972971438e871849a9a0f196468354b7a386002c8d454a9838a49e2a4fc75505560cfa0e5c1cb27c145ae1d5832104754356a5c90d50852127c214845308aa4ec425350d597aa52e4a65949f091a0bf4a6687370e7a1c8420e87b7013a43541ce8381295245f48b59172a95352e4a65949f091a0bf4a668721013a1edc86d841d0856052c1a091b9299201d4a5494c7296d53363db914b064a186c1d387d2873b0e7418e54cba342527aa64c2fd0dca53248ec548184f25202a64d17d253609ec19254c7810a2b4aa62d33f0ead522637094890f3152f606e822ca9730dc4a5c94bd091a3232a61c47b198d52f61b894bd191953060a19278a97f11ec86954bda97610a4a4f54bb8fae129aa5cd4b51c2d52de65c8e9921aa0b241ce8e8ca96b1f5c25254b39d760af476f54b186fa0f9aa57c08703f9487623d921c863b0c7423354ad849a01cc85e54ab833a040c11a54a9807e02da41cc8390f7d529e30986170ae1527ea4f8c4aa94b148c2b854a380da077aa50c0cf23860c9aa4fc35517a9527622d8322a9371f6c7ed5499807e02e2a4bc6ef00ea0aa2a4ac06b292202daa49c6e10f3152460068148a91f145c388548da3de01b405b4f83a91a0b2c15f8f82a91b3a3c1598e8ca917522c16082bf1d31522e7ce82d71d1d5226346870aa90f0e8423354838a3a14f2251c7d7094533ce0e3948319e552160b98218a743199412693a12179520e1f586ef055201d41245051a0a23df40f88edaa68711ec9a15481807e0c8a673c27b19cd51f61a2833f0dd651ee03782aaa8f30bd4177806f237538163278e04a8ef125486a547582060c8aa39c1a9078d51c60d3824ca8df021c0ff51298c9644a2a36d267278244ac152940528d701e49345467a81a44ac15280790bc5518e23f83ff0935487686990c902e64872a30c37f02ce0eb2a2cc45b0765515623787c2a8a71e7c6d35451828642f29fcc6490fa54efe3ef8fb2a76f114c68f53a784de0caa8c7c421231d4e860df81428e3f0c1438f539988420df468f53978fbe04529aec64926b94e463c390eaa6bf11b4663535d8f0e1f4a9abc06528d94d4e30a86250aa94d4641d823ea69f0984928534ba1fe337a9a1c8ef105e18f46928cdf0f8a116c06a9336a67f1eec1808466a4e3071493852478212491a99bc721064d47460df92d08287050c8e85327843a085c03680baa63b18f43e253138912091292fc14524bd4c3e113837f21a94bf631e847b25f608ba93ec14124f9390608e84891c814bee87f90c8a5f31dcc3d652eb838e2e82973d0b904894b3e240848316b94b060cd83b4a56b510c12652af8e320c92951c1af03f14a3606a8cdea513116c1d7527d8276009a936c187004d263612690df03c9262e4c5898d0d49498e3968c12965f18e431e8b2ea4bb0684325823b06420ed238fc5290e3d49461bf8026a48f193c11d52279ae60eca90ec773076548560cd9168a3b30d048ec8344a39b42c48e69126a40343cc9518466a3f301d490e51d980ea0aaa8e6c047021d467689390b1008e46fa8cdc38108cd1e7634686890f390ca619483b28ed71dac35251958e563fa28c9c64f0a9e449a8bfc06f0549436e17e800121b60c8a8b4c4c50bee16ca8b1cda521ad452e1929147873a119a894c1a1047534d63258d34a22f161c2d6509786021492826c1730ee616ca720c659048938fe08483269c7b06a411f4e2d8926119a70bc371191938260dd8659048538160d081090475380639593f89bfb18f4a154df9914e18f487f942a8653116c1944df584de0bd26f5c2fd0649377e163934e9bb734449db45d9857617626e9c05b222d3736164934a92ff2e744bf48978d6a225a6e1c65928a922d601688b49b7b11cc9cc4dbb80724cfa3dac06125191c5e3da871690eb1ed443a437b84b20dea290c4af0a41356e23b8d5a99bf11ec66f4a4580e229126dcc03d261d36d603493509b67192c9c84db18ba2452a46ec2bd11b936b624791ac9a2b425c3d187a7209922ce11188b29743199468a45518d8a15421d1c3a317412e7625a8b9c9b5701449604da98ca21f3a6ccc511251123c603e88f09ad701448cd4d65891e50da6b0c29b220d356e31d94509aaf18ec24d90e328a1353e31b8d4388e619b488f94469a7f453c91583229a73) (q (ReplayFast.packedGroup 6 0x47ee8fd8a20abdf11ec6024e2d844a38b26abc4771aad41c625c86a10d2e1e642f3506188da08c282dd05b20c2139c83855dd84be0c92aedc4e51d89416e27484eb20b52836aed8a0d06d657ba506d5dd141958463908000ac1f356cb06c82f117619c2a58c1cf296134e63289111019234e2b05cb27190a037452e56099eea413c1e19018ac0f1e447bd56058fea1ebab01c7810fa55806af49464abff4eacafec2ad0bb957ee24495e4ab2710b40cd9592a5bb162496e55eb84b657aaafcd14f076957de06e8ad6abeb549c08940fb81f6009a9acc6c526b14b761bf92dc8ff7195c3fd8240abe701142654a499482382452455eda29e57b2af8d52702192cc631a86370c662cc2af7ca0f06be576aaf6c5af075616b2006c00d001605222c9c59d0b2557ae12e82ecabaf20bc6ad526d808249b405e4b43abae105c2008b429cbf05440a78e5eabd311b4235846f15fd579e03880430175579632b87fb04852b6e06f80db15b54b9e24192e6abc72fdc5299431162957861bf818702e1577e0398075296157761b28b3eabab448c90c55cf8c6a5152ae3c5852382155c2ef4a239446571a928d0f324a2119a7d0c33506623e82ae3d5cf2b8e57545c755cf97ba2e7c1b08a42a0670cd419890329447573c5114de584de3792aedcb45169e0d8450b55d98912334aaebcb45080a2d9a304c87b0c0e182443755d586960d3c51355d38cae120ca1655d18c4a15c2ae4c8a50ce1288eae48a2d06be288aae7c36506b20dac5c455cd88d611bc51d45bd8caa16f2ae5c40714a557261a683531441571e1aa834b1465571609b9438ab87122411095c2ab2f124c681555989062e1298ec4891a09498e9318bd4847f08fc5ea938d24c70d5c62551c789161292869c2a30eaa0d0a42fd17d0dbe471a1e2c47b105e23bc66f931d01aa563a19bc1ab29da341211fcc67094e0fcc211842f2b8a33f45c28c7906ee08fc59d822327d2129422c83370ca236a4a1393a92b2e32a4a9193c4866f498c17bc64b26e908fe63c83772b3a088456981a908e6434c42f90b710ca459411f83c50c0e21bc17b833718961234aac4cfd8cca123c67e55c5ab2a29a242fc82d10be11cc0bd8dbd073618c43b987ceab8742dc432886f047e0cdc1e253dd852e4f72accc7732b310f3623383cd067d442e35c910aab831b243c555bf884610a41c455b9ab2256e4352549180d6524405c55bd80f244faaddc01729c151d613894749577040c0c8823482db0f8c0b64ab395762aca00bc01d002e05223b5d0dd0ed618baadcc7e7004205220b6c16d2b6d09d6216827501520bb2adbc76d07114f1624393c4ab6b05141a155798e4255e2ad9c2a522fe01e410955538382554aad8c66528e14ad633192b4ab5f06a4aac550b83ea542c11f55ad8e223f82693c64b0206349aad5c079227956a624792baab2f1b04acb559586e256520edc1db1741569e23787c4ab4b162c31755a38c964702ad0d519293152a60a194a9004d46063769180ab3f1e343d6559d890e31e2a39c37707f251caacdc51524891f1e23a87c6a9cf1a2436294e6ab3305cc1cd5597a38225c42948746aa431984a905595ab2a32320cac195248d56569c694e4a4c71d247f48ca1a4c632843978c1aa4c71cac93150df8cca088c879864f1166148c86f9450aae31614ab84869aa7221a41e4558d84e25632ac9c5f70ce543ee23990faab23007c00c8148878f0fe41e3558f8e420caaa98c47302f654c46de553788f654daac6c10706451dbe3b7858d0711562e1fa9538ab131d04a9590eaab0f0e141f45585852e560e24891068a03140405c544b86ee512aac0c63d2ad9512e1fa944aaaff1ee41c38466aafb0074007810caaf7007408655798c924492abbc7d7271955d617e814719ed55ce24593d8aae317b42d8556f88ea3802ab6c40b21c636f2ab5c25b04ba0bbaab4c03f0219559e3448756aa97123c87c50d395a605ec86951138c7a54b2869c473195a552c88990d2a4b712b492d556588fe31e2ab1c1ab03f12aee20684131575558624693d88ef71d9c3cc47778eee1dec343555f8dc61a92559cc5708322aca92dc06924b636d2aaecda71b4a25c2aadd55719ed55662438865216e0f1411f8289022e0cfaaabc45b1a3527864f08830a1f743ec43e9555881a126aa9dc47b2a75554e1c18d1aaaa316242c38388aa9f108c253554d82f205fc3f8554b98f22b4c1bb877902f60e6aaa1c6c52a855526150833e87bf0f7c19f55478706119aaa2c6bf0509550e0218284aa831aec38586950f1554fe35f832aaa7b073c33091feaa5b54b4873553b905e23bc8698393219154e623f849aa1fb11ec31e882f11de43f2a9bd4c321fe3802704c4871c114bee3bc92faaa6b1a243c550fd99be43f43e25533905e08ba964c051259154c64188863072d4f160dd8659078e4f14121552f891a1282a96c8f70ff236f2a95c327064a4b9602492e4aa5314042ef55278092011c1d6552598f2548e3c88ca8aa4315c426b8580aa3f1c6c2b8551d80261e04a8dc3b1009a0ebaa8cc0150016043aa84c79b20b1540632385550c4a16d2a67d50100860eb29a0c19326825002a5cc0871d2d4356a5c94cf08524354a845517a3de45baa67d4cf2971545689d90b0aa271f6c7d954cfa342533aa88c7dd0e923fa2a87c5ff0b81) (ReplayFast.packedGroup 6 0x332612d86bf1cba33246b4805108c6117c71b85a30b420cf498f83b1064e35aa664cd691bd2389a465c25b0d7e39746648d77119614143dd87b91cae1a9469d93390f7235143cb85d11c2935166e4845908be0fa471283bd1372144c70a4d3b9a76139c6a28dd708be11641f48dd51ad237626ebc2af1bae37849588e529a8b34ec27382af0f7211643db87970f3216e41db8dc11a8a37626e0d22d233134ee15787b91b8a1b746e08e0d0f2e1e642dc85d1076e34ec8ed920928bd37066e2845908be1e341de83e91385332672c8d771196141412d8cd10d7e370472b8cc89b833304231845908be1b8436f83e919c20d046e08cd8999339746648cc10f72483c670928f1a7617443cb528f8dba01a415787b90f2e4a3c3cc520f9992330415783bd2672483a72ec7bb0f7212d4aaf4e598a0a1bd41794e2383e634f26f7c7a32cfa16846f74ded9ad237ca46bc7b711ae59f26f0c7bb0eae0cb446644bf8a6a12fa6b3ce151bf638bc3748e569aab13ac99248cb88be11641f38505055e188431382f31a26232c36686df0dc6179c6aa8d691cb93556743845908be0f9c6aa8d6708c611641a08dc91c4237061de8dc09acf118c22c83411ace35441df85bb18e9359e04b83bd10aa2264b348d671b830ccc6184d5588c611641a0845f07ce37046aa8de11bda0f0c2dd968a9bd338442738ce49197096c22f845907ce141417986bf1a261eec3dc8e570d4a12d422f845907ce232c4ed8de91c46338471284e71c19388e4e183bd078635526f4ccc11b92139c6e248cb896a117c22c83e7055e138c4658d691bb239746eac3bd138535a622c87b71a8b127c3ec48cb9b8235546f088cb1be134ee6668e1509ce37ea689c7b92925141615787b908b2117c16d82e51a265a04b3d83e71cb25354282845f08b20f9c310862711a3177c3cd45058086117c2828d3b0d9616842d183b1050e141469d85a30b4259fc22f845907ce138c231879b0b7223446f487212d0523463d48dd51a8a23446b44d3bacfe117c22c83e71a7613946ac8dc51bba1ea43cd8e0b0b7223446aec5a51a6d34eeb3f845f08b20f9c6f08dc91aba1e6c2dc88d11a761ea42d28e22ad170ccc6154e59ad020b9472c8d76ad1337cc3d38e5cacf7344c27182e505b6010c22c845f2d1249541f4967b040e173cb45567b85ca344c271968924aa59ecb40568985ca344cb408d8d09c6010cb4792f30b465a22b47cd7f2d1b13946c2568ba5e6078c310845902b642f2b44c4e30086118c22f86cb099616841d8828702025a1e4838326acf759ec6f156859c2a13946fd568391c60c9ab40c2e91b2559f63d38de29a270b9416d82e9055e344c6c94e578f761ee412d84b30d961a92689cd130f76118c22c8e570eba37b4374883f0ead395e25a87bb0c561ee423286210c32096c72b91810d4a1ba43ae87a71ca5395e36286c90ebe1ea47264d1388c6116472b8d130aca0cfa689d67d1bc237042b292291a2559fe36886d31b9159f63dd8e590dce1d5a72cc7a90ebe1e9c7f38e591c66251472e5679acf259ee3d38e32acf316843d38e589caf1d746f6875f0f5239247288e2f128a395a6f4c9071bd11aa635586a91c1559de36e82b10f6a430c04a5675862645c2781c3131e0559ce037804305b602eab38c6790b9159be36390baacdb1cac3b84a638e5e1cb4531566b8dbe1bac17843a187424d32b34c0670b761352b33c8f10aae47021efc45b07bd50b608e942caccb11e43968770a85b195c31a942cacc71004a9c56618cbe123c126565f835245941fc94eca2a3148c8a852e5874e4b922dbc06d008216da428c7b51286202c428565d80d602e292cc02b05764962b2dc05b057602428ccc6dd23313e167c28f95056a3a42b2cc63f0b59595e31286170b59595632d93aa9a03416c680565382020caab28c72f17314ad624792b4ac9f06a4b26c4872bc9592e3ea87cea17718fc2f490ba865309bc19456498c7a19a488e90c8a4af51343a187bb24ad591e3ea84a4ac8b10aca5d53a386fa10849d1564391ca126ab20c63714152396ae488808e6b22bc47245258e6a149239dc73b0f061f4ab1fc4692aa957be32a866ca67711cc11742a7854e0a94344933a850309fc140800b0d120aaaa5ec63b2979554e23695eeaa0f109caa951d183124742597c635165d225e01c8896a88f11cca235505827e541a38fc7530e3d4cde2309337000133a6a828ce89a1f1e4468747718c6a1dc2871c46d21c555fe113957e99cf1aec673563d890211fc6184f41a0663cc41998f40ac7711e43e1563988ee08c2af7c4772bdd58de0cb8279075949d612e9274a1c7438c11852dd830e4b72b1ac6570caa2e02b17d62f143e19b445c90b713fa459452b56338b420ec2b18c11d2bb158be32b8a1eac5b43fc9f2562b89063412b14c079239542d64178d2519be116c85a5179890645e2524ca491421589e3308570a6270474989562589ee17eab11c49708cd588633085deaba31874ae855db80f6138282dc0150016042a777c6f10d49399e32b942e9cbf397c73381531ddd0f961f285dc9d7f416c75f95db1da157e6afc85b4a6d74dac31286170b61587e23b822eac3b0d3c603561b86b258661b28be8ac2f2e641b28a28a46f48dc2b85615971e50c4575401d803a003c08755dd84b65772b09c6510fa5))))) (q (q (q (ReplayFast.packedGroup 6 0x5842e6846505822224354c6f3101e1194034816124c2225489186a8911337fc6a09283110e45d444486ef22ce373a444c7b90f2e1e642dc83db2332373a160c5cd02c2141446b83a5041e4d8c34486c5086e0f6c160888919a2373c15d8cc88583145416080be911333946ec82c319911bce37484cd02c214143dc86210c4e37ec719880f1c621bcc69e88d70d121e5c8d587988de713343dc86270c4223a44448dca8dd31c3446586f30dd11aa672d8e110d52352246bc04d2629232e3d186c98d9238c2386c5cd1c56119472246f3901e1e3446b96888dd317342328e450f46396a2e6c5cd0a26189c30c85ad0d93141499794c88583118c160416182c2138c2e6c5050e21119633e828286931b7c38641619b260d240b08d8509d232e2141c7b70fad05861a4850500860a0caa281610dfa3862160c15d064d058628282832592010caa2816100d601b403784e30b9a057405f8d7f08b2118c19f84e51a42373c715833104221192141c34909c614142318283017e05746c282c109ca35fcb438daa8d0714146948daa85830d240b0806b003618843dd862b0f72096c1608d9285070584035862100360d243dd862b0f72096c14186fd1c320b0635f86c90d490a0e0b0845900da01bc282845f0506139434183f307ce1bcc160845f1abe1ba46ac46f388be372c6e286e9841a58ca160c3bb05822ef2341c45f0d06084410696331bb91a0e30c86271bc60304341428382c201ac31083490c560a0c6c986c98dbe15c2232cd631b9e116422f89151bcd0a0e22c846302c201ac037833f0132006c28287bb0f72096c352827b21ee288a0b0c0430692138c282846302c212cc347869705060a146db832708ca5a143868e2a88cb138c05e869708be1b244a291f31c8a5a342598d7e82c3138c28280430176118c31581611b6e056c06941618a0a010c27180bd01760d243dd84630c561ee431084590c32117c313825b004e05842328db702b617349368171040a0704a6794eb293e0c9c35295b3120e5a1470a8e2b19f237ec68e8de31b961b7c8198037018a0ae42f2c25524b51736282846304fe0a14362832688cb47dc927817086930d242f284651bfe17942828cff1b5511961a485050b9a36ac23287a70f4637bc4078d291c61119631084b504b618643dd862b08ca1b2c8c085051b5634a471945cd8f7237ec2e686f31c1917363d387a31bba203c7054349896a1eec3dc825b0b9a1a9426f825b0f721eec25a85cd0d4a1ba44b1893d09d6138c282846308b2232c6608cd90ac20d246598339057a2ea2465c25b0f721eec25a86a50dd21414231845f0c4e010caf38283119647dc9278171004e4f4409648cb8eba38ba364d24f04220ec22e6c93d09d6138c36486c50d5612ac2b085cd00aa01ec03e8071196a33046668cd519ba32cc369855f19b21c5419c8cf51196338267ac2550ec60f0c343897d90ae0a522e6c6c909761864313897d0d1213842b086c90d8a33d46668cdd0b9a1e8c6704cf5896a1414231862b04b6291405e80d3064e009c96e827e927b364c2f2c25b0d7e3972282c5050bca0b6416e825b12c61b246c9893d1b3d14162828d8492c71eec3dc84b51ddd14164b185050bca0b646b48ce492c7258c2f282dd1b251e7e22c867d093e1e7a4b1c5e512c6395c3778cf50f5259e267ac5e512c6395c37782d91bde37c24b1c5e505b237b44b185e505b233d46958d691cb534ae02e85e5055e34dc1d58d2b1aaa1ffc69dd1231a3134ae0f981f11a7a34ac6d887a71a8d34de3dc87b72b8133d64b18e0b19ea07cc6ae8dfa99eb258c70584e90da2017415784d11136201404993490ebe00b467a8e031a6e0eac2a849638bca0b6449ec7a91bd9232e3dc86f28bcb17946b846e78f725352354c4e52505179628288cb0bca35143548cdd0f4633843738ce48de71bb42e687968dcf1ee43db875d19b21f6421188d48d53203c46545e59a8a1b9c35484e900b61792354c6e7109e448c6a288cb0de624f440786a912c637ea68cc6ab12c524f63dc87b71b92346449e8e149a33346427a875f1c39346636584630c32189c47185b1064e3702379cd451196096c40786f30966014436592db0ebe1eec31584650c4218647268e1d23021e8c7f346f39196203c373884f2246351435486f312c713ac90c46f38f6e37dc70587a31c22383433e896308461f6a373c05b1a8a232c15786e709d613a468c880f1a7609dc3798df72406359a379c4b300b6096c46e92031baa157c3794dd58f7618ac23286210c32394471091810f46394a69dd2031a7637dc6b3c55f1c0d34ee6b58d2980a2118c69d4d19a406359a373c8cb0f721edc6e48d450dce1aa4157805b240623743698293076e34643d18d2900622e441ae965b2baa1ffa694c7b91c1a23547034d199ca21594694480f8f721edc6e446f38aca3462373c2af00b6480c72b80511a8a232c173875f0de61b9c72492db1c5d1bce3af805b2406237472b86cb0f761edc37986e91baa203c7f346f39cae1bcc49e8e489bab1e8c72b87b90f6e1bcc2b28d291b930e9cae04dc1874a35aa6a2c8cb05ce364a69dd34525b60c9a67fc6cb1a764c8467f4d3b88c6035449e832699931ee43cb87990b720edc6e048cb9cb2364c6bb850508b2117c46586e10e0a0fa466484591ad21284637840118f9) (ReplayFast.packedGroup 6 0x3ec20d6c64b0af606b401b89030f7a1a743478013004215cc3a18949021a1cac77e81531d3506b601b87bd0d3a1a3c28b857b035a15cc2b2874312921cac7ee875d1fc506b601b84e30f7a1a7434784b5002612cc01085730e862524086872b1f763f2478f8fdd1dfa018c35586d10fc902f624a90bc806f06b401b893d041a02f45ce8d88841b12d46c284e5199a364a05ec0bd096e12e433b867b0c5d02f65ce8fda806f06b427184b50966333401b8fb51f7213a47498fb70b96083433888bb105e23bca5f90c9138a1dcc05e82110f523e9a05ec721006605cc06a84b3096a3ed4254801b002602e405e815b1e2e0c5403180c510160e4c3f7817902ea24a419489248727095412986f2841b172c01b84b3096a3ed40d68ccd1f723edc2748e9309c612a400d801311fe083466e815b1e2e018c0628393017a24c4405888b1e9a00cc4c3488b8026006c0d684e3096600dc25a8fb5199a3ee42748e931f6e083466e8393017a26b42e580d50b4a262a405c8551092237499586f39f2e0b6c7c34393896608440578fa705a625d2106c037096612d47da81ad199a3ee47db84e91d2608ac3de838b041a3d340bd8393126208447d3420d804a004c10681a487270e2c34786a109660e4c3c58fbe8b9700dc25984b51f6a06b46668fb91f6e13a474984e30036004c66f8ef5105e20dc0ae88bb11f2491405c867121923d341088cdd07263e9a01bc1ad199a138c00d85cb09ce13947e88e990de63eb401b80d502ba337c922882f106e3d4445d88f90ce243241c98cdc806f06b42e584e5199a138c7e884e71d321bcc7d687bd004a006c00980211df600dc670880b248a4bcc05c8f511eca07ac0b1888b117619c466e89df0716288a445d53b111a3392405c1ad199a172c2728efb0f7a1a74347880b06120c543a28fdc901706b42e584e5199a139c74c815b1e3a1ef477d8ce1006e009400d80130042250c405888b19ca22ec338857713bd339647790c90d66130a670c69d0d1e14bc29a87431fb91bce00d8013042202e405e815d02b60b9416f8efb1e3a3e347ce83112ced172e0d68ccd09c612d400d80131f8e13ac3558e951f8a172c7d48211017202f40ae815b055e0b9416f8ef71e323e247cc88dd21864bb22e5c1ad096a33347e38fc51b0a12cca3f84b70de6164c3d38fcd0b963382379c1ad096a33343798fc6999b138c34b868f0e113306206946494471ef434786a10f16288a4c5c69d0d2e1a3c012801b00261a840108a2313be330447b87f9297e356c0b9898b04de51648704cc18d3a1a5c34786a1138a4f9439093a71315288e25b84b30972191c2da855502e61c844eecccd297d26a61be93d492e758b46ad492f884252c248dc8932985246612b82590fd92456244942c91fb18f443c89c487b71fdc3b041ad93b606b42f98cc0835b27bc1ed81ad0b3b15cc4ed43db8b3a19c445d882f11de337c29a89c4835b19c42ce89db0c7a12cc45d88bd105e23bc41494bf19be43244e2803b07b61dcc3908915110e17dc2f58885125e27744d481ad0af624620d6d4bf02ea337c06a817311fa12a46fe80d713121f8c1948153035a535c4b9489381ba4dea2cec9db112615ec2ce4893927a246cb068cde8b3b24f448d89db0b3a15cc48c847b0c7a59b4700872b0c0a21e22cec0d51126037406d859c9127276c3de869d0d1e224a2cec9db0ae624f448d8a2313b612cc4c486711176245428a85f70bd6167c49789dd0caa33942ce8d4f12e60ca44d44ce5810a3a4a511ca2302e65834a5f4a23944632d6ae488f6944712cc25c8cb5219124f649e84b30cee19ec6bf8d7b21b9246e51189db0af618f43de868f0d4212cc48d8cdd21aa22143c588f70b661fe40b994be9447276c3de868f0d42288c2bd891b19ba43543bc878b0bee08ac0128013096624c40bd81a51eb1338634b86a10f2d3346668866c99bb246c86a89ac99a319544f54915905e23bc48a4ccda1fe2712660c4b3097218fc66085af19931dcc0b992fc998312cc25c9658996b1dcc2da4b9d8cfa369433e86750cf2369c86e4a238cfa24f24b1c0d5128b4d2c4e2493d89663f0a48ad0c9209a52fa1e9c3d324d523a634486930e8d235e037924c91970534046488980b200bc0f882cb0125203e02d925923160f6a3cfc4790e5a18d43e246af8d821f248ea43db8d5e0f6a386d27f0b5d0b5e35882d68de71ea47e546838e32559c3a145058dfe1bf45e244f58c86592a16bc313058a45c20b0c05100ce2e7499a40678a0a019c6d5870d0a0a1bcc99786831a7a019c96483a71bc6395c3668161229e143428584f5199a38ac70a8e23005a0b5c02e93088e1b118c2a6854b064d1bce28280670d061bcc36588d70c32189c2d846f38d06378c03386f30a161a0c38686831c551c363d48e308de7141403386cb1b56118c34296828d071a0c03346e988f643944e246a98cce1f5a25fc2110179019e033893d0eba019c2af8d9a80cf019c6c243db806e12fa033c06707b61c3435487a91bc51b261db85b912cd1aa638683db00ce1aa4033879e8d531ea46f945cd80ba00b40f9809287b71b24160c4651b4d019e379880f00ce119472d40678dd2368c37985cd02c21ee423282c111121b4446587970f3216e42e883db0d5237146998d512506019c90548cb8de611943778dd90de6)) (q (ReplayFast.packedGroup 6 0x88c2ce893d13de06b425a801b096e15c486e89a7019e019c6cb4037927a27bc2ce88350cca269a012c013004a24f43328cf10fae192c4ef4025927a27bc0128d9b097222e485b803712bd12e649e866f13dd00de49e89ef0cae06b42ce91b9022e091424389c32b0a0dbc4bc4025927a27bc0d6869d0d2e1a3c25a84b70d4256e42b886611272334445c90b712be25d46e189588027004c49e8dc113dd004e49e89ef004a366c49680130d3a1a5c34786a11272257c4a8964f1a86270c4d9841d234256e44ba89251e49009611286651aa200da009c6970d3a2614350868f002656e43c6892d035a12d4012801b096e24e44ca85710cc225f40f080218916245a009c92d12722614009878d091e089425a84b9132a00844be80370cc617743db8592804310748ab4013891e1a5c012801b0026008489f93d924e9265649e89ef1366278c4a84985835a167448782fd091a24f434b868f0036129424f87d70f6e261438582ab13120f4a4c2c48d0b3a127c0d6890f05fa009435095bf05c2250e4c48466925b16740d6892d1252243a496c35d134924a62ce81ad0d2e24a424682fd280e33b48ec49298d2e006c956913e924b06b434b84b5096e1a84b138796921f1234883490b9f463fac19c8f24920303f4191459d8b3a254449e89ef130a24b448089430c6e24a445d882f288e2494487890b08ee08bc0b98d28924b24f44f78637125222ec417942b1329240649283691201250e2ce8036925b167449488bb105e15dc6a44929927a19c44f74917883a4c2a2cec64b122e12cc25c859d1abe16b22cec223173a192c86e859d122e24a46d99127125a138c4a180130d1e0a1c0ae814b0d3a1d2c28981ad096a3f7474d8fe31f1e3f2416486cf233d24b649e89ef1ac6194c4c286610cde22ec47789d50bf61bca494c59d0c9600848e649178b3a192c01091cd0c96167434e868f0e8e1f4c2bd94250b4a24a22cec59d003626149f48013125a02dc32590b1224e153c4fa8dbf0fa61694379945b122d27d634b868f0e1524b62b993e9125a1bcc48b492da7d2192c1118b9d21ba36cc893854f1b8a42c40b985a50fa62614009801b01721a3c1438653127a27bc25a84b30bf6198c17a8671084622ec49688ef13ea265431a84790f8a0c4c7c48f8709ca3e326e2c6970d1e38e434b84b3097216b42b99310858b3fcc16282c90562406a4c2cdc5130916764cf859c930b26144914dc9a25a22124c2c3691329245e48b8369130937166e2842f015e1a5c347801b280e4ab489f946905e537164bc8363132927564c289d527ca275a6e0c63712a136fe49e87d69a9325444f38d5b13292e765ce86f30b3a1edc49e869d0d1e1d144a187d71c9d2e76310861908ca277a49ecb9d1279261e4c387429a43019c1914ced884a46824f5d3930949278eb06944693233b0c4c88ece817b04d405e499189ca3b7a4a1c94313221cbc4f1498b9b521694a12498980021d7c6c7497d93861e444f5456392fa226a0d6c1ad0ac6352467685790cf215d44c587b7131243724c5c6790cfa262c4c490dd0d2e1a3c38484b509665a3c6c94593896e12cc25c85950b263482676cced0d2e1a743ab8d490ac6093c4f784b50ce222e485b892312be0dbc32b89792ac2270c2438e09048627ac0d3907099db27bc67685730fbe3712676cd490ce222ec477856319da33c44e98dc113cd35262b1857d0af636fc6a487dd1b8b267c4ed4d498f6e276c6a486970d1e12d4259870928fd36fe34e86970eae15f400d8013091a371430d846100020014a2b91a12aee1c846df94cd0fa60c9416c952a9b8b1a5c34e87570ac615f46a89576934f269c3db8d629b8336144fa4db188ee0c54118403793ea00dc4a84d9b8cae257a231c06708c60c926cbc109064506b66d8869d1b3624a42b989e704461a3c3a189f50e56365c2b181ad21b936c66cd856319e1366e379859d127a27bc494857b19db0084009810d0d3a1a5c3ab824f12be25444f389230cae54dc61980dd13ea22ec6768ceb1e0220bc2b18d5b21ba26543e590f09b0b11bc7004d7fac5642e4a324d7b83563daa666d1a322e5269e31889a7044643724cfc4b3199a3f0a4acc9592bb2267a6b8c8a3117d35a66d494250b4a3f6a6b3d5d71175358e31a863313c526e60bd81f8934f18dc319894892af44dc8b2492d9372269c4ab965f1259357e34786a11b661e2a6aec067259534f69f493a91a79356607e90f09aa31edc6a4c64921b903fe07f91289a8f1de47f24d45a19e51926a0c429094d34f63a394269a6f10749554d3381fa44a2695c64f282134a625984b90f0e348632485b49a3b139c74c4cff86ee0fec3c893c499f312dc25987410202445267ac6490b5d33c63db82230ca24372672ccf1275933861be841d076133761be841d09160f9a666c4b51f9e33342728fe09447045c12049df9b4e369486e49ad9f063e124c5c9d50d3a1a3c25b84b913ae1d0c3958d951c9e18ba4c4c01b0026469c0024987906a1d124bac95f023a26924a1c72b0e5a262249ec579125124c632d85de92531bcc4ed4903891e4cf247fc4550645223624691828d631ac4b3a488b86260252405c3132ced1f9630990b08de71bcc6668fd08de71bcc27284b31f6d1bce25a8fc48b970c4478244a99f6e3f142738e968727159476a420d9ffa) (q (ReplayFast.packedGroup 6 0xbc4750870900b600bc04684e30bb21ff47f692910abe3f3a385c6990d221c2c7f086fd0af625b200cc6990d22097412d801912ee0abc3858953093a0b124a9c7b712a525de3db89530032247c24e897712cb1a64348956b2bd602cc38449539c2a007a00cc7b704be098400c8da508cd006612e825b0032042e7d282b11f2500669c6869f0d321d5c2458e1104ba3e947f683330032008c4a9899912ca4e140ef810b124d34f648f869f0d2234f248fc95b123d268e3ef942692b70dc44e7895b0f6e007c2468e1492b738444ad8e1113461a7c34c87570296564412e811d1c573c4c1998f209c4f11cc6634e11844a1edc7084e25a84a190c6d485a50cfd388610484389c3311b431d822e9bd3107c6f44df3875e33241d64d53826e43d26a2c63508de10346a288849a9b18d4ae789bfa23a57ba4d7c31506263bc24a1c65722c924d63c887ac90bb11b442e48e79db63df40f68f5c90bb195c31b83c189362204452866e86974f8c000430f8cae08ee31a866c83f7194411d41138936239c3d7401f935e250c00f848d0916123c23e86990d461e644c989a312b6088417c825d04c2096c1a5834f12ee247c21495eb02260eb404089bf126a05cc0d484071ede3db47bb8d5303f60f04187882910b926fe00c80230402077a4d7c01f091626fa4a1c01f091e256c00f848d1326268c4a1834b12ee044c1a7891e9287007c24689a313260be44d78471091626fc1bb8221091e11f400c802303be24d40d48943022e35349a84943891a268c24589bf126a06a40118019091e077c12e8f6106623c2a089c0af1c31042e0d48f6a803f11947108df30022007c00c825f04c2119c00281130c36000439087d302161a644a1857f2621250e12f82611285388e28685150b6538864c98e210e5a27c2710c00121e5387615786990d22097412d870b22e5386612e825b0da9042e0088019003e088c08580049c2b097c13095dd2c22119a708c48f21e538361048dc09c0f53cc7ce82b51f1937fe2ea92369bf71dcc1cd4d5f8cb206ac6af4df788e655b26f9c2230f6e43ca6f8cfa11e4d0f1e1bb83c6870b124417e83450446119c1c183850b2603c408180269bdf02a413882ec9bdb1e1c96f4de9852e455a531c0df01ba2c0251dd04b0f4a423a51bca63146e1cac51d49a7868a269c19f4de78e821f5a6f1d243121d1a761be869d0f72019c23183cb075d043600a800b021937864f094be9bbb123cb234ddb83760fec3c88487219526764ce82429bb3066c85d4dd78e8238fa6eac4952359149618285249b9f1e1c92e935c9b9706acaf24dc58b0616d26e0c13724f136fe24a81350491358e24a8d629b5712348594d9b8c8a44e46cd90b09b4f19946cfd0bd295a1e2a6cdd661119636b26cbc65726250416328819f0209364e24790de9b1b135cb10459385fa164a6bbc2fd2262164e19f90f10b260c8a09fc2fd01e204fca0144f18b7613c229bcd710a6d35b6234958092a3019c2318d6d12a20b246c94d638cbe46b4009824c9abf120c6a8d4ed0485352620c846f1afd350e01782b500b644341494d358dba517c8c2965a9a5302ac050802699f30aec901499b862a03a2465c0c9008e004a410c78729e24d723a5c3b51b5654021dcc3cb0e321dfc3a5437b80ae266a015c0570056232a0b2c16507720dec41081bc99e3196c9394ce982b246fa009c013217d334600992b4973b004cb014a8980264d3a4fac01324a1075e00981d693df004ca5449e7802649c24efc0132981276e00994fa93af004c9d049d58026497a0a1c0130285274e009927c9387004c90049b3802633a24d3c01328b90f2e00983ca934b004c9e4499f8026510a4cac01322651e060098780930b004c89a497d80264f424bcc0131bb525d600991a492bf004c8c8473380261cca352c0130d49009e009802691a31f5caca478b802634d21f5c06f040e02bc95283eb05491b9e31086270dce234230cc7b90c321edc313878b0d8e16ba4acd1d30b5d0e466bb83911b3d25463dd87b70d721d0a232cda708ca36324a5c067197a0c4c66a494980ce35b249ec15d293124e6020806d040202e2496c6890f2d24a60b590b0924b11b431b8e670461248e2058d7e922f16142f485ac8de7004c193832501924512350c2fd19ee12442338d1b000201cc390812306491a76009849105fa0df486b930f04524cdca9380272bbe552234bc45b075903ee00980ef01f51a3e00980f723f916762ce8a8d081a2a222cec41308322eb22c9c0130d8a5172091c01302460012001d23f0006461a2b8c00f23d912e625c8e9905763e7225cc2d5057a3a3a25bc4832bc912d62dd8fc4896711b4b31401b826a50ea009c01313a60dc400d41ad8fbe1f4200dc01b124502f6234840b093500de24a9380804b198c05e401b803624f44f7401b8cce006c00987df133d006e2bd89da8027004c2ce893d13de06b40128d9b0cde22e485b801b1252243c4af80371f42269201bc2450912269200dc01b12a200944af8013127a27bc0128d9b0cde22ec41788b9216e24e48b2944713864d944d940138026167449e89ef0c6218d431b863326ea252467c894a804b33f4009401b8b3a0bdc009c923002608dc009859d127a27bc25b84b3004a18c431a8633006e006c33089e7021215cc2aa85fb0e821bcc4eb401b8c62) (ReplayFast.packedGroup 6 0x3da40f681631ba622d47d887ff05ce206c2d495448057368c6d085071d3e0544016805700fa25fc27c804b1f223bfc1638311018a00ac092832d12de0b847d8807f1b76210c9aa402b818a00b440888131012453440080e704ce05ec015426982a63c947aa931f0a163bfc019850f1f4609a48a782b11f2109a62878fa3263e3bfc062814f0a161af4297854b1fce266c40688490eb63fac1a482af05ba09a47c8450fa63e3bfc28586bd0dba00d47c88685229e3f9c297831510a20abc1a4875b1fd5054e7aa850f00e601ac03a8f691d3e3e8c01a8f91005a058c0f6805500160aec7ec81531f620b9c38795450dbe0e2c7f5818110a6480a287cf551b42143c7c88d3d1f46153417482e71d3e3ec40a9c02d00fe4c7c77f81530bb2348c7f5454d8a1e3e440288fd90a9a3fac19e8a358eb63f9a4b0c65d22a1153636f870e897f12fc7d844f980a213e447589712631143e7aa80351f464c7c2b08eff1f9a0ac67ec8311007248e474f82c702a6017428782e11f6201fc8aa40c38bea160203fc1f31fb2168c7aa403580fe3a7c6d180351f9a36840618fc10a0e08360ad8fde821f1d747f540c3818628d479240c3806a3f3415880610186157c7f59203109e45341b48094818700f403f8e9f041a3bfc01f8061006a3f34158855f02ba3fac36b9203109e453435880951fce0c242a7810f01862582106c061006a3f34158820d26b501fe03f8fc1005e00d47e6854d1191056e3ae815a80ff016c01a8fcd056201fc7ef8b91240623747f5856f1e492e46017884f109a4534718932b0d62138c77f922b1fcd28d601a89af8ac23f32464c5611e49153619880351f9a0ac42a686b11fce26bc4648fde935f016c15884eb1722213471848c9806a23247e6454d80b60836420884d2406056a03fc0351f9a158479282b1263e3bfc03f815b8abe3faa03fc6d725dd00d6158806900fe083401a8e9f09ce3f047ec931f1dfe348c7f59203109e45342d0931b1fdd00d610684e300fe1b7403482b1006a3f0401e86b71fb2056c8f48fb10a9a213c8a692ed0d6202549868eff1fce0c247f7854f11d24c422a6d2030f6a3fac2b28f24806b01fc6cc852f0dba01a41588263120e4c7c7f38eff135e09a401a885110823c944269203052715947f5420d80fe1b7403482b104c6153474f815b0a2e08347e08907263e3f9c1958eff135e09a451a8841109a0d74148420d80fe153474f851702b61334158820d05263ec41758205017d1536017854d1dfe054c707454d805e01fc158931f1f821adc94887fd1082221c1bd86b122e236e47928fe7061214bc0ac407f9fbe01fc2a692d3265501fe7ef86dd0562098c14484e309d2139474f8fc11fb2056c2a6804500fe4cac03588411e4a21343da454d9fbe098c1448eff19d2138c27484e51d3e3f047ec815b007e153403f810d0c96168c8584ce980d20ac46748e9f252238c601786ad0ffa2104048836922e133a694888870ebe3f9c48392b71f81056e36e82b102ba056c77f8f25062200d43da88512cee213c2978fc1229a366445b8fde85270a4c67446c99092223c95b42938dba01a496b884f112a0a4c3649198841b3f3410691e91fb108367b482b1041938be2b0834299d34b647aa415999d205643a49445022138ae2c3915091c318d43bc88e111093876212879a9c2b092c30991268a93132c2a4854123113846007800b03c906f60b183bf03de06f26f6c04325ed35de33e85130bf53306113897d266d2ece5da8af117aa2f445488ae7a88e447c67d495f890602f234ec88319810f2e39589448723118c3dd849122620bf419f87b912be1cfc4a884910f7235dc06a846322620bf419f83cb0e42019c48094490d3a254c67b839117662514573495389220bf419f82a10f6e254c4be82272a8d254e3db849105fa4cdc8ac8d768e1710341e0469f92a61c2c41a84990d3d0c76033831c929317b46f648218c922082491c46912450e461c889489bbf0894a3b4d438076130a1efc45307bd34f603392cc99f3016c67c4cf18bd233c248bc63f122d235e16f88d68e77193439d4ce78e72425a65ec06719792636a56898c879b12441e64cc5844a51425c5c46928952a1e35c94e693e3101c9c44999880e4a8a008c0112a390e76033839c932f00d46ef49938d72339a4b6c067228d259624394728d3f1c2c24186b511ca0d9c5108965284202f434f4965944203fc5c5495b88ae25c235ac63715e2254c34882230f6e25c42b986b503d6199c2fd814b017e52e45e349538c662f324a6c5850bd63632493c7b7044625c248fd193284d1ad635a8a908e1718dc57846b58c6e08dc578469f951a0d9c54346918c6a2f5a130c7412739097e4c9801984be0984aee872100021a4400c86a28d23577412f825b06461ad4084869f0d221d0a35ad5dd0e42097c12d832301aa27c44a2894c8d471edc233469989224f7224bc035198a45c2011cfa11c5500660118019123e15f43ef41278d6a350a011ce1d0032247c4ad8d3d12a61c2c4b2812712da09747d2869f0d3200440118757092e3fb420f894d066606944cb892702f63d5a093c25d1f4a1a64351823d092604dc3cc8f271fe21b6c09349778c76438a4b6c91f00323874385896512a6124408a843492a7387448f895b03d61a64348825d04b63e947c9870b015e)))) (q (q (ReplayFast.packedGroup 6 0x1b841ee877a8d4b197c0eb824c8d37071ca1d8213025204bc169468f8cca148c32781430d1e1164126801321611a3e11189290c5d1a1601381a501e208e21edc3db11e9158e034856322cd0b2638c951e82bb057401f806b23520b2449e428d8662018414645d985b637b22e6c6c10e360afa00cc0191b4d16a600c89528abb006466045538032232a2a6c0191a51152e00c8d62870b00641c2450f8032367a283c0191b35140e00c86f289fb006434740fb803203ea009c019002513e600c8cd089ef006472e44d380322e72264c0190ed5075e00c81d6898300644f744bf8032279a24bc01913bd0f9600c89da877300644eb437b803233121a4c01913a9050e00c8142862300644e942dd80321e2a16bc019133d0b4e00c8994859f00643c042cd80322612165c01912f90b2600c89a4858f006439942bf80321a92013c019004d0196032921684bf48943e7401f8c26093200cc25f0032007a12fc25f139d0ade3c8800284bf0d9c12f42b59ff60adc81c82b51db90ade16782b71d6d0ac6319964c85531cac37442939f263f8415b8fa484d316142f485e084cf09cc6f5425d8b32132449f425b9d420aec7d2420d853256d20f8cca5198e2cf20d8d24307c9058632687d281131c0404484f282b709e4544415385e6010c177407f84b6009c181897525c20aa2028c16300be1f8a015c05f018a1faa001c02b1fbe000c7e0805109ca056c7e640638fca0932028c02b1fbe1d747f5856500563f7c7ec805109fa3f3436880031f82018c74f803100fe4cb4792410f81aa057a03fc02b1fbe0b5474f806380a214547ec405180a23a7c0018fc100563f7c69d88950ffe000c7e080511d3e00c40158fdf05aa1d741bd8feb1e4a15bc7e6805d0da23f642698d550b7207ac2fd867d1fe101460018fc100563f7c35584ab00a23e8c03781531f9a1b4403f8fd9021e25ac9278f550076058444a875d1fd636dc375915d1fe23bfc15582a91e4a19f403180c509a616e42fd941d0422081c2608aed25c62244aa68bae82c3000c7e08fd900a23e8c037810f249e3d5401d802b03623f7a087cfd900a23e8c0158fdf05b63e4416f8fb10f523fbc08785a51ea901fe0158fdf00fe0b247c8407f80a23e8c037802b1fbe000c02182d300fe3ec406088d70b6505661c1940880a300ac7ef82bd02a63f3402892291e490146015805082a700ac106410f80563f7c0018fc10d920b32049c69b0e8d00ae0158e9f291e00ac74f810f04ce3e8a01ac2eb260100ae0878fa300063f040158fb10126139c7e68fd9006a3e4435f85028127043c7d1816102a63da40158fb1021e3e8c02d80031f8200c498b82e71eaa07b415d80930ffe1ff4891884d250633e47f78feb25ca4a6c77f880f1fcd054e0158fb1021e3e8c0ac81531f221afc1738cf922fa3faa0accfd923e23f34087923b1f4500ae0878fa300b6000c7e08031057e05640158855100622640498fd903e23da48f8825c82b3000c7e08031021e3e8c2738fcd1fb247c42b08f691ba63c92015c10f1f46016c15f826900563f342af815884d300ac7e6810f1f4615bc67c8fea8057054c7c8825b021e3e8c15f805b00063f0401888c31b6a476c7b4832d076e00ac44d8805058e024c0488f5503d6052c026816704d2050cadd426982a23c92015c10f005509768b38fcc82b33e8c7f5890b2609054e0a9810f80063f043728269055e0b8c16e82e11d3e3e447d88031021e138c2738fcd1fb247c42b08f691e4a07c49aa87ff229a4c349888fee821f0ac47aa80031f8209a416e8f910d6e0b8c74f82e11f620abc12e82931f9a01744cb8eff021e1ffc8a68158821f000c7e0803106f62224087415980063f0413482dd1f221adc1718e9f05263f3402e89971dfe00c41708fb1055e0b5c04a8fe70612153c92481591fd632bc792429380063f0413482dd1f220a4c0018fc104d20b8c74f8031055e0dec46442b180063f0413482e31d3e00c41708fb105ba3e4415781f30562212440193551e4a26bc163c4e70b990ac6165890885274b5c3ff4269a6023f62133c2e902c300d47c84153806a3e8a087cf6911963c92001cfd90b46000a03fc2af05a612fa015d1671f45000e0018f25005601467ef875d0525000e02880030a1a3a7a001c05109c6000c7c880351f4600ac7ef82c91eaa00e402b837b1b9a01fc3ff8eff1fce45343618553116e225c1848fef0772043a03fc02b0ebe3f7a028c0031f2200ac7ef80511d3e015c3af8fe724563bfc6e6875d09d23fac2af8fcc80a3011403f80511dfd01fe16486ad029e031418884970ebe14bc9098fe680a348ac3af8fe680073d543658003006600b477f8e9f0a1a238a001c6cb00a236840018e9f00fe0b6c03781611aba3f343758feb02a6138c91e8eff1ae628d20a9d14f0aee59ca03fc0031d3e1b2c0158fdf1f46237442788090a1a241c8a788e31fce14bc77f814f018a266a001c6cb00a200ac7ef8f551b42368c0a882d500fe07cc0f68fb11ed23f640018fa311ba2154401965b09c613a42a4855d1f99000e1ec82d9224201e415282ab1f9a0cb436684e9000501fe03f81531f9a13dc7ec415380fe138c16a93550ffa45d402b926080ff453c3af854b1fcd00ae7aa8da11b46054c79282691f9a141c74f802d02a200ac7d1803505763e4402884f900f6) (ReplayFast.packedGroup 6 0x16f624787b70cca364c69c90bc8a7f10641e04539905e23bc25744ef917208ea258c6510e8243ac2918109248e16ac2aa44af856611ec31e94bf046238040b1803325e912b617e8dd689571f549c6444f83424e2a221c667272d11066b38c32856714fc4f485850956198c27784ad0566113c4e8846d112618dc10f84b1095e4aa433684410886112c29c88c48a7f13bc25682b3089e274423688930c6e087c25884af2bde4aa422088c50896106429cc4011106274c49b44ef89de279425687b7095608944b889be89df13bc4df82b3089e274423684ab11261ff449081371a122704338853f2cc513be256844f13a20acc449863709de4d744d8840d088112b64f984ad13ca113c40689d08a6f1064b2144ad93e612ac11285470a6d12ae255895c889f113c255895d1aca27a44df82b3112618dc10f84b1095a12bcaf78813255222e42128843115235d43d385bc8a6f26fc15988930c6e087c29b444f91260acc31b84b1095e113c4f987b3043e4aa4255895d137e089467e89210a7227942a3c46512e114e615988930c6e242a227c9370956257411287b711260acc2278cfd12e224844f286711ae214e2221c6490956257411287b70566224c31b821f096212bc33692a91a9e22ec22189b1105e08bc9ae878702e613bc2da854713c9113e15988930c6e087c25884af137e27a433692a91a9e22e445d844b0886113c4d88865105e08bc3c389f102e61eb2255c4ab1126195c1598637043e27cc29bc7b30e1e45ea255c8930cae0acc31b84ab11fa19b42258443117222ecaf290b7105e08bc0b985370bda24dc6de916503de26c44e084410f0e33844e845378566224c31b8d8b11f913be44987210a6d12ae15988930c6e227447e84ef095612b46c58d7d2c4a360a44ec8930cae0acc31b89d5113a272423684830782100420689bd273226aa44ec9d51126195c44e82b30c6e23f422584432bde231444189d393a22704aaa89d293ab224c32b89e9113a4ab44e049d3a73226c24e7c773274526fe449865513d10e9e1d38324936f10748d049af88da06ec32c899c91af17b432388d6930b123c3318985120526960549507013e009a4cfc1a92a15266e35d86b92c25265e26e96208a6f12ac25786330a6e30ca347c13d0d1d25fe325858512fd25562f6949a929f17b47ed42b389de0acc4f6494783f61944a789612924f068441081fa8567255431989e50566253c4a3892713e525564a7894713e60acc4a784b1095e25544ca895d0442195c95484ab284a362c2d18d7c932b198c481848f222250944c2c553049925fe2f585b092ab25544a7497d8ca204dc1259127288a03ac16b495589de12ac3ef8da923663f0a159c2b313d1251e449893b1b6626c249dc635196a221247ec4b1095e088432b92a8831716340e9818b1ff10ace159894e91bb3854097c12f0252009a159c2370565232624783b8913b12c425688c88893125418882488567112449b41d18c22124c325824903a20aca308c12f2869112644e81ab11ba24ec0d78947092656c2220c4b1095e19b422488b90886110430848dd913a06bc0d588930caa23f44aa897d12ba06bc0d389f313822374940497d895612c425787b30c6a11bc95484491af2361c0f785a31a5925560d38955136e25ae24992ba91bb2374a1249298c6a26fc4424449896212bc1e0844908964aa247ed1b1035625740d3928511bb0b7403b84ab095a3ed42d18fc4913b224c32a84ad096216fc45688bd0ce1224e27789ec90a70b3411a48518fba5652402c49300311e2e09788dc8f03123c00c4735891e143a031c48f00c513be42989d10e6a253c27789370bea1e0449489f28f031e2c47e44ef89de2274450857d124214e447e44ef8af2276427788508e6b224c1158579046e36cc4b587d513e6201449b89d91362104c37e87790cb21e0439a87b092d719149cf898b0c8a42c42d185a51b66088c25584ad0cea26c44f987791c1641744a9c5570b29224e44989e8927f262c494c65d121114e625584af01ba18ec29c48938bd2224a48dc4dd0171224e2bc89d90dfa224a485c4ab095e246a449c4ab095a224a484c6430faa19fa421c4ab095a210a409c81313d123f62ba89e491bb04a41668d2a84d3196c13448d78a4647042c28229044e232c0e684dd2755232e1698027098e16ba464c1bb1c1245842df48c388ca18ba45ac4cb122d1fa6a1c81c90b0a1fa22a5d13901e242c4081854a89df12ac256808709dd22563cd800291273edc7e8921f1f8922260228071017121e629591c090e30614260478b895612bc3c5485386e221462be8920908735f46c1921f1b21203623786391019204e4e088118f360ada407c82f2519203625584af0e5621e4700480592ba141c4a748018be619fa3fec4ab095e4d7c31d88928fd7068485d47e588de51923d6cce113811ea639589c48f171cac47e4781896212b40d585be8ee310640fc93610f591dae3b987b08e674d743c392268a4b012401344df89be41ac273907a89bf13ac274905e820b148c39d8105044619243db862f1c560f942928589057e0d24a8694a509be009a38dd11f1c4d1c3e25784b110e11bce24894168da311ec3b846cb8efe0b34106c3e504191b26200840707f62aba35bcfa71f5a13947d446ad8c861f4a159c4fd224d025e15980968d57)) (q (ReplayFast.packedGroup 6 0x368c1a44e399b4a38e4333945312e138e671c85eb156d38fe0cd912e9c734acc7ed4e378b0a177403d85a69c6711fc5b74e318dc6178a715cae11b2e2c3a269c64d09a5227631b889c9c2b18d431b8b249c1f13947e74e0b8d7e1c226fec4911bd537ce02491a89bdb50fc6f5c4350d923eca6e9cc8518b2389c5934dcd957e36ee62c89e3164d36e602292128a531924294852b058e0b4c2d84db78cce11946d28da792e216022e4c5670b9134766d384e51a39369e7e384eb1d29368e11394ee9b430114027821484fb09f41924d63886a1b249df40f59ac603d40134d9f890658fa6cdc4192b95364e193832b009a25d26c5c667106a160255bc6670b011b2655b86c9083210345564ab78d922adc2098c4e9b0f08dc4fe438987121a54155473f8b0a588239cc73f0e720afa6b1cd63004d1f9e3ca87930fcd360eaa292c90a3535f603394869af3264455c83f5156935d662c940b191d35ce28982f09ae3162c2f0499187fe102c62a44df89be26426b1c97524f5357630b80d29aab0bf4a3a4d3d808207ea69dcba32c2534e62b685e684e75744b10420d85fa0c8c139820c9a5b23dc452830e9a5711a4ac54acb839a2b2a639c0f118e534a61c186a28a0301c42804cd18fbe36a2653c2fd064530ae05c92f300d6092a59ac1cd27652cb69fb834911192bb667693fd2342123455d82fd0446509488886a3030a080c10793f501e2009c26e85e29597070c01349ef92ea119a4eac32306561ae49b749d180ee009a24bd43708a607248e88496937b032c49f89df0fa22a2453389bd271a2cb4b1a8aec937b24fc544938d1512299c56580cb127e277c08a8b34927f24fc5338369183124fe54489df0faa24fc4e891a114ce26f4211836f179d24fe54489d113be27549fe80cb14ce093c49f49d5951227bc9b289d501962ce24f7c9d105fa2a248d0848d13be032c59a94cd0e82093c653428b880a0a2c37f89ee927f58d459c8637127e1d0487880d50cde18dc45d882f046211cc631493f8c6e58d4337893f193d2cd64ea8b3895db2e0433788b9216e365c62349d598c6278c567493f917620bc7138c62926f1a5c9d783b4874709bc870832b0f924a22065c237126d024e8e680cb08ce0e8c9a696130d1a024a49bca89127e299c9c68936927f24fc5338b3513be5094328912713aa2bb407991930e761b2cb094aed99a22a244ef87d52ae630aa4eac93f15da299a49fc9df151224fc4ea84a5094e122ca63843693ab24fc4ef8a89106a5114a128cd104461edc533890b091a468417e8ca7079a119c0b48348927f277c544883519a2299cab98ca7271a24fc4ea9594994f1f54615499f890e267a615cca92c6a30ac45c90b71702329c56749d5ac6a2e044ea90b7117230aa4eacd9713aa2a9a615cc2b0cdd33a60a68f3099a3277c3288a890f6e33162478cc1a16251141bd4cafa83e1544b09437b8cca4c1c1bd492581ba2492653d16518e931ce081802698c3093c5c04c2b8c66327a3fed42503221ff488848239046002248fc7df123d3046b069432965b18dc3198b2c975f0e543d84ba38e7a1cdc15f4b9d85fe500a5cac1070f592e4624893ee93bf277c5338a8913a2501c1b78bd0966b0dbc1b48b9495db0d741b48be29597552c485c90b06de2e8a544ca6706e2322251ac473046119063208677118527b603681e890e727b478044c181e2185426084bf02e11fbe3f7887293e71bfcad644118dfe10443d849ef9f2a4dfc7d649ed93da037c06e8afc93db304406d8b2c93bf277c65549e9897613ca4f3c47f18e927963dc915893bf141c1b88a668a97120c5c042b38c8a152a028c2b300a100ae159802a920b0acc482477785661dda463c2b32a99002615980088fe30acc3f847e385661f8a439c2b310e51a1e1598686901b0acc46347ef85661fba283cacf0a0e20324edc6fd0f5d2766083834893a7123417e922f23412036406857513a5275e395853c93ab4c4c8b28c2a93a7299c59c9537193d141e2838c89101a27445c08579101a299c9c58173091a325c1b78369093e2f4460c83f32ae636ac17e946f18ea318c41283772b5d274649b8a6693933f0c4e0c67d1f6d141e40685071911248631e8dbc90871204623480d9242299c421880c937f12046fb4843849e210a4decc7313631e6c4d5d523000524864068921194e1e045658a67166a18f486a952d18c12486490824f1019112688c88b3237a03cc0eb844892bb10a46fa4921995620345338921159d24de1ae8c4692431e0431a8c47167219c48898c6308f622ec41788ef1bfa337c3e28c1901aa1c849d3890b86aa2f4247ec4752cd920366548acf1956299c40688fd1702242cb1a892105fa18d433795d306d622e408b8bd1216e33dc6858c7492430d9460c490b901a322247ec84314cd2276492814f2ba5210e6238359191120366548a6710862e04567880d1955224e87e88ba9087299c5c08cab122a311a409c10921e1203632b880d17a202144098c7503524594201883d105207f2409c635061e22ec4778885136e318a406c6352c9e558463a46a5892a375412681bf0621032632291392162011c24986a5019246b22a9d4250aa6444200fd4ab219a50040c9861501e212fc00f845302e213023fec0f110e11eb632690eb0a461d04317859726a51c3e137837d1be5) (q (ReplayFast.packedGroup 6 0x9f422c8661055a01e47b7913f258e1bac3e585eb1bfd0c6e71c80ad093e115c55b827d0cce0bb4179827104de1f5c289850b0c2a388c18d8acb0a563e4218dce39093e116422b8f6f2882449c3a640ad84fa0c6c17280ad00d6033a056c31b015a38e4217827d0cce187c43c85151c4521e605194a32276163428685150c2a16ba30fd5171ed90c6e71c842f04fa3ec418d8ab70cce135c43c82d905c20ab403c8d132a4217ac30f4879855e2adc26b84e30bd63962056c66710f202b42c048799c7210bc13e91ef04e200340058ab709ae388c43c8d7284fb1aa478982250ab63e42139ce3904fa4e3413946b585aa0aec81d40f588520bf4ac69103091a46e444680f50dd60b64abf89b3057d09ce139857304fa36da139ce3904fa129c35a842b270a339c252848f08aa09cc11b8f3084e73c9c0a781511e023a845228205042209ca35ac27d1c721294245848f08fa129c6738fad1fda51b47d283331f7e045ca4a8ea105761ad46698b409f7f3c9c0a781511e023a8452280bf291a14541394fad9c7209f4252848f0916129c6738fed1f5a3c9c7d8d5bb06353eb60a88ea105d61d747f04fa9aa42189429585810be2135c3e3861f15960ab46f74f2595e22f5c7928cde9ed33da42f146cfa6561b3c19993569e4b2f3406e8af08eaf1c6436f87569be71b041d940cf819e470c1914d398dba1352673c27d1c72471c33385810abe198490288d50b0a17ac2ee49b386024aba3b7c48b13c91ce690683d3834e579218dc94d156d014e102820300a62b2a13ec6671c720c6c13e83d309a64ff42468739121e339c17e876f2b121f5a3b7c2fd2206563414d8f2506911ce63338e39063609f41e984d327fa0bf43eb87b70c9a5624ac686610ad63912269d1b9111a1bac39c8e9c87a70c6c1e98e3919da09f21e9ce390636274c13e866707a60e260a294070cc246849fe82fd091a1dbc3eb87b70d462bb41e687cb0c5e15ac48791f90712070c69c43d3a80e46844e993fd05fa12343b791b9111a1bac99887c70b010e1644682a107090f3617e8df281eb22349fb80f484fb38e418d8667234209f4083cde708c625c46f390f1020e0bf4192871f091a089c09189b306921d5444687d709a64fda13ec31b1c72468424682fd0cce274c3eb8fa90f6e1a8c4f283cd07a60e0c1a4890f0eaa0f945d1827c9f53199c71c831b13a62adc26b824f091a0bf43eb86a30b0a3e9e3308fa9028a44f42f3876d11aa3e9c48749d38002207c2b7c7211c250f5e8d082fd07ae274c1e683d3241a15bc4874fa98cc246e444687552b5648cc2f34fa7a27a53442f345df8cc239443b7876d02da1e6426d85de8d5f161435791e49f470b4c10e4f9992da0c8a7c8c7b71f213e5e7cd8fc525623f521f0c6610bc6177c13983e10dde18a4a624f95ab7625327c8c6492381185626b8615294e481c8f24cf58b0a33d27c4c6b92a7d05c622d817112e93e1e5648b7f2c9e31c27c2cbd71a4a2bc27c1c48f1aca50fc21b849e9b4f1a34880431b86360dbc1ae8ba89b270f64933920c8ce746f4639431b9b4e38e418d849f091e116422b86670fae19cc6c992c70f964bc26c9d1c300e62532339ce390636127c33387d71b4e122c33985eb1c4521e68dd913f0dd649a2339cda70ae638e418d849f0916123c22c84570ce601b405a850d0a2a44eca1281df1b2519ce2b98e5f1ede17c433980471596192443c4f6f89ae19840ef9425227601e42c285eb2b460bcc2ee87050a161decb2b4f6d8cc202e4038920d0b02481ca524da79c720c6c24f866708b2115c6d34f698b161e627b2c26f1ec31a5c8704f5d8b0a305479180b89eb332947138c689eab484c2d587d29b2719242c294410b5a059c3e48d929e4701b403893aa9d3b198446b4b03961a22145814e2389ae178c6c692072ba124de13789369c370c9c362874282b307540ac4e0b85e6382c176431b863617ac23285850cce160433091511b1711840008721064a0b9c4c44d1385e259ac89f49599e46054474e46af92b216c218dc31b1c72199c2178e1b0b0a127421186610ae636348f282ad0d5e3d442ad82251b1609c405682f11a2618bc32487d68d5f10a4211842f120647bc3a681df1cbe0b9471186af235d077e8f7810d03bd386e2c284650b02191c4b88461103e386cac692949b17198412681d302851aae2c689750edd0c6e71c8223093a10a46c586a90ca2509488880f10b0a0b340518d8d23ca0ab40b686a306360c7c17886ab0fa53d46add8d8c9be743c46f983249e9b3f4415e8f9a83bf55ec0ef4f31a96e00349dc47398f721ce42314ca784e2329a792d57f057d3c8686487bf0e562cca0f3c1e71d2d3c4e4818e389e171a249504de38ade378a782c45b05fe57c277fc22722353bc69b8832a9ddf09bc94490e09dbb0434a4c4e9f810a53ca563c6350c662b1a733d12b280a4f04152940d28d53976362832705921d0a72dc7572ba10ae615c8eba9cb33e6c7e292291e351b1619386c5064539463308e5108ca119a72bcad5156a23f4564476f8c4e1dbc2334e53804e31cc0694c438c6a18cc62142a7a9160a9c8f0491b9b1a246cb104e518ede17742f084dd22791f1e2f88d8c87330e643e34e4f964e323cb058cde9c734acc71c4e4d8bd63f6a707ce0f1fc10efe3d583bf0f61392632489489c8b) (ReplayFast.packedGroup 6 0x25be618964f16c125a66528b7f0cae1c9a4adc04f1ea9255e4ba8e529293121c4d749478c72275a0aec15d23e921c60c88870873b586c1ce493586b25872024c049195d141e3de85068b7b33f42de45638dba158a47fc48b232d235e2418e32911301cc4de44fb89f6222244dc2fd19ed21e62488de88d671acc6a148778296274a42fd1a105fa123499b8f9890a719846ff48478cc2571a410c48313390fae10883ea903b118c8a547f1880e24d23f7c039108d1f9e236853e8f8f12042418b608f27120452647278c6a1c9a3b8c63508de0f02398c46b0a7d1c9e237853e8757120462243a98c6e11b41e0418b87fe062a0b2c7f1113503ae0b28727075203ac55583ab16c114de39595a68757120c62186570cde231444180bd117242dc8b288bb11de31146188c25189a0df430094550fca2fa43b983f3082a4eb45d443a98e621c9c1d5848302ca199c6228aab0a6e18cc338964f08d611a445e8c3117d2309441487f507511d1e31b863316111cc60b287270756120c3a343ab82ca03ac5b043a986fa38e407e8cd103f61dcc0b983a9075623fc3b8472782ca30ea06cccdf138a038c06c87270e621fba3b2c2cd128d15be34b877302e61dc20b2c35b02c90e362b78b8682cb05943198c8482cb03aca148c8502ca323c3008c070cde0e3445d88ef1aea58c452e87a91a662c9a197c651222247340668f9082cb03aca14866f02ca0e34b1888bd0fea29742bd832e8d570d44603432f98fa1bf433387df022a31641978dcc871b03ac5bc432f88261dac6684165957e12040b286370c662b1c539892715622394b1f416581d62afc54285b902ca2b5455f80eb150a195c33788c51106120433387df2c7e045455a41658906195c33788b9216e090c4628883117623bcae9812104421ecc23787c30fca0cbc43b8765071a0592281c65712ad002640e800881ef157c90640eb81d603dc03985030f8d03de07581371a12140c07b8c4d155658f42b7450386b603ae28180f70cce1f6c0758c8f190a2c9c33888bb11de1ea207bc6ab01ee1e4c03987c7ac3229323c9c663026e25f4684963d0e8f2aac2ef8b0e8d570d6c07b461f8902177e23685368bbb15ec56140f781ee140a2b4c6510fbe509c6d486c10ad1140e2818a5c81ef198c4be8b2701ee19c445d882f190a17266ad8c0681ef03dc55f84431b7515be2378536833b29bc3d48aa8831711b4a9c40eb81d637b207bd3a91c7103ae331818b033a03dc075812f05ae092a0cec6630316067446e82d7025e0f5a2b4c0cf0e8d06760ce82348a1b340c6e0845503a6076427e940310a5140e039839d00e6586a269c1151bd50f863958c1e87b31e7c65243d7a17a11546ae9126873b587461d4389850e013402481fa86371944a22912722be3e42153c03f1a79077e17782f3008602e2083c2232b4501ce71c8073020e4e320a2c48d05fa265cb108de3293d041e71c8073020e33b40ef8e3900e6041c9fe82fd0cce198429187d71bce134c3db864d2b1205146d1850283bf041c0398e390cce46843eb8aed280e077c1e696110711077e71c8073091a0bf48dc888d293e1d5499885850bda265a083ce3900e6123417e8667020e46843eb87b7299a1c8400090db246a2082083ce3900e60bf4333824f0d521edc8d0810708465624139866107ad041e8d0810703be09ce000856f266d077e32487b70b0a123417e84671f22177c7d385c90ad246e20a4d12b03be5882055c6e30bb902861be9197267e25d40ee87e72615023e68a908880e709cc71c808f046e59040508f7100e617b4a3380ab1b6e3e940a482bd1fc102ae039827314550286047807304e638e433386610bda08dc05596410fae1edc32488d7129228ac55b894d0292073c05082a7058a08049648cf48157399c245831a81431274212842b12d212e405080ab040a1aac3e3431b839e399c4b783e1292e178a15cc2b9203a0aec75e42b985a20ae20a4c08f0be2135c330807310be05243e385dd039e52220a4c4d71c72023c6b282732ba2045c50f814909122932047c08f1c9a36da156c94d0b0109f6733866112de499c1ec85e6811f01cc71c808f12de1984733848b1b26127a047c07304e638e433387d70b0a1924515827d093a0ab426b894d0bd647941ee843726ba023c39e839d199909f62c28661063617ac8f2850d1e4609f2286d48b135a1b849a3431b8e2202fca4542ad8e2202fc25c427d982a02da056d5b713dd01ce0398e39270a02b20a4ccd3143d02b60a48e3900e6553c13e894d015909f694f95ba83bf44acafe414980e602b426b866109c60abc2c285eb129a17741568f271f9e48a47d240cf8f76540a056cdb700e702b423280731c72256c24f40ad88ca01cc6c5897080e738e4ab9807281471e4cac3407384fa02b4051807300ea52840a480cf227e048c54380d10d263e443a1407384fa028c0398ab7016a3e52039c27d014602b471c866705da0bcc55b87050ab6144c0ef87d7063601cc9d9431b80ce1984a50812317461f2cad241df89ae56ec7b48f5081470c6c55b80b5014602b413e8e39093e1154286851503be388c89d8cf483bf135c3308e5d129a528c8de81de8c2b453c69f83248a17266c384431b815a199c55b831b0a1617c47d48e230dd656f2285cab7129a38e4056849f0cce2adc18d87d708ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d247f485db8e5e0f822e8c0110ba2176c33387df1ac61cd408a86ee92bf10e45a18fb28e6b21f445d8c3328522dbc2598ae08bb7195c33387df1ac61adc08a85da8d6f195c61945db917222ec85b88ef22ca2c6c3d48c7a8ba30284008866728a61f7c6d290d704720bf434c45c98b922c9a2cec9bb164e257c589423988763ecc2ce840f23b9004605080110d6e06f649387b7091a127c11c93f7026206f41a145cd891a0c1625293a90fad08e611c91bd09f9033e45c88bb216e20bc8b289d280231cd40508011019e05f633888bb105e26b2067c48d05fa2e1c3db8a870ec9004639a80a10c66033c2e685a50cae052c59e8b01186622f441487f506c62bc414b84230d32116c181830524ee05f48e78795162607740ea801082fb104c2dc845b24ee473c3c681a70bb617443d781f903fa411480c86fd02fa34d22e6c633014216945228b3c819f195c39a80a10c661734067964f0cda22ec41789d2819f195c31980cf0f6e19b445d88bd105e1fd46ad89bb06fa10744f788ff045257d400281dd27c127be20e837d06060c1403f8d1b10f207740ea879500230044013407f883a0df42468b9b08361bfc3d787b10f1a1dcc8ab80212512546c15081d500fd033e32b86330cda22ec41780ce8b9b195c050848d0c660bf44f785cd0f6e19b44bf8a87a34229ce98794cd0e421cf400090db23360b2c09889a68b9b02844f786330b99298eb278c5293df26dc4f78a45827216a24f7c6571a9e31a24ddcdbd1ab62fd24bfc8b9117642dc417916512b736f462a494d81aa217a39ac7bd0d6f0284318c6672aed142e3bc93b4895f4ddc44243078a7a14747c840eb99fa27f2067cd5b183d02860508c4501d6028418384f90c6a033c53285fd00e612bc89b931289f318dc59944af96fe16f465243d1996a1e7a183c30701d6033c050866114ca58c439a8b7e860f033c050807314ca305c599818fac1a50aa067c0a1188a03ac67e80a1095e2b245bf86350c6e17f4318866101d62ccc6528223284a44449d48927031e1edc06791bd02e60c1c62f84fd0826597c638848b03ba119c4a6920d07a232544ad87950a161ada257c0eb19fa02845bf80a11592195cb2795fb095e028463880eb014215ec64a8ca50dfa13e459993a906a2305a27cc66d117a1fd445d882f034e353c62f841d06fa00843c687af0f56106c0f78773179a08bc9d68477182d12be32b866d117657ecaec8121023e23bc3cf882f0296028427c89bb17f212bc17b8b1689f3028407588ef28164d9462f40f7825213e2050c97f06d225fc4f780f701422914525497f93de03dc03980a101d628b45f395370e562bcc33888bb11de502c8bb836f17b21dcc5c484290b0a192c0d0897f2bf127be05080f706ba27bc5358a45996a4f924f7c0731479275e53593e51479037e06f95f692fb01cc4be499d970e4f945aa4995989a4f945f448fba6862c3a411c6570c66395cb278c7b11fa31523b2c9d715091ce65c3956f16c91aa65c3888516c9173656a964f18f5169658d964f14e9067e6ad89e317e906764778c4d161e4f94a058be92686309207bc6a9033e03ac2e68cfd014218cc2d28765033a1224afd8cd3034e045c3308e671be2481c07b45a58b4a129a0cec671117623bc319896f03391aa607585cd238d067e2e686a901d6119405084a71a8216140cf82f7020e1d242ac827d9fd21d6c7f6419f81d633f405087650c66028433888bb11de067c2448cd3022e57ec0d386570b9a03ac39c92071be2395cb27827c8e7319842448cd3022e1ce407b912b1be11d9633888bb0ddf23bc57087a9170d1aa6aa780ea8b9b028435445a59b6610da0dec559020d068e395872f16a5067e319819d1606278c3d48c22814326540508ab6831f1edc083852b0c92088c06784db09ba0b1c3b240a18cc226543db86330ce222ec324858511420284858810712b606340cf91110a3a14ac01380d509ba14f439096130b4a1e0c71b8f232bfe156488284a91e9a3e5a050c0eb19fa06f43db8633155625bc4ce8b0f0916278c612935d0f0e338420e87210e7a063c0d18001014106f647d89950c9203ac67e86610f6e18cc2dc81bd1046045489287cf0e421dfc0008f91264615642ad85cd1be21bbc39c89d795c226f64f18b648e73122439c4823932a208c8e4855922da26247c848238b7203ac4ca8cfd037a19c445d882f0b0a18cc411964f0912334c7d0827d093e26f424589d39636356c5fe427d84fa108c2148b1b13c631524dec49f08a611542458b1b1cce278c9d88c54904719c445f87f716f62b844f18b6526ba4d943908b6f000226e42038f9106ae156c5a584291e2906f633888bd0fea22fc3fb88bb105e19243198ac3150a29d449986fd0912334caf28121023e26e439087d326ba1dcc55a87ab0f6228d499d80e3037a05e441149b98dfa0cd43b048fb932a16140758cfd0c6623ec3248aab12de2c3c4f18c250f0e0df420e938e91f726546c48f9111f615647ea48fb8eb61d741998fd31fa223ec7cd49b3a6ca30924d7c413137126b65aa8d5b15c126562bd8073132a29341b48be8932b15ec4ca80730c6626b4b188351147926b61ae8a1e932b19c445d882f0af601cc31980eb132a25f41ae8be928562c3a4cecb6117d22c3c32b844092fb282cb078a3c81cb298c50580e51479) (ReplayFast.packedGroup 6 0x164c4b780a105ee23fe1a88b548b272e04b278c74860b58d43198667060a55cc47f8669117a20a42c9938d23420fcc3eb942502e6558c4b34593ac6a18cc47f8669117a20a445d88ef0b2650940b9892712cf2d544a6c3631695249e0d580a103f2106c5d445938c66164c4ce48ff98320d8c5e84869a1a242c23b6c13503a10c162458304819f033c3b6865519fa2c9c67d88bb1a9e23bc62c87a90886323a3b6c0cf00220f8a067c633002258d43b6866d019e22e445d8b2716f215a485b882f11de370cb2787a90b92045c63685a9191d033eb1a8869019e16964088b6e819f18cc33688bb105e372c05085a5019e25fc21e896f129a08c2434d63510d24d943b248698c6619b445d88ef105e22e485b86671b9602846e1843d022e38044348b3d161e16a48d093651602108c1b18bb290d318cc2208dbd10d226cc2d4936517e921a663489b718991db6b1a863319122ce45c08c33117222ec85b882f22ca36f463a936518c51cc63b987f08e33092c4b3815e8bb704d4a7b8dbe8baf1e445b74593814226522c5cf63035e06ac5b7456996f230ec0508c8889f3114c69243e399fa3222197c2b716dd02862448dca802300440508ac8854f11fc63840a1854e0d8405080730b16088c008832f07c5028605080250b26162c0088569083213e49d485d708d611a44938bee8baf175c24d887b216e31c46858b7e8baf11fc2418b688ad3162c1b080a10cce15a427c459386c20044642458b8b26162c00885d7141201cc1b28afa8baf00442c980a10a2a093c5bf459386c2162c0398011014229645ff8b1f0c6e50ac41788bb049e135c5b941a59dfe06922c5c58b014200441b08593190a17461b38c168b27125409a94dd03b2074c0d38d0905fa0b2c19f949f051243846428c711716317a2c5c361002232145998b7f0a2b120c20c885c89f30d8400883e289af195c33643e3990a2dfc241896886c300441b08ac8871b021420181fc86c302841278361071a0d84039801106d2305a1c6c01114c90d860088b7f0cce028400883610b9a195c338831b117242dc8b28c7086c300445bf801109f2028432b8f871666353c4db8c5e86970c3c88e879e863755cc60b836317990c1e0b9878719c10b661ff8868854f093c05040118142093c00840a388de59b2008c0a300222a12120d1a105fa217c36290f11de210dc3a182d90e32243a0eac1172ab5028e00881d50146075432b80110c66028455f8c332ba622ec4628117105e23bc441853706ce2b5454f85a905fa2ae46958ab5048229d407e90e106da2a42120d06106da03548708a9083ab00440ea807313fa07761b48a9e83ab195c3198c33117620bc45081d5153e18046ad872f15aa29d4000911101aa0c1a0eac0a105fa195c61988bb11de20bc24686330cce173453a87a915aa291455c84872c9a334c0d38117237207542c581dd0ece1db41a586a283bb19842f384dd0ace15747c841d5911a46e437582fd091a164c5d180d5146a2ad4a6691a0814701cc55f89fd06ca2a7a03fc4292a5d0046338801100e601fc051819f86d22d52051c07f0022287a03fc8b9216e004403980a10cce195c8b280a300fe1f7c6d281d50636067a03fc0a3117242dc32b9165002201cc03f81dd06d22ff20eec0a100e6195c45c90b722ca067c0ee836906de2e6a0eec6510f6e088c246842307be0a5c0ee81170aca09041a081a72aad077614b86610686556c2ac85d6833f01cc19686670fae1d244d685db2122160427184d70a2a42047728563010a40fc14b8bd72cca2e6a03fc0a3117242dc32b9165117620bc008807301420cb4333811103aa1f5c3db80e5019e33ac2c084e309ae3bdc2b18ef3052e01fc6ad836115e101fe45e87f5117620bc580819f00fe23fa0eac07302220e32051c01100e618cc398801112fa088c050848d0ba21edc45c90b70cae45940398a57147a0d8c5158423052e028c1ef8795144607540ee83e308ce270c181899b004e0a9c1794a23852e108c2468d1b2ab6116c1a0856b1f210f7e14b941907d2069c51183de92fb00444be49d78922465a398c65714ba28f42418730935b31ec3008bfc8ba322ec477807313ad1676505836516010e360728f00802319c44628883002226b42e8859d11ae02f45b289270719298e17e8900871b235c1c64011802217445bc49ad935a19c24f7ceff0d0926b645d88ef0ba2167400880a10cce15a44ce849104460bf407e890121e2269c18e812b02620e0c69380268d6f04ac09880268ba318cc32b866d0b3a174432b88b9216e45944628883117623bc00886330d6e120c29b8367017a26b45fd892717d526b645d88ef0cae22e485b91650c6614dc46288830142199c17e80fd120243c44d6865113de45ac66849ef890602f432b90b722ca31524d6c483017a298c1b690e117751ade2e888b90022195c85b916518d9174635b8667014200442ce85d10ad2195c24188b9216e091408b89a70c6626b22e8c59d0022174405086670ad3088c09c85a90ad117462ce801101421adc45d88ef0ba126b629f872708d6307a4d3c49104460bf407e8d5913ca1cd636289a6859b0a8416645d18922088c6478d7527ca301c17e8d0d1afa24022cec5d10b3a05f21a5c61b06951bbe1b38af48b3b174400886670c661f7c35b88bb118a20bc441859d022a)) (q (ReplayFast.packedGroup 6 0x1540b886550cda22e446290b710ca220cb158175033a282c5708b0f16360bf424a813507fe11fc0d7833f2a720a249f9419d8cda22ec417846d046203540ce87e708fa11fcb1e88d714ae0bf409a822526ba466c39a419d88da19b445d819d08fe58f487e8c7a833b19b446288831176126c20a83ff019e31ea0bac6550cda22e4432848102ea10fc23689f1163505d6240853e82e32ce44f385de80ab264402a86550cda22ec417817108fe256c58d41718cda231444180bd078211b4589405593ce0dea01bc38d006e015424c844281b34cdc86b40558c66195433688b9216e58ac1a988bb11de0df402a8ae1161e2cf46ef846f0f8a1c8423140558c66195433688b9216e58ac1a988bb06fa1264333805507220364a298dde81b30df462682511751015623686330caa19b445d882f0462035445c90b72c560d4c1be844700aa0bf46908dde80ab18cc32a866d117622e485b962b06a623144418415088e11b4417823101aa4cdc24d844b08fa42bc0ba8173043e22f43fa88ef189a26840ce95cf0f8a0f143ba853104f225b495482ff0b06075c0b8805501b21e3c37c87ae888f2e1c87e8b6086a719b445e87f510520df42408353088e1edc3f38ae115e2124c716826f083e15bc9d6444786a6120422387271679111e33688bb105e11b485783c102e60fcc1d6826f1f090e461be8ae1170e2d2c128c41f1a4900de1be8a67167214545c084930c3e311c17e8ddf026a00dc67b833f0c420e4412886eb26610e361c68633088e195433688bb105e15a41c686330caa19b445d882f0a7a22e485b962b0cce1d9409a889b06da2eca2b4ca51288e282a29ecc25288e2c3a223c63314ce318c59c837b188e36f42a58135106e16a447c956f19550e36319848106f6195433688c5110602f43f38b1286f7318c6fb8b3883ff116c1d840cf91de11bcae787c507821dcc39083f319ca42d45744049819e0124008943d06f6110c0248c59019e29743198011151250f433588bb105e374c1bd88bd0fea20a433387df082636a40ff87730fe22014636437b8c6619ac45d88ef105e323c727956f1b6631620ffc56916f107ee0b9956283ef1fd497c41d59466356c5034049819e0122031c78d07bd01260248db303ed012600881f7019607540ff80630b7a18cc0fd80490b26067a0fdc36917e901261b7837b0826067c21186330caa19ac45e8829117242dc72081ab2ac607f40b98369010207ec5f4804928450dee1b48b9a865f06ac0fe406380220cbc3198062865f19543cd82b7135907560ff8a3d002207dc06586550c6619a41b18a2b117242dc3008a6b2222546400e8351149a16f450f962f03c2370c21181d485871edc3288cc083ff07dc31982c303fe0cbc1c687b70ca2111c24790b129560dea223c4470852373a1c6c32f0cce1f5c6a08781088d0cbe00880cb091626dcab98019071907fe1b781fe858700440fb80cb03fe18cc29e87b70ca20b0c3cd8cc5065e164e32a866d117a20a4b278c55082615a6a749562858719443db848b1982032c319836f2ae6195433688b9216e2d2c161838c8a7b18cc32a866d117623bc33387d700c6208c94f86a8888f2d2cb278bbc871b2ea40508b4a863306bc1c640638caa19b445d88ef117a20a40319573176a24a45eb42c38632370a031c0850836018c0fe81ab0d5107fe319801103ee032c32a866d088e07fc53595731456106c161444781960c7e4088a568633045c1c242c3917a444408187b70fea088c37f87af0f621e443b98a572c26122c18f83570d4629341c18349070907fe4948db314a107de00881ff03ee0b0c182960f183233eca9b88b91176307c432882f0f0e331ca5e843d087e05cc4f88ce113a50b0e161830586d22c02161c6332c1a26ea0fbc63303fe222432a866b117a20a445d882f1172219416181f7060a0dbc2238b1b15e20c644cc4447998e52f421e843f02e627c45de8d41085224da18ccd41085205cc49b43058c66195433588bd105222ec41788b9115221941b7830516262c6c1bb8413035e1e441e489f1295e171424288cc860b331c713843d087e27c462a41f7858618cc0ff88890caa19ac45e87f5105222ec4178011060a10741be8319088e35040fb8f052761111e578830729790c6604294df083605cc0fe8ce1034e1dccacf8020860b122c333836f27b22eca161c63303fe222432a866b117620bc33387d7058635041b78f2485870b0c59e892916250b0ea618f5883ff18cc0088a0b14ce33ec45d882f11de356c51e87a914d6282c0088a6719f622ec4178dbd14a222f43fa8829117221940ff8a57035e1e4420383c903fa1ebc04082c30dea257451541ff8022299c5058cfb117620bc6de8a5103fe1edc716841d136e3c1452681f706ae28aa0ffca1f2c5e02844db8a4c80c707fc0fe8173034e018a0fbc3a31a81033e067830503ee093c61d82f70d5507de00880cf060a50f464486330cd222f441488bb10b222e485b856916f2372cb278dc3088e10f463681172cda269c6478c070e5e06ac888942501aa05cc18c956303ee0d8c13183f30102508c5e1430599fa18cc00886672c6a0c142c98669117222ec45488a111de249c2e691a107e6259c5b78b55133a06bc397911101aa14f43c894da92cf18cc33488bd1052558cb278173284a26b2493c633060a) (q (ReplayFast.packedGroup 6 0xf3c63345d986da2f522c9c2972a0e226c21385928ba3026401345cd86fa4d022d8c56f194254422b7c0550a7e15a49d48b3b0c7615ba2c9c131025637bc013456fa7522cec522813918f2559420090e306da03542a58bd48ad30d6c625454b815e057a29fc3671839061e0c38197004d14f60d394848a631924239933b046205cc06a85b10f9243c2269c607048512a6137842d1ec1116e1b6835b1749112e17f812c888f1154229842d27610bee28f87510e4a0bec38b443d8802252221cc0090301095e12b825910dd1026112863f0ab611948e043fd84f2009a1cfc35b06a22a520b4d1a105fa12343519111288a50940b4839f165a31ca1ecc3d907fa45221ecca8b08122ab21e7d3a7078e1c841f986e8878f09bc8708eef19921a5a1cec72126f9077e17e82f90ede0a8c1508c73174643c202acad300aa077c2be84ab0739097e32e8e2483bf077c12f8abe878b18ec830425f86ce2a7a0efc1df157e0dc44fe41dfa776015412f857903bd0b3e39e86bb0fa508361ac89fc83bf0b3c2be8ac30cfa0bf430a83c703be0434a4c83c50951077e17e83230d2a18541e284a9017e176410682e905ca077a1e3c2fd0c2a190c1e343c98876275c21c43c7878e1f4c38f82c6878f1f2488b8ba2878b1d543788e2e85f30bf42488d2884bf097c167c57d05f1097e02a85790c86097c3aa8fed0eba3f84388958509a5097e17e8da5224a1cdc3e787b717460b3c6fe825e85f30be41d7caa306e227e217cc35b06ba27ea02acad315920be456a8055075e4e2c0b98639153e0d44555848d23420fcc1b18a912ae642cc55c93db15690ebe54f897314e9015656480550afa0e76555824186ba27f202acad50c7215f4139839d23420fcc02a824105664e2c4fb8173075e29ec3bc93c714fa0dbcab98a76875f468417e848d1b5648d44a88a768483093c536405595aa15f41ce91a104e60bf4246872b2a6e25144fb80d52cc243c4120805506450e762be827305fa123456a938d13fa54dc53a938b093e0ebc1ce883b11de55bc1b78ab51b562a421d7d57306de2a421cec23d15723824567867d08ca119c91a93f51ca10e46778845b1be50c6e0b1890485f30be45698abf06e20d9c4fe93bb153d0c1e639913885f30be455f8ac914ea2b544b99537153e27f41ad8aab05fa0db434c8a9085f30be45698abf06e227f49c3835b15550be656482f915aa2afc53a83670e562a7c4a2835b06da0354555910f15210be655f8a7515aa235c6bc82a8854f0fe411dc3911b7907ee1ce85ff2c9d06763c888e080c718d4ad34019806e004464f865500323214031819d18e20a9c1ff837114ca0ea459993a90ba1067601b81fb1666004464f8019190a018c0ce837103a229920fdc0370022327c00c8063190a18dc67d846d117620bc1178dbd06da05cc62f8bcd0f0e0be20cecb7f1246145462f819d1665018e6428655194a11bc11d88b91176231485b88ef110658ac1ec946306b60db45bf8c1718e23114aba8bcc8033004401b801918e2204464f40198916004401b801900c62dfc0fd82c3166507ee01b80110032018c5bf82250f6e122c64f863719f622ec4178dbd075e317a031cc9f060e2ccc0d5848b0caa07ec2ff831b14ca19c445c836f216e22a45e68e410b82108c0318c4486374ea418d41fb993e0c1c59986512bde028445e8c451052468485883f303f50c1e31b8cfb1b9622ec21e882f1b7a08bc1838c5e8033122c0088037193e329431a95ef117620bc47783d9182e0f145bf801916663c84a5f8dbd0ee605cc6708c5e878b18d4af788bb11de22e485b81ab1a0a02843fd843d188a045c3e2872121fa118c1c28b32875f10741be8e2d26ba1e1c38e83af063a450a1cec4870f22341a1c8c17b13c10b760d781ab16cd074630882dd03a10e360d78791078d0dee1ff83c886a70e745ef431186ce2d3217cc41f27990b6e1be81708513120405e4251883a4a9a0d0c08529ad06761be81a12252471420f873282eb06bc0d58a1482e323bc417921c80ab0f3c18e40498606275a01bc04906e200dc024801100aa05c46d98175033a264431982510caa0f0412788d684a3279c63a849b10f642dc6858c6082eb06744c886332c7a05d432a83c0833b11ac2348bf482eb58f463a8c1918c6311c1bb846b02ea34ac17c860882e318cc0b8819d093234cc5448a570caa0ffc33683c1117210fc43289f082e306744c88170833b11f423f963d11ae295c17e813501fa176c19f8a6305b6057a0b8c63302e219541e0846f08d231a49d48a5082e30bdc53340558022012401b80550c6605c432a866d117242dcb15819d03af0d9c51e419d833a1db41b38b54833b565c5aa834d16c105c602a8a67183205c4acb854a82e305c423586330a7d05d62358633108614fa02acdb300aa18cc32a866d117242dcb1588bb11de088c0ba849105fa067450f8a512ade29ac351838306da28ac6aa8311113506769d489a7026a1ce20bac0550c66195433688c511060bdc52887930179015653380fd02e205d402a912918c505d6421854b026a269a0b8d5972c69015605e8881114a30ca01bc04906e200440248055006e0d9c58040558092004401b80550c66195433688bb105e126433389bb272e012431986550cda22ec4178d5b11de14dc60f405586ce306201bc633006e) (ReplayFast.packedGroup 6 0x30e431a830f2c9e22ec61388ef06fa381458390c91a4a05c44e28773083e0e943908b9f2a021bfc26295ac81ff110c07f874b06220ebc28a8af306962c323a5cb5917ba0d2c61c43af86ce2a4a063c667003e0d4c03980c70fc2134c1d785730031031e6d993910f0a00645528a7913f22494537401f818e007c3a58c3b1aca43143ba474b803e031c3a58cfd18751d2e0638c250e96031c3e747cb8f962c323e7c71715561f3c41a8a4d063319c445e88291176222433393910fae3504587831906fa10746928c4c863330c418c8ba88f9f29346d98671117620bc587943317d11f2e1e88af28f272f9c6088b0c8f0b2a8c01b8c348efb2c3c526943117d11d2e063801f18751aae34a9534818f1aac67e80c6856f1e6c15b8c54818f031c00f8c588d0f215c34346ab818e1aaa391c83500311aae1ae8a508d1f1994459868f29b116f608a819b085a24da2c1c6350da219bc39088bb101e4d4a22dc1af0f221702096cb8f2cca2f02063c01f018e116c67e85690cce31b4ae28dc10f3632243c887df2136082409686aa88b7031c00f94cb08b514863c88a5688b70d7452e40c7803e031c22d8cfd0a4236cc5384521803203fc593445b818e007c2908583091e116c1618a7488b7160c29085bd08b5185e2b98b2a8b7b006441a85bc8b07110c290c521157e14845938019191e0f447028c0686c30d8432790b1130a449a290c6670fae4a7a22dc35d14150906477882f08f6337ca5f87c501aa05cc390874a818f031c00f8241003233f455f42418aee031e06380190481031e00f845b0a46199431b8647018e1edc3c38115127e33ec45d882f0a4211dca19822f14ba05cc2478ce1131914863c390eb06ba28f210fc573181d031e31b845b13be33ec45d882f11de185c32a86650a5e087c112877d0f6611ec66f94bf0f8a00cc391846522a2160c95480c70a42201c1ae80e88efb0d7453546178f3e1954a188a6a803f0d6c00f8c24838b4e949ba8abb030a185c0e2401f803e0d6c2bb87170ad257143bac79b000630c43c88c468edb30643c88bfc8ecb327c3c88c708ad3124c1be943b0842071c67986110ad104b6681812d08a658da3a8c0191591007e1ad8c25003e1d1e1ad8a4c8e7336c4031401f86b6007cb0c88890e720d1c24c8667035a1d1caf788bb105e2c3c9af8c448e73586424c8667035a1c5e00c8aaa85b750bc9af401f86b6586444482db161e007c38b8aaa85b733ec45d88c511060dac2598c4d175230c413782da8e6b1edc5ca4733803227f238bce050031033e4e780ce8df316ec7e745a98a4614fe232810689a7199c2fd8fda88b708942a34447967a307ca198a6a874717b47d1439b8c8e232a14fc7d7047d0926007800b03d106f602784ca834b15dc0d281bd0f6e092414f82fd23421234539429f834a04540de8249034a498c214839b06fe0a7a1cdc42927621154859429fa6ba1e1c1d193ad05960e0404d8ba3053e4f3a145c7b70b52435c098855c8473116c11c42498fbe04540d24239986e0d5c5df41a598ce0a2c0de823927520e6c59d853f0492123417e8ca318f218ec1bb81a513610e6e1248a4503790926633828b049214fc0de82392752312c59d8ca318f2534c31d8cfd06ee2cec2398b851b7a06a441690b709a6570a124c239189655cc3a841a5851636f4418886302f611cc0f581bd0f6e54c41cd82630ee60c8c192864901f20694a78423984920a2c0f58d63037a0a2c0f585a9025604c43ef855d04720be41658ca7004d0f1609c83e50685092664683c5051607ac55986f916760a2c63382490c76328a124cdf708fa12045ae8249034e08ea1e2c48305161be46518c670bb62cea145c57705150a76213829d24ed0a2e1458cfd07890a2e38b8055037a0f1439993fd085643dc62584a7088e0a2a399c1bd170a1cd407c80ed18f2319c32487390fa631e43998acb0bda1614330962123fe136c3bd4739837a319c32480f901da08fc3e48733159617b42c294f1132e0b4a39ac1bd0e721cd496390f1085e498a3a8c35717a91ce642f842b1896129c1d1828a8e6b31e439a81bd266e08fc3e587c90af617b42c2936b1f211cd6633873387f6548c6548ddb10ca15ec46f89db19351c5e02a8717255a323238bc57709320f1237cd3a903791bc610986a9815e533a34bc80d11b21df2335c12b0f0919a61c1818925a118861a68c4a849304dc124461f8af61c42304d3b7093d0f3e05883ce8a7f0fe433441bd837a33f429f41bd837a3072145cbd5051631e20dec1bd0c4214fca038608837b30745c2853f0c4206f46d58608837b187c29f86210aee328c6338ad318f206a467f8ca9037a2cec31d82a68cd3104c628462186a2312a30fc53f2ae618261b18bd48a7f14fc64646078f3626ac63c45df8832357a1c4c65127d60e222edc63b1bed152e09680a50a9516c62f6821a8adf05cc3b986492ae115a609480af030e084a1e2c3c5194504d617e8134838b03f409788dd038a255a099c133004d06fe07682cb1596026410d412d9a06370422a81bf038a12fc165812c8a97370409b81bf038a1256165815e878b0f1464643cf8bee08721e2c0550ade16c4656856905fa0f145c281359b7e006c24a8135037e07142ed82cb0a950f162378e0111f2220c47b87f9090617642c98c7905ee2cec1e28d2b01aa)))) (q (q (ReplayFast.packedGroup 6 0xd9c5104049845201220a0d1e1291601e40f482ab001e4b8209dc13b02820e921e4c5c9190907560ea8a5886372e3c5c684b315c50c3e52a943117f50a2e18d838b03f60c3c33387cb051626dc3ed89b728a6458a187c38b03f60c6c333830f079226dca29827321ad0f2618d88890efa0e9e00c831b071607ec17e86090cce0e9c3eb938d0e2e0f24444807328a6162c6d289d687931c5c333838b03f60c6c00c83a70fae4e3417e8101266e4384191806713ae0f246d98fb30832385432b964f0cda31ac4498b148e2f199c1c581fb0c120c6c00c83a70fae4e3417e871711121954a298da513ae2de45c388d70e4d1c5e1c581fb0c120c6c9c682fd02024cdc870832300ce275c4af43a785fa06b48758741074e4682354cae1143e50ac5aa4537962a1c8c5fb431b8c121c5c3f38019158e0c6c32a95ef117623bc3e786a906ce2a7429b8a9686370064008831b158a2a6456686570c011f9e22187cfa6ca1f2e38b801900221f0e3be8ace8e9718dc34f8aea81df0c0c095852701de034a38bc577061d134e2a389de861f0c3caae857309a5162e0f18d7b0ef90c3e333874b0c124d9438b893f03c60c3c2c547178cce1c5c3eb44b7896e2cfa2c5c58b0ef91e4e33085231c891e16a9988ba8d6b1ad4a59477d8b721e6c8da8002816f01bc05b474ba72e1f6a391c4770c6e08ba382c41f2ab51c063828707057d18261c5824f03f509e60dd960683f709e49b281fb006e06dc00f8db3150a29d431b84892bca06ec55c4451a26e38220fdc03704f206dc00f81fa873f0dd422841fb8cce0e7c0fd848b083a18249e687870fae34da0fdc39f1b66028431b81fb16350e7e9b285b90cce078c3cd839f0fae2dbc0d787911f010e7e00c939111fd09e601b81b7003e09e4221839f06b629fc4958abd122a36cc1888a70873f0d6c00c87231c2a0284af78b7715b222ec45f847b105e23bc44f822f04621f143e1817301aa1c843b983292a022d1425d84c516e2022c38084f284f300dc0db801f08860e7c6d9827906b6385213cc0a104f11aa654a9665157918260b984890caa16e405081ab0bfe354468383f30f1a4c2cb149156861b00645674037861a14e433386a9006e10ac25387d7087310ac3044037806e22242bb84388d5306dc29c8351183100de29780368a730c3429c86670d5114e600886670a72004438bc52326ba58447c845d1814a1742354ce492c8914e63eb955c896f1e7c5a44037806e2b3a21cc01915890f4623d865719a65794336911f01fd0ec648c80fe875f066c2f6918e875b18d431b8ade863700645404319814a009a186c1b707a236cc186831906b6195c5908443190e11ecb36857718fd0c4631b84890cae5794669866d00be047c45d88ef06210c661e884430cce1f842bb894f00210c464538538861b007c0db835b16f109e61ad8351169d06fe2a38a88836f028c61240cf890e195c31a866d2bca334c45d81b7105e14e40628cde8147028c067842b063218d400f8b610cae0c340cd8311255a43dc229847d075a0ec43ba82790ee64b742f681bf042e4b1c0d387211072090a188c42b03364ca487b877508a617b435490c6861b028c18c80cf061a08dc44486352bde22ec21588fa861b007c0518319019e2d842158237061a2bcc23d8a2d0336195c31a866d117222ec85b882f11de349466387c306fa2f843b983110c8e55c2186cb6108560c6c23c8657044218d43d9866d286222ec41788ef1a4a08c43e2837506fa0c3452084870fd90c6e11b8b610cae18d4501866d046e22e485b8e2a81ff017c18d822e819f007c0518319046e0ebc5b0814b0cae18d433688bb118a20bc477888301fe10e4241846f2b9e0db4b3180ce88731ef433387e10c6a2c1c23d8231045e1ea406a8173186a12a42bf89f3173d03fe32b86350cda22ec477879f105e1ef407f8af312f611bcae984b70462017c0628538875f2d841d786570c6a19b445c90b711760d4c444843908424e8c9a187731a9a2c1a21cc8891c1201cc5828a49113a309a1d7c3af16c10f464448352875f195c31a866d117623bc0c987bd075e10849e687732b9e45dc07f872b106a30d21d7c6570c6a19b445d88ef0f3e22e485b87bd075e20d44448e09184e14dc61443af8cae03fc1b88a2c86330c6405143a5830e087218ccc4d1c924e643ba43118cae2924a188be31c122f6a0b8c0330871028e0518c2481ff30e431a912d0f3e2f72063c1bb2c99028e00f80a31556031c2bb8018818f1c5c1d280c701fe222432a8171062229bc5548cfb2c9222e445d8773216e20bc70494bf154205cc670431182e2031c1d280ff00e622240d5831109160df420e90b30ce222ec45e88290632349450181a115c90c6652581a1174d0c460d5866703c63d8c187c5730bf505c606383a501fe29e418c8a1081ff03fc32b8311075e18d4187964f117605c41be841d1a4a1f2a1d7c79314950e960638e0501fe195c5f4966518990c465499665155107ee0d581fa82e330bc1a58bda81ff2d7c1e88b4c818f2d846d993910cae1df2051c01f018e110c07f80110f0a00645538aa9154a195405140ff8cce110c3f080ff02e2381455583110cae120c28a872716190c466d28b5f08323ecc18886550a8e2d6a188c72708fe0db45ab841f168105c607f81010cce110c3f08b591546) (ReplayFast.packedGroup 6 0x195433688bb105e028c24495e5036622e46698121023e0084070828b03d605041a68b272aa603fcb0f9639139605c20a0c48907160a2c0f58b012aa603fc1178231131e05c2010c38b051608dc070801d006e16e401086350c6e4ca40a0402187160a2c215801d014612240cd95e5034e008416886f080430e2c00e803701461224af281a7051608dc07085b903d608649d180212496337210cc4892bca06ecb188a5504ae24441e840e181c20e2c145823706064e6400e80a3006e16e431b82ab069a0902070c38b051608dc1819399003a028c24480370caa16e40f58cd30cda579408f88b9117606ec85b882f04320d3458a85372c72038413a4219851608dc9cc821915ed0c0e21c828a85a3114c24f4295852a590489b8e40852b122432a95e5037609de1da8bfc84af1224af296310376281210cc38b003a00dc05184890c6e57940dd8bfc803b08641b3801d0516093c9fe8b788433007414a41419632114459b40df905e03fa00ec28b046e050410c801d27320d9c06f836d15c5037e06f865707160a2c0f5866d01be57a445c88bb118a42dc4178883215a09dcb0084171731007610c836704320a2c11b801d02824ff412b42778906195c07f84ee84af195c12b866d0c6e2bdc1d28afc84330a2c11b93fd0cae08649cc8e150cde0a2c9fe82192732301c45d88ef0689086600e828b046e4ff432b830f055618dc10c827685572c542288b208433199c10c828a84eb0914121805f02c6060440c87e3136a06ec4e3401d82820a2c11b93fd1c920ebc00e836701be135c12bc8c511060db418d401d8516007411b93fd1c9205040a58657033609d4155879f11ee229416840ffa16e1ecc110824504ae03fa155ce150b0a17b45928c6b1782110437f866f080a320c45e92530fea1daa13acbf715f230144c180ce82830e2c145801d046e4ff43338141043209d41bf83670cae07ac06f866d118a220c1a381d5055509d6216837d052e541c0e58275004e04ac1818cf686ff385432b830f04ef19bc45d827711de1e7c64381bb18d50c3e5fb8451180108669fe939682830a2c00e80af085a08dc32b819b0bda39240a08219034e0c3c8568367216e21ec277834795fe12cc5fd430f85164ff411b8e4904ee195c18742778cae22e445d90b711de42b4121848718d62c544538bf6803b0a2c11b801c83ff08dc145401d8516007421681ff0cae199c13b837f0932514c1c08e9d13be0d1c1be8491052e21e41f3878d034e42b441e95ef115a543a1c0cb310cdd0dfe13b81ff05a3195c1684347abde18d431b845116310b46168830f9c2a19ba13bc28b003a10b40ff8657033622e445d90b704ee120c8568245034e085c08b85ed0e0a277c704830f17f909de45d88ef03fe09dc1a2c2d1068d0c3e4778345114e0c3a1a2c79f163109de1688c0683ff1e1c145819b003a10b48f38d1f258207fc229838106fe09dc1a243b594ae50c458d434587ca0d241a243b388fe2db21d8c3d304250d7e1f08c16868f1e7c64742ab95fa09062288af6828312440a041d5890611ec3d98657044219b4ae995e5117620bc1d84141852e24ba040c6570cda22ec11087b308f624641e8401d8516007404087b70282066c9ae878726b20ed4a2c83b30422114c1bf85b328fa01141a4414186fa108415540df8c6a18dc57f40819b66020406f801d049e050416896410cae19b445d88ef105e0e2c14581eb140e296c48981d521920f443b984870482108452941418516066cb208a1d13fe283c50b897308562864a67845f028222ec67d8346828323bc1208773028102066d980df003a093c1688080868f3a744ef42d1a7fa0a2a14ac24f16a90206145819b010238541688657052a19b445d88bf11de227c1a384790c0250c4b1d87c5163e2bac3b9872122d2340458e95010e0627a21a3c6570cda22ec477882f07160a2c0f5898315f20f44a6190c9090e2ffc3b995e308420902168cb4f15b250a4a1842ab825a533a14acb25286230120a0d0c92c762b5a06fcdb301be59040a08657055619b445d882f11de105c5148a010e7228820a0c24f143d037e14a82d113be126400e828b0282194c06f85ed0b0a3c8c3238e3f182a02ea06fc24f0cce044406f87db1e010b4632a8141052b22741b5836515c5050612783ad0cda0a5445d40df81be2b6c5a8401d85160504724801c8557195c33688c511060aac3f29616803b0504145801d0856199c4aa4295905e1aa20a0c01d049e0a54145834708562a2432a842107e60d7c0a082d108a2578a168c2d1074b382441e88ad1a1d050632a81412c2a289a1afc42b14190a561c5828b003a10ac5448421065a199c3ed879b1d42000c0f58fdb1c42083c7b58f5702c601642dd802d1f9e490c7d283c30db64c0c14a42d186d60d7c51841418caa1a7c24195e5078206ec0a042ab8cae120c1e0836b2b99064e0dd8820830f012c9e1414188d62e32096c37d039601240c3401d8516431c127828b025a0074724819b26ba1e1c10983b504924ffa00ec12d049e0a2c33381412572064ca009519003a084c0f485f10b010506096824f0516066c2f685f70426277c38881410caa1a4433688b9117642dc47784b71c122eec5c688a715d104b614593990516124412786670b9a128c33387e11d423ecc50682d10cae1d2c09695d302a2)) (q (ReplayFast.packedGroup 6 0xd5c57843a7801215dc9d48b32874b002401293a908722c4a1cfc00927fa4ea4589438f80124ea42a58ae0838b4ea467e8ae0804b08dc593838f038a00946a28b3c804b0094004865708d20bf41308b3318661a7446241c5838a2b821c7c38f074a0e7c32b8c33117623bc6c28b3c874b110c589439f8aee2cca1c7c00900422b820e2c009038a04d406b405f80be0e6a096c42102590d36248941483bf088c0ef421f8cc6087a18dc65f0a1d0c2e241831a860716e429c42f9803615a2162c22705f10aae0db8c2084430c2411042a383d60e9a0fdc38b03f50a561c5803681470e2c051427781da112a00cc1eb003109963c186ca848317ac35740f5885e03d2117c7b70f59087e2f687e8839314242a440d7964e00961ad8b0e804304d400f40098442009411b802116aa035c00486570cde22ec4778885039100261108c1f044208dc010802500122d5432b8302801315ec1108c0f0482195c1108009046e008406b8649043e19b445d882f003a2c045fa8c1926761bf42f681731fa233d48f187110dca36648a786d4843f303c32b801d0cda22e445d88bd216e20bc3fa8e090dfa2c045fa8bfd267655cc9f687110589035e31b863315f500860108221043d0086010846504423a7460c402184420084117863704c90086004873b0c8e148c1178cfb117e1fdc44f88bb105e22e485b865509c615dc31b8237004a088400e8b551c121bf451e8bf500420ebc13b933b146a05e40e0817f01aa035ca8282950e4244543e9871f0976131c2d082c7011213b42798349054617946744295884a1d841b7874f17362694a2791050de5099600e82aa848300941108b54845f088411b8b00844308bc11083c904ca195c120834c84cb08dc1178264844315cc110422f8af608861e4865704420e3c117943114bd08be1e4838f044200741178657286218dc528912d21cd08be1cf838f0792195c110830b286211941178009046e501c9568a4d052a3a74533430b8c920f2432b838f2862088400e93ed14a21c441e4838f08ee0c2a1cfc3c9071e18dc32b82210cde22ec4178237088d0e3e110823704cb0da45054221844202bc004842f079208dc24f91a108fa099431b8477076205cc1d5426586a22c3a110c3c90442099432b966517ad0996110801d0cce0e3c62d82650fae3e4c6b5910923be4d8c9bc95011fd20d1e3978346871f088433387110fae1c0c7f0422180120f2400e86490e224fb41e7847704420d8c5e3830b8c6e195c1d5866d117a1fd437e82c59f1a0e3c5d74221879e1c4462d8bb508ee18dc32b82210e0619b46c88f8d1fa222ec45285ed105e0e94b1c842509160c2c8d091e1058a06dc1f58489073d0f3e11b836315e10f2600480250792501c1a88b60879300944a643c18a8e16021daca3b1fcd071e32a93d7038d0c0e1818b00875f00845f44315875e0c5478143af8b96403a1d5c6570f0a19b21d2cc6308a23152004c237001107fe31981fe8703195438541ff890607fa1a3c72d19490d162f690ee8637122461d41c1838219a2004c025003a002418d83470c6e0d141c08b4f14662ffc5f6865705a10e06012800906360d1c1c08b78868b0c6c6038347063600241a283818cae50c452e4345868e0c6c0128009142e37e4a188b770caa1edc1a24347964e0c6e18d8347113a00941bfc36516a90d3632b822e868f00240eb431b96020d9418d43459d3a2a2218dc0091415072600e8bf482fb26e437e853509da16ec26787770f5500260e4863702fa195c33688bb105e00242bb83c8839300245934181839a265a0bec02500122de202fc229039100262bb8009006718dc3198b32801300cc32b866d118a220c45d882f09065794ae981eb06ce58fc0044033804a0d9c0be8b508013017c00e86ef130242bc830803302c606040628008861f581446941ff8cae1c2a0c9c3f503250726323862f0a4e0e6a012c02503fe0c3c0e482371aca0444533893f10e507260ff8025151217b42c281c9132e0074a1c813d05a650fc10a8217092e02a421943198b0a17b42948f90861f07fc01282250a8e2a2449f929e85570aac5fa43038c6e007451e8c1717ea0b4638d866e855719546e48c1e84eb431452b4257925229aa120c01d0482317c2208bf4848318dca18866f0e36305a117ca65088228f210cc0e514c907fe11b82190caa00948628276838f0fec3c889da825316249294025ab8a0094094959718e904a6012824f03fe04a45fe8351186104a6a1d8611038e1094094866906321a6a0ffc02503fe565c63641ff83fe19540128577045e50ec00d8611038e04a43348027014a1a6c1f983a919f612041d588bb2bae2fa2117c63718e22ff46b395ee83ff009411b95971635009610c95c507c611fc10c8577003a00941fa81ff2b8a30646ab8c9e84330edc2dc881083ff08dcae28b38804b007c0128c6283671204587419dab8a32220b8c791163505061fd819c81ff066c1e740e18fae4e12010d631147900760ff80ff0716007400f80e100420eb401b80a32bde22ec477834d02821e7c5bb41418716007400f802115c20e2c145842b003a00dc00f80e100420eb4af788bb21ee13e45c340ff8716007400f802116a903861c5801d003e00841459399006e16e42d24021851608dc01086370c6a038459e4021851608dc1c5801d006e) (q (ReplayFast.packedGroup 6 0x10445a5842f258d020e0089635003202040288b7f150a020c0518b872a6e08dc57040a3801216f41b78b4a810700645b28b7f150a30cc45d882f046e389c5704081943e014602880a3074a0a2c0518489052a0a8c00e838b0cae020c53580e91c0a020450540e994ca59b423d80cf846e282a041c28b003a4e649c88a5714ca06ec158405181d201440678657010622246238be9286216a4587408381d2020c6268929036d020e07480cf00a226840db865702fa17fc31b8b0f071e2aac0d58671117222fc45e90b71152227c41487f50826370c2e085bf045a0cbc0fc811b02321e3c268808302ee05920bec0cf01d2014432b866f117242dc7048c31117a1fd441488bf113e22ec41781b702fa2aac209822d0ae630fa0bec1b7001208dc3a090eb161e15cc3b98a35187e104406a86fd17521eac3c6832706020a74163411f820e032a074c3a500a3014452640a18a8e299a028c0cf0cae29440288a6b01422224b328a3c814318d448e80a113fa00240ca8311141501460288a671112148c00489fd0f6e195c0838d4f1415014602889fd226e4c72028c00900a20654b2040518012088448e84890a5e12c450584732bde334caf283ab1176047c0bf8051105e201c0748230819f033c1ae81b70032195c6228aab186622ec4178e27046e2c3a090c3711875033e52687330012033c11b9640819f12240e5801114ce1144af78cd32bca22e445d88bf117a2994528891d14ae045c090811f05f620bc44f87f70fea109411b8a0b08e60eac11888c701aa05f40e08a5f0bee084c06741cb8e8e2972096c36517e501262108049025a0df495381cb07f90e9689b8d96873f18d432a84690032102caf7924702121dc445d8173088a218447783970f8a098cac74185830a00221c7c83500110e064178a3501aa08ba008c01100e60022186c48307650c2e2d48018860724a444442618a8e032a122c7f11332116c3b981731b89090e8748002845b021ca5786fd09e2276a10bc92913bd020631a808084272e742a641918dca0fb20c2c213030a21c40c8801518e5084e55d83b908a608d426090b0832319940c8818510e2050c1eb41ff8caa2b3a0fdc7b70c92211a0ead43f13bd071e1ae836906de2e220dccc5512862d920d9c79118d902f60dc801f15ce06cc47280bc81bf0e2c67e85b90042037a0e2c577028906e601095970ef906769f4814580420714010828b00322ad40a28021003205264948ad4828b00840088019159e051400c802102921d4431980c7157105260a48019004206e45228021033a0716008830c833b00840a28019038a18cc063819d157107160108750833b05240a28657003200843198aab2bde122445c88bb117e22f485b882f113e1fdc3fa8243048a0bec0ce81b9953e0d8cab98a90833b008400c81fb156a24cc0a2811f037218cc9d48a75267628d4463817d0bb905260108019157e008400c814505162ad423481ff159105160108019150a008400880192b2e1f0a06fc6672b2e1f7c21a86c9236a542206cc2170436026416940cf8c6e0eac29e95e4806f11cc31b8380804315ec010402581be21f2010c0250c6e00243338021006e0bf409a80cf255a4e349fe848d280e55dc3888b7b18de316c4c4865708a219bc3518c97117655442f6882f0a61033e0048037026a00840128c7d16f6120c067859310ba100463740cf86da2f1a01bc021004a18dc01b92ad187e31bc2428cfd16f6114464b86610b0a17b40a48cd32c9a3e840d392070bc100de0108c7d06b630fa010c0090cce008417e803723421234a0395770e22098400482fd0c2a1bf47e88fb9042220fc68e40378cce1f7c0048021004a18dc110814b0dfa00dc33888bb117a231441787f5110603640a284b32c9a0efc4e6877327ce033c64741458c6e31b42419061215e0db4b1f80d502e62ef42548c5481b300940108009006e19c44628883117623bc41786fd0cce1f7c23281eb0b262914388838f1c86036486b8c58806f002409a802516f219c4462888306da12cc5a5859316dd00860108667006e1f5c9c287110dfa3f8201bc02500424ab40a2819d0c6e1bf433888b9117642dc41780370cae12246698243022e069c0e2815f01aa08b451a8173042610ac217835717690716057917f0e220cc47ce403796de07145b28037060620420e2c671117a1fd445d882f0dfa18dc1fd81c726761ec42b78b80833b18dc0db8b6118621bf4239964d07561dd40d381730bda085c7e8842f0e21051667e8021838a00940a58021028a30ec64789cd06222de20a2c39f0f8e10340a283a90cae2e1a010c6670fbe002401081d5191e24a40ce41d59fb60024010840d1c1a3eca0e2c6670fbe009431b8671117e23143fb888303aa071461d8b790616334cabc89b8838b07141cfc35b036d07562a5800881b318dc83084b303aa035463d80d918d10e3e0048135004a439c6478d9f170d07163e3963e828b58fc867940a804b0024012813392f203f411a8abb02be061413b8132804b05140128667038a0d5c3eb938515e1071658781450c6200920a2c38f0cae0e940a283a7186622e44328633001200949d492ad1636376cb268b39034e0ebc21780af0b6105160048025038a0bf4130839f280e4ab49d48b33163618cc67f964d1672069c2f6858502890ebe00493a9161e) (ReplayFast.packedGroup 6 0x3de4fe8515143d03ae32a8ae713fa50c454f40e980222224573813d0065028e00f8ced001200dc32a8011027a04641b880370012007c97580a2814319240088667141603a453a8019014203ac58d84130ce20ddc45c88bb117a42dc43087f512862b841128105160211c408d8b3901ee0f0208dc671117a1fd441488bf113e22e44548019002219541168245098a2caa082c01911121cc487540a18022028450540eb802203a453a80191416007c063830481d3004450580370ce222e446280eb216e220c58d8d2b1c122c9c570954b01d103ae075801106e2282a075c01f002233b459340e986de2bc2063c2fd2ae65622044c011164e29746039431003e093ca14405199da007a008c19d00a2031c0448011054600645b2834b106a2fd2063c08900220a8c00c80e9106a03ac096866701d2126406340eb80220064074883501120a8c1b38a2e81d303ac04480110546006400f8b6518b231a425683890ce20dbc45c8bb5216e03a40dc40eb811200441518a5081d322e485b865701d2007a044c01100324fa400880190446151c06580eb002202241b88a6b073e075a075c0890022041408d801901d6007a08dc371143d0416008808908d2102c472946481ef44bcacc94f8818f1f7c6b440898112004400c81eb0446067449485470a0d022604480c701ee0414318801e820b052c00880190446098400f8011003212b42dc83690f361db400140f781ee004400c883506d2307a07bc14b01ee032c185801081ef004400f8019095a03dc224819e81ef004433888bd105222e485b8dc30826054419740c7991e004406380188113067407b801114ba295c1fc810514ce02242818a1e820b004400c864f035e19c445e882910d103de07b819d14ba299c0828089143d041607b8011054629745358889147a0e2432b801f0ce222e485b80e906c628aa07bc0f7033a004400c801f0892287a07bc19d14d6004400f81eb0b7200640d58671117a1fd44148667082607e40b981050c3a15cc52f85fb0dfa1dac92940eb8cca0412063c667123d004611b8011150a0146127801e802308dc02882230022031c1458ab50296052426940e9891a108c14b82ed05de0f7c4cd85172209031e0288237003e004425681dc8023195c11b828b156a2b2400888fd15a9004611b8051029600440658ac90c66195c33788b9216e382455c801f03ba031c1b88abe818f124411182fd13ca0b143db81df070a243c1f2834902061b1205ec0c718d9028e32a801f14ba287c53284690c66064cae98a5706da045c44d8a2a8103007c5288a1f13ae114452b4051838a361a01bc0090042222200fc051006e089405e801f155602040518018803f00dc02880bd161e18dc332801f044a00240108889149a195433788bb105e389c51a8c4501aa08bc2328c4d22a2160c1b884c7119230ea05ec19d030a293455580190d1e0482051c547188d02266b28360806f02240a58051003e028c3de8037003208942a382168147014401b8089014602f400c801f044a151c07489e3167103a600c8ae7082619c445f88bd113e20a43fa822d0c2d02f63478018814702240a580370032014400f8225017a028c0df40bd811202f406fc371191d02f601b8019096224d2051cae701430dc45934089806e014404480a319fa0064028801f044a282c57380a08147022401b80190d1e0142044c0370032014400f822501be02f40518089051221f441794470a8e2ce2044c01900a2089404440a3803e2b9c05140bdac8202f206fc03700324fa452e8051003e00dc4728288817b282c4df8a5c814702f45934037814600dc08d8051003e1ef411281490a8e2b3a051c051003e00dc0048021060500de0518051003e089408d803715aa1edc0748abf027a2a7c1b289fd01be25c456740e98146046c01b8ad50f6e29d4028822501d22a7c075943112e207fa074c0a3023600dc56a8051003e0e2c3a080e901be594c56789031f0609c407b40e98146046c01b8ad514ea18dc028801f044a2224af788bb0cca0e0201bc051003e0e2c0048021111203a424c848106b200da09ec667035903a6028813d2a9603a40a2835517ad05160288009044a199439a88c881d30084004807301d2222209ec0090cce06b4647411b80a2007c051811b006700cc0a2801114ea2b244fe81ff05a1046e0a28009111200cc008805101d24314028814500122224008801f0f3657bc00188bb02e220bc2398cc70ec904660a28b272c1618dca178a3481d3431418f40a380a2007c11b80a301d2083406f878b0a1a2b3a074c68f157d028e0518051003e051400889290195028e028823701d22b54a0980a281d3014411b8145014727f41ac86650146123ca6c82c3049a04f456a84bf15760022051cc8f157e1ff400440898a8e3222028c1c500a1020e4de8a84810306dc5878ae7155500de5058a5d006e2942028c0891112020c040805117022d542d48c1115c1022632a8083010201440518b65003a0a2c0cd93911c0a2e1c1d68ae10da219bc39088bb117e20bc477889f19be432406a877306524854a808b4b16f612ec04440a380a2020c04080a3150a19c445e87f5105222fc44f8413045a15cc5bd40a380a2028c4948b8681470144041838f15c218dc04086550cde22ec4178a3501aa00241b88b79117a1fd43a090eb0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x55cc14e83f9072e218c47987c0825b43ac3a082fd2a5604b4144419d82b608fa0c7c03302fa1034040417d80e601220adc419006504ce0d287e081ff075c1b381de81f3119c4fa815b01f2527205ec72b13b9014e1ad819c806f014c05e8133020a09ec01b80ff02fa37d46f2899327a505f607f813304f602f402980370aee069416582fd027218543ee815f01aa0ae4149818f038a0f2c0be42b9857206ea149c8f10526137a165c05304710a4e4c992fe81ff00dc07f427b80a607fe0d280b1015e03663f0834a817b00dc13b80d9006e09dc0e68acb014a0e8a029c037034a52ea01bc053006e069405e81fe848f07dc12381da83ff0bdc08241b9834a02f20acc72b033d00de2a58053034a3444216842108561f840ac80370372187c35a41b9806e014c216842b1a2210842a581a502b21f8413b80b10ba2081438895e10526163c13d83c5047100de2158421085a014c13b9243006e1744102917f28f6578409c86eb2ba100de688854b02b2187c0d287e1006e1e6c85182d51dd906b62bd831082b307fc0dc81dd03b610f40eb40538aee09dc0ac81cd039e08141048acb03860b2c2bd815f065e04e4029914f04e2399c3888ebf097206b2029c1a5038607341658053069b4dcc195434b8e220c447f0415982b209dc2f6821506961374169434b8bda1cfa197c4dd0ac21252194c5570c5d056633082770162026405785d1249a08442c6940902b258842f0838709b61e6206cc5ed01b102de16f80b6801300249674239801208e2193c0090bb1069600481a480ab002402a431f80122342188c0090a090c2e0049594860b0024aac43038012567217dc00919410b6e0048a8285a3002454d42c580122f92161c00918910ade0048a608563002461642a7801231da151c00919510a7e0048adc853b00245b5429580122d8a145c00916e90a260048a1a84c30024645425d8012320212bc00917e109360048c5c848b002462b42438012319211fc00915a508c60048ad0845f0024560422d801228e2110c0091835085e0048c1284270024601420d80122a3a0ffc009179d07de0048bb083e300245d241df80122e5a0eec009168d076e0048bb883af00245df41d580122f4a0e5c009164507160048b28837f002458841bb80122f520dcc00915dd06de0048bc8835b00245e2419f801231020cec009161506560048c36832700245c1418f801232620c2c009194505fe0048cac82fb002464841778012302a0b8cda7220905961218fd68293226c2b29584828b3a840f68f56828329745288923143d005600a852b04b904f63dc87bb057d04d67058710825b0024a0394e482430024303411b80122e12082c01b006503ae36f834c803700242be81a501d61f6c0828081081a046c00d8dbf006e1e6c82c82092135046e0048620820b00240d2808116760024aac90fb195903ae00480e901d6041207bc4b5000503ae00480eb0afa03dc1ad8c1d026a312a07bc009081a03dc08cc009167504162be8cac81ef439c47c888322f22e12075c0090afa319a012c4830c7a11b48bc8821004a21ea074c0090afa0692047c08f0ee6230468a908a81bf002464d40bd80120a7a051c00910a1028632f86a48127197ca38405185061f5c02894248113002463c408380123072040c00918cd01ce00490d480c7002470b4051a2221944111809280930024534403780125492019c009191900860048c4a803f4d34b11401d801208fa008d0c514a9002600f824f00120a2c01b801f003a00cc06f803300120a2c010801f003a0bf49fe801114162b845938d2d00c61c84677836b15e100ce004801d00a24e4401980090516008400f93fd14d601245c34051806618dc004828b006e1954010801f27fa01445bf8a1f05b62de2028c0090516008400e8273006618dc004801d0516007c9fe8667004200dc17e838b28a6020486b889d0179012644e8c8e806700241458037003a004400f8b3d15c200642288b1a80331edc1628048801307140048033002229445898df901d22fd2004c0090106014431b8033003e29446348ab5003219c40c788bd17ea1fd4063810518a900260198083006e002403992ad056d020e0288033010618dc5288c69156a00640c7813d17e9020e0288033001200dc67d88bb105e29446348c5926be04f462f405180222c4c019c1c5006601440448083014618dc00f8ad518f60a9cb2781a717422e1a044c0890c6e00dc67d88bb105e28d406a84730012004400f8667014203a48788a6b03e2379c9c640a1811200dc67d88c5110624a46478d2b18f5022601b80111636050459e405180660144050808881d3007c44480df912633ea050c0a1014703a4444911313fa4bec54f40a1803e11cc31b8ad515ce05ec4ef83ab03b62e1a044c0330107004449d8b3c80a3014401980a10146037c074888913be0224a1f889d010503a6573814881bf27f452e80f715ce0752051c033014600dc49480de8147095c01b40a180222cf459383030b3900ce05080a301d20464008888915ce33ec8da8033157222f487583fb03ed03a631b801f001200dc0398cfb117620bc51a80d521e21e6c3a080e91c4e1d9400140e98a42000a051c0a1014603a4075811993c618dc4fe818f153d03ae008801f1112031c573803281d303a404480eb151250fc07b889d06fd) (ReplayFast.packedGroup 6 0x42c422a825f273e123425381a31fd2074c1929317044b1d7c7f041a39e161a0c7f6875d03450886252808483a7074c395872d1811069e2fa80548343107c38740c989321f82049d099211a1e8c84d401b8036021663e802584420dc452f401b810a2cac64b801b1586037c0128c5b02f611cc209809316f606ac19b89af1bc211144138c9d10c237ec27a409380362b0c0128c5b08260214595817b01be3774b3081a7193900969b281f08037006c95681f08037006c52f837118f9006e0128c9d18fa02140f893990035009663e80df192e021459581f127362dec24187bd21f6024c0128c5b178e0fcc38782ce810b07c40648c7d255a037c32290b10f020edc0dc957314be325c5618b7b035605cc5e380bf0836021419b8e830912472c03d80791d2a158c74740c9992e068464e822501be35240648b7a85af15d464a41a1992e037c0648b7b046e06845614225846e2b0a0d0d4e90bbd024e64b8c9d01be105c0128b7b03e203240f88c9d1656105c64b802516f6089406f846527362b0c8898c5b0126120461f938721ae297c1b28c0e8127105c64e8c97004a2dec06f939b158611bc24d887f1052024c0d082d58442297a049c0df0926024a012c46f090635fc32c8ac3046e2cac87d802485a303b402a42458806313a0ebc1d7082a103c12241d783ae102c0fb42cf86ce303a163c57500a90a8e9c181f0850759bc26541f18f36000c64b879118dd056612b911305a104b611b8037255a0012044c24f03e101ce0ac82c2800b04dc08c811b011201241ae8021009201cc0408cff054611cc185831f00c60a0c167812d000a3e444b8851d030a0f3406e863b073a331a096c04900c60c7c2398cff0546192416791b90ea61d5416387d321d61c840c2887701ba18ec6638f91025a20ca167c04905970da404141a7834e378207cc55d01f10b16097817e857b01844268232826f04dc09042bb8352022215cc63927b50ade175871085631a3449641b98afa4d940dc42ab8c86069214fc6ab23e50a7614e965117950a76396872b1725086624893bc82130c240848218852b072c45a42338dae49920ecc5e92c41074e649872f1819072e48b804f2175062e31f91c082db17a4678816d2755051e0198481004104de0c58147026e0d74010418b826e198ca6c8062826f014c024412f834a0122029c05319fa093c0ca4053849e0a5467e8577053e014c09780330036062c02a412f80a615dc14a829f165e33f4127803700aa062c12e824503961ea423a817b11ee1fe41198d031b82035409b827708aa0b5c0af8323258a029caa1405380a609dc09b8d031b8211540e981d905ae520424a405399fa0a541278577053e00cc09780d500a60a744a2412f99fa15dc1278dc1034a04bc0cb826f0471065e1958391064504be0d28167025e002c0cb8d52825f04bc069815f00da009a14fc29f01fa4e9409b82771b8215ec0af82d7014e16da14fd3750c2603f49d29597026e1c620c5c05303160a761ad8158831718f423787c513ba0a7447c817311060d6c0c5836d056207c420f89a8853b27740bd835b05550a560d2817e85270f6c4e24289a05640d42dd8f72850b0f641fb8aae84ff190c16741ed9ece3a6c0f68f5284f71e445de40ed9e9e3a5c0f68f6281a70bfc07680d30a5a386a130c67d131508be32d85ef121104563ea81148427120c87d40ff81fe0db41b18212832b0654109835b058908b6130835b058506561a883670329077e1ab835103bd06ce0d98c88844315f406f41f38442069411641e18c7e20020e2c1c3031250220d1ce471fc1055e1858048826306943eb412d9146520a084c0e501b62cca07dc34706bd01360d18b510e5a2df2025ca3727f60adc397822c800b1234113804d025a03ec1a480010e42118411382250016463408480050aca011c0258e130ac24fbc2ba94e1038a32dc66d822e81f704b40268227044a1adc0988157000a55cc02380fb29c2071402a412d809a089c112812d0d6e04c40ab8005008e012c07d8055038a078430d8629288216bc2f481f2838b34bc65b81ed1a9504b6246849f044e04b413989d9266d04b60008721044604b413d800b00ea01ac82d827f1c96071213dc0010e42013423082270c4618a41148225091a009c0028e130ac215942ba83412482007469885e7000636046a585bb127d04b60008721044e08a420e812d004e00140848e130aea07ca096c225044e0134a7080010e421184111848d00ea01ac82d8341196e04b49fd881f00021c84316861b146e1554691894114421cb4514412d825a0aec6b742478dfa2332096c225041a077434081da8247392c096800b024507ce38883111b1d01368d0842f009a1c444c4404d891a127c09c842f085600043908227045215342308223022e0424013807500ee04b4026832523ae071640f91fa809b10bc212842b07e6089c114854d044a123413f8d8304e617c42fc804d094a091c49f412d9c9655144a08ccf057a32fa084c0010e42002c00285731c2503d69bb87be818f3ebc74d81f31ea5013602681a52aed01361448073009a04b418f404d851201cc14a82fd05b6013414f91a12226064c3db864d018e5624090958d0f2603d2026c2db051201cc14a82fd091a088c08492471bae204c19186c502e6064c390831d04c60134142847506ea)) (q (ReplayFast.packedGroup 6 0xdc0ce82a8832f03943d740f3a5ce45e2028c021032e014404183632ac206ea028d613284e08dc24681a32222509424f8051086e03cc132419793460084a13961304461c7c17e81a30f6e123412f832f0ed2099c1f28d61057d046e15d811a831303540b9826f032d046e029811a82e34fa407e89d482a7258c1e341219e1e3c3416d8e64822b01542ba823e8213566ca9440cd810e3a82056c24d015a2edc1fc8bac815b0fdc122405f813200fc99340258696048402f8025085e03340568355000502b6056857902e102b6217879b166a46ec6d38ccb029651e40a980ad1bb20a1a066c34b00be10bc66584a70faa048406680030f36369c3b3877b0cb6475431f858529a21b840cd95930b5e045417740cd8696017c01281210f1a0424066842f069d033659a80cd045218a4113839b10ed04261ae8774819b1aec31f8cf104d213dc2ea405f86960334117805e819b0d2c0848025063e0d1a02fc025038e0d2c11b863f021204840a5827b0cb609a42c281c30312127c22a845708b218bc02f80cc83130d2c084827b19e215842c282690c7e048404c82031cbe06642d786c726410426012834b0242052c0e39489131202b63cd822f0cb618fc9c18585015a18ac231864124ad02b63cd8585270608dc31f822f0cb618bc056845308aa12740e280cd0212150c96240cda4ae4b1c19280cd021a1492056c79b0b0a196c31f862f045e369c87b849f23aa42ec0e58917040606242a093ab015a136414a4025891a009424f435f907e33c21aad0ed1fad0d3e0018fab0f4e3f42012c42f01320d2c246964721ee048401282150c7e066430c86ab0ef60d3c32d8cf100be15842af887710a50d3e1a59647085e09ea0ccd0bb04f50096101834f040610bc04c834b091a591c87b81210312066413d865b04d2369c37391d51b3a00944ac434f885e02641a5848d2c8e04843b9827b0cb609a448b93ab1b4e4c842b08e5e84f7052c4ef879b00060dbc13d434b80c604b416541218bda17d409092ad066d0d1e0a5893f13be129cb23842f091a242a19bc5f500c50c461888336826b109c14b944f026a1b8436f86f28047008c1a18020866f3a4c74c82d71d290cbe3e4952a804b18fc2c293ab004a18ba18fc77500060d5413d431186223ee416d8fc686230bdc00d8fb484a7094c36b82330e2a213c42b877725790c2e2bb804885ab108c3ef413182621602152c6f70f1e1eba14fcf75208a16ec8274291846e0152108c51b016104a6148885511320c2a04cc099291e084406cc0e51fa102c67e88fc505ae3eda04cc5790131029631f870c813302942128033013202c406c8048813302942128099009200cc06cc36b037502660dd81a5014a10942108211041602643ed82d5034a3f8414f832e813302942108099084a082c0e0810509fa08d2052c31100920364215812d016206ec19b80a50e220c7a052c20b042216cc04c80a501620a94a7a947b091a1a2433584cb0252174219bc1bb01b204b421592bf062201240d286ab28f602c414f9172865f16cc2c292531b310c7e95f917281b30c4402480b1034a0362188c14b046e0012048c4e301210c2e27184d0803713ac00d42ff897a006a17bc4e900350b6e273801a85af139400d42d58e06006a072c6fd0035017e2f6805e814f0394053404b8e42012a0b6c65b02d9048e157812283e319240f8423380c208ca0bbc1770fa505a6111816885a311d41cc413d827a1322142c41508160ffc5d5424d87b20a1454641bd8d7a06f20dfc24d055206fa11dc83500a905ee0bd81a9047617f4b2f423b882608ea167c93f224a277a02fc5851c6e169c0e1805e8557046488980808547145c15b40f781ee3d8a12fc2fd091a119a043c087003504262a29152814f042460b409b814e026c01341e7843a079c02a416b82d605bc128c21505a1088628881d283fb10640fe41f18efe445a0e9c2e90e21068e0d2817c82ef0aac321817c822b019c8a7854122a5041e038855703161382076c01b1c1e3f0a06fc52114cd0346708916e8117022c00d40858b8a180c2e1402581a2274200dc02518fa037c0428dad0812006a042c2d501be05dc27a93fb0faa03b408380850efe04543e88ba30036196c2f484db19e24eac3ca91ef0e9a0a0c67a4115822a0d3c607411582ee068c07680851656074c08a817b18b5045608a80df010a2caca5e84ab1879074e0bb801b01be4fec39087b70cb6150c000915282ef068c08a8085165605dc4908c9c82ef316c076c0ed1a6e037c31f8115010a2cac0bb94bf02e6006c12885e90b0a15d4af6417783a6037a076c11501be021459580ed02e652fc0bb81d38faa32720bbc2a301bd03b60f880df21761e242be80df0bd218fc2c285af0cb6041c7ae857500aa132c8f780ec822b05dc62d80df022a20dc47c80df010a2cac64e87a905ad068e0838ac282ef006c41b88f901be021459581770faa439c64e4177a706037a083c0df0346021495681070faa06940024107820e0b5c3eb4107810a2cac64e897302ee54dc0834177825a05da042c0df0aea02120d1d3830035021604280de820f15f452f4085810a068c64a8c9d0c72041c3df956f0ee6006c3f58c5a820f44e406a846511ea228c4a3851d020e006a0d1c1d3010b068c3ea808483a732743958c948347009463e86450442) (q (ReplayFast.packedGroup 6 0xc6046815100ae019401880a3055e222c02d8841109207ac426888f011a019401d82e1055e030c6b78fa50cfa011a061c6890d1a1ed414686db076e212c00140a380761d6c2af8fd4812b157c84a408d807602342b0875b22b502362b086b91e3d019601d86bd0d723eec3ad855f1f79016e0178dd10d6100ee02d86bd0076270435c86bb0e0e03a43eb805b80760bac35e8ec320be1ae435e803b20da00ec35f86bd20021a3435c86bd0d7e00ec02d82af005e1ac4420884d19f2117479b856520dd016e17082eb055e408c7588ff5005e1ac4420884922ea200c81482e1203e0bac758902100ba0abc33e875b204a030c2b290271e5a1b649aa84d503d616e46bb403b85c21afc35c8707055e00ec16d8031012a016c6e38ff7205a222c4248803111e1d6c81790310cfa011c2b281eb26aa3cba02dc0950e0e00ec16d86bf0d720abc032805b0cfa420c67c884f229a028a02dc03b00b60254018870705b61afc35c82af02421ffc4278cf91c3e41f40648849111e011c0f5842f066e0232090c095007600c438382db0d7e1ae435d82af224645340648d9520fe40140238897041e3d6a064c88b0eb6401a032c095007600c438382db0d7e0abc2b28065109e2154891914d1006032433e8143111636bc0908f288287025401d80310e0e0b6c35c82af1b2a3cec090c04703d64d52064c03b0e0e0b6c35f86b9055e028e806888b210101962b2870700760b6c15780650146421479f828d076e369a051c6db119e3cfa032c095007600c438382db0d7e1ae434682af0cfa030c05180650db6233c7948d171e763c3c44582091092223c02340c385aa2352051d00b1fce3cf4189888b06620544422804910b606940648372812b1c1c01d82db05c20bac35f86b90d1a0abc0cc902b2006222c420884d19f241d42b28f39051a1ed41db86db11aa41da01dc2e105d61afc35c868d055e00ec7528eb31d8e058444540478e0e1a9c061403b80760b8417586bf0d721c1c35382af008e028c75a8ea31d6e32fc107803d1116212444780c305d60b8433e8eba808f00ec17586bf0d721c1c4208887008e3aa4753820f028632ec65e85fb0eb6167c8e085591d55011e17586b90e0e1a9c157803d012a222c9768309129636547698e61041e011c061c5fb0782008c2614047808e15f432e93f081470abc38382eb00761af442691db076e1b743da8069240645d4090811f0b72028c2fd865d018639c466c8cd70ab61652061c5650ab232cc658859481470e4c736403b85c20bac35f86b90d761c1c15780c30076028c1338ecb1d723b8c358880b11b62104739884d2406159477340c39cfa39ec73c8e7f00d200f4358880b1082398c42692030aca3a02051c2e105d61afc35e8707055e05dc05181eb084e030c0908eb51d4608243f781631d09030e17586bf0e0e0abc4208887112e1acc753852f0046030a090c6dd00d221348ba91db24061ed408f85b90f3a04842b28ed51dd208241e18e8a824339b473a8209078604820bbc2e105d61afc35c868d055e3a947598ec7112e0586420884d0eb63b242b28e6b051a1ed41db86db11aa3b32051c03b05c20bac35f86a7055e028c2618887112221343f988971d4601a436e87b5240639a42b28eaa81471c1c17082eb055e14bc01180550b02058444b80a3108221348ba81771d6a3a248ed81af023d05de17082eb1d0e1af435c8707055e19f40f683131d7659dc8ed9203023e06bc74585650241058617586bf1d4e050e33e8eae814714bc38380230b020b8417586bf0d720abc44b8841109a45d40a181991d6a0c4c03492030726028a0a1c2e105d61af435d868b0d120abc33c867d02c216d42c48ebb1b6a476c19683b71c22078c0a18e5a82c316e475d811f80d234e2074c1a502c21602029c7070a5e014c2c040a39cda3ad475396771d89014e011852f05c215842af8053133609fc08880e880a718fc2b082e10abe1c1c01182ff0a5e0bac35f86bd0d721aec35382af0146014c074c3431f120d4a051c5570abe1584232865d044608dc02a80a30b2a42c2051c34308ca0fcc1a9832508aa3d0405180871d6a3b4c76a8e6d1dae094c75340a39496290c18d811f08de35fc5084053821a245c47540238afa1c1c0118429083e1aec35c817707160bfc17082eb07e61afc35e86a7055e1f840299015038a40fc13585610abe21047a382bd2149014e029852f0a6614d439582fb1f1203f417781188047028c2be856105c2157c01140a381d214bc15d872b0afa028a177cc8f061a438a051c05305f6090c0c98f8901fa00dc08c805502f60a9c21180a3191d0aee17586bd0d721c1c0eb419983323b4a143c63904f71de42574267a0120b6c75642658cfa02c2122d35d0f0e4db2117c7c926d9089e843907305ee3b4a0d8c65b248606c449841d79d363eec16d8fc883973a847e181c785b63f3a0e2cee521020b6c83641c39da606fe831801b210d066e769906303330b6c83940a3814606620bed59702f9028eacb80a30091066608c83050332066c0518049006e05fc31e81151bee02020cdc57702f906660cc8305033600840a481bb06d6012401b805503ae05fc08c863d1bee06fa0cdc119033606ec0a481a10585066e157802105fa12440be81390432434c19f89510aba4cca0ccc17f02320c140c283590092) (ReplayFast.packedGroup 6 0x5660048143006e019c07e84290232055c155812d0229055e002812f02ad03f608c80fd0041055e0ea800d000a04bc0c98423085210bc153824302f608c207ec07303be0d44214842f02b101ce002812f03e60d44161400980ce06540338005025e08b401b806707e601cc39080fd023200cc00680090dd103f635c8005009203f40ab9317046901ce0b48005009215dc0ad8fe906b601ca0add19504b9019e01b8143000a0124033815b05ce057c9c993de82bf0014097815f03e605841b38c8e82d30014099804882c304d49c6415f8106050c033872d1fd204d6002812f0fad019e0dd86b9000a04bc033910b0e8a1c74a07816080cf001409780672aee018a033c2fd000a1a640244037800a012409a815b05da019c0a8803702d20c84138815f00c61adc1c186a082d3001409794e329fe1c740b0cb9100c500de0a881350eae001409787dd009205840108163006e06720b1d057066640720b0c1510329056e0a181ba82af00140978049130e0c044804135828604d417681ba826b05440028049026604d435f87090dbe09f209ac005009215fc09a41479d2e3f1416d8fb6826b001409794bb02ae00140248133028e06540ce80ff0af604d4031415782860014024812f02a204cc0c28157232a07520abc15100c60524010835b00650546002812f297501ce002812f00e5052e002812f1e164a620a1c005025e1f5c12d4139864e018c09c835b004104e600280490272226c0a14063826e018a0a3c005025e1d2417d905480c7051c0c28033033a018c044846f21ca36120a3c005009200dc019814386ce020a09fc8eb00164a1a09bc0050615022600282c480c70224006c063026d0016002814b02ae1f7c1b79573037500160a581570fbe1f5c00680048213080408440758c960902028c017046e0b1a00bc579010d00360068147046e05a2006c7d5029600343e48050801b1e0409f814b002e00343ea81a30ca21f4c0a882370286509488886850aa201ac03a815b05e23a7c0dd415b8faa1e040a5813f0ca21f4c0a884b10346005ca128237001a1a140ad893f00ee154c2c08513067a07c469d86e101ed056e2a984b1055905460a5813f0ca244442a7919c827f052c3ea813f00a30d74028413f828e1cf43ea87b706de0d741118021037604fc8dc825f111a009c1c383e4804f355414c8026828f1f541654143846e08fa098d3cb224a2e8c3b38d70814302842f781cf03821614a9e96550c7e265c2ab84650ba608a401382d3182a0d12050c131023e050c05081ff028d02860dc80a0828f063ca894143834a0282098c5ed1fb6073c2c2953d132e1e5410d84250fb60c6410a822905a5048607d81910e11047e213809881f71c44074c02322090326209827a8187087c03040ad88fe0e32051c4871c7902861a58048808f01b40234097a0a6410c16b904681130c0c182828a80c7018c04b804906de0d740444063aae6025c0318048812f50fc1278cfd028e06940e88119012e00cc0bf8d6d02fa020204bccfd03a208fc17c810480cb1c44011916c8097012c3a48fe680c31e6c06f800280b7113c0244057850a02b2029c0a90141011e31f80b91c2217a47ae403d818641ba011c0650046129c029870708ca019435f86bd0d721aec157804720da429c80a803d261a2104424884d1006015c7a385610aca071484090a505c64b5481f4057855e015c0e2908105c640fc36e87b480af3654157855f0aae4294119903f05c623c4772935501d24242023c0a300ca014c35d87070d7a1afc0238057038e3a8202bc05b0146019402980570d761c1c35e86bf008e0abc1718fa51f260184445880b108221341468097076e421448b879c80b7019435f80a3055e1d6c02d884f229a222c7958565202d016e051806500a6015c2ba87070d761af435f80470eb603242b280c3202e05747c4805b1e11032603286bf0e0e0abc79f8f2b05b6222c73b884105c645d47998069012e03247a540a380ca014c02b86bd1391015e0ab819d034a15dc01b82fa808f0abc2b0855f01460b8c47885570abe11943ad90a9202e3bac7a48e5502a2015c84a804701d359c40ad40a3855e37c407480a30eb64102051c0fb023e1b5c11980a3051e49541de8f4a823f42a47a487a5051a42ac1dd92551efd03ee427914d11161d6c80b40e98eb641ba064c6890d1a476c908811e8187420c16d8eea81471b5c11992e91e21014e383806500461afc35e86b92086415402982e31d7a0b6c823855f0eb6415a029c75b20ae157c2b28052811b1754aed4065811a19f4051806500461ae435d80c90916030a064c0a30046127a061cda70769028e03280230d7a1ae435d87df0cfa0ed448b82b0811b1ae435d808c80cb1ae435d8065011b4fe43eb406580461afc35c80650fb24e54032857501f5019635c86bb0d59016e29a8317182d014e823901d1ffe202c79a4047805e3744986403b840e15c4979403185b641e2011c6b905d60234018802302a23a6a011c031011a00ec17086b90abe008c19a83312079008e01d856105c2157c1a1806507e61aec38386f5008e14bc01180530b0210a427a8a3f050e292a023c0470aea15f45234047809215dc0cf4031811a019401d82e105d61afc15780a300623a34747888b2186030a018c0a3011a1afc383815100623e4c33e830b0261)))) (q (q (ReplayFast.packedGroup 6 0x14c00241078f9a0012023c047000904161328004814b02940024103a5260012080c1a7000903fe083800481fb0a0c00240f9852a0012078c18b000903be4b0800481d7078400240e189560012069c9c9000903064e080048173057400240b792120012059c269000902be67880048147375400240a1922e001204dd0bb0009025e27a800481134fec0024083a7060012040d39f000901fe32d800480fb19d400240798bea001203bc5ef000901d632e800480e718fc00240638faa001202bc5790009014633f8004809719f400240498cf6001201bc679000900ce33b80048043190c002401d8aea001200bc0df0095004e2f98004801b15f40024009801200143228673224d002641a8005277608dc0048013001a0a84019843100de01f400e82b300aa005c010401d800a19148588005001a007403e80790b0a076200ec005031a0c1a009c005001a0a6c14c82971aaa00249dd823705fa0acc11186c9086a007401b80490c4a189c233833b12ae16340b7858f0f42004a024c0050566002401b800d052e0a64024879b0bd2003414b8009046e10d43648faa809300149dd8237086a1b243229515000a191411180130cb617842f38465264500de11b8114803b08dc00682991aaa0bf4229845f13de46c2009c01d1511003611b823b000a08dc0068009086a012401b82b3002641449c181e28027002400987d8809300149dd8237106a015401b800d00120acc3648435004e005e02480171d21012600281e3151210d4364867d02ea3de201bc005277608dc01b80490be602fa024c005006e17cc0028d55006e4eec11b82fd0c8a597405c8343067e01c48588013001a002411b85a30d9210d43aa90c100ce025a01bc00d001208dc3648005002600349dd8237056600dc6aa804900a2528c036816700ea02e2028c005009200dc6aa93bb046e161448d4049800a00dc6aa93bb046e14040068237001210d400280371aaa4eec11b8009001a01242bc965c809300149dd8a89056608dc0f1829f0cba191411183430f3a1d4c3aa8559027900de00293bb046e15e405f403380ae0932013c5e90009007600e879b03c6009c7bb837105b9009e1b881b280432a240f1879b053d007629081751eed004e0068009046e10d43648fab04c20012006c0050c8a42c40a48005001a040c89c400d846e002421d80050c8a449c078822305fa12444f2823706820cfc00983ed07ce0e0c342807702da4502004c00505fa088c9c59139091a03c408180090ede0034ac1888d002615ac29f914107e20e0c1a4400d800a002489c80f1059a4e2a004c005056620d49c58173091a591c8d083f300122e1c5b28b7f05722dba004c005001201448d08237086e0fcc2469647227203549c58173106a0b1c17e801d111a045c010800d133e3152006c00d18e255bc40b8154804331a40068c7a803b001489c810301e24684246938b277608dc17e80b7004e32e477f400d83520ddc0fa95af10490026002848d2c8e4eec53580052776294400293bb106a2994159938b02e61234b2391a107e6002411b82c705fa55bc476886514ae00144b2878d06be037a004ca1d142a0ae450940058066028400e8005009234cc0068005009204cc0068119026e008400e8009000a04bc112822d047225140c489dc801b0014097800d296a4d940a8849d006e00140398048801b018c010800d0375018e031801d00120014024826f12ba10a4a30809a80c7007400282770091008600e8005009204bc01080ef0256034a010c161003a001402482fd00c6124410c945301f10076002801d025e020c396817e803b00840048005009204bc3eb81370e9200cc850801d00fe06b2019c0810065008604183510041020624c8138806f001401b804927d20a4201bc115000a04bc01b9645006e04b40418081006e02242468005009206e4051836321f2076a051c119006e0024002804906ee0fec051863d0e5a1de41688263016602bc21782f481670d8c0dd40a3806e04640518009000a0124097836303aa055ca0d40a3806e001402481b9025a002409780a303aa0a0495f84b8814700dca038089806e001409780e1004204b40ef403780c600cc1b38083006e0c9a039c11b1ed5002600486e5021e019e38880230e110026004808900ce01cc38881510442146406093170b65019e03980890d7e018c033917d2b0608e2044c0730112001409787dd021606ea044c089000a04bc24594b4814304d400e408980ce018c0398005009204bca5a845527260c8c080814a80e700240028049016602bc1758023025e1c2436f87d7014202240108163094e0672033c00900ce01cc17580a1800a04bc3eb84a700c501cea47800880cf001409787d700e6019c044c009000a012401182eb01661c2407d80ea80cf019c07f4073832a019e69b801c806f022408c8005009206840508104801b0d5c01040098dea0014024812f028600dc03380090042003405182e702e201cc002804927d203f431c8351042d03f621483f301f9043e002857b009103f613d835104ad028e002804927d204bc0ea81b702961cac6d98005025e07540fb95411a8d00360048143006e019c07e812d02320034002804902ae11ec0ac81dd0e22083488981f726ca076c0ad88ed11ee42dc3fc80a319be045c087415b800a0124700857f036d) (q (ReplayFast.packedGroup 6 0x127c2478a1f0092424c34192c71fce55f439589ed04f22952024c75d0eb6422c08b8fe68067000404c91a0802f1e6c00b4025a55a0092000d2ad00ea00cc0008057017201dc00688f1024e0094063403380ee1e6a000c0b900ee000402b800d0296009406f400180ea02dc00e8033009208540068465000203ba024c0490ac24a72024c049040601ec00e807700ae0292024c03300ee087410d804f02ce01ec46481e8806702e403b8211023600cc024801d00ae155c2b08d89021e230c94e821b02d601ec95681e88237015c253810f81720034212802501ca01dc70e80df2115042e02b8066817301fc081842f003a015c03280b900d5000613980008207015c388407f89fe042203bc07700fe015c2c280aa80ff005403f4099885e026203fc10f001a01fc215842f02064b24212807714561bfc2c2810b1c0d043e03f84250049040e03f842500ee0844087807f00ee080c08d407f80ee086c0e6846500fe01cc2c281030745032e00680ca824f2a2405b89de802f018c00b410188aa128207fd1b1008224e4b2e927881fb009c095409f813e3c5a060c32b0181031e3cd85210295030618a8a3c81433bd477b82d71df5022e37c8f6a80270114615400f801a01e4009800f002601e400680bf0053012c750400f822a022c0438a2a801700a401c800b044e012c85082f72101002e005802903ad002e7e980790582168c03e86bd1b2a0724007800b003a04040f680c70142009c0f2857107aa156c86c403980723b4a05cc1bd03cd00e60258ee4805302e408484bb038603046ca8cd5005201f400e85570b2a03fa014c03700f600e407e81eb0051030600d8fdc8173007405c80c11c76380c35e84f6818302e46ca8557024e03c46ca8123229e15842af88f1027e0ad407780c0824f02e408490688183404c7a2909d2072427c7af82332186225a05cc0c101723b02091c0750aae165a05cc0b91da503be03a85570b3102e605c85cf01de168c07fc1ed020103be05c85c719aa365407740b999aa1bd46ca80b911e23adc66a8d95229e168c75482b51cfe01cc2d0859100ea15b4771862f1cde225c2b38841057a3b82060cd9501823f4c039859101fb01d42ab88c281f301fc03985850651030637a81bf009641b201cc01d020100d67a981ed00e607ac7e98013004e3d9c0f78faf001a00d416780bf1fba06bc15782df05ca3e7c7c791eb0072213c8a6932b116e3bf418495a0807f00fc8d891a88173164407740a98fb24d7421d406f80de4a2a01ec75b007901ae018801f00d50286039807d0b22230a035c19b0eb601aa04fcf1905ae3c72047ce971fa2006c7db408d9db6423400d90668087010c83d905f00363b3a035d07501fa4192021c04305ae0bdc76140439dbe0b6c8354031a0ce00c476d40018002115c66590f7085e048c14e401f809601ac021801f00c63c2c03393670e921c8409985610abe55cc8dc80012256023403882f105e609441d0849d06390236021801f00c604cc785957326ce1e6403580b309c101ae021801f00c63c2c3908465009200040464043803e018c7858067011d007e07c806b003d00a60b78134803f023c00f800d01f204cc15785610abe02841848f1b0052362409b402980e61194314966701823e6c7ea8fd1003608cc74b884f0a0245340148043116e3e2a047c0f90161007e07c8049003e023c3e480b90b59023e07c801f011e0124019872108ca00042ad80b90c5d023e07c8211009200cc16487430d8251342d9820b011d007e3ec801f01f204ba00fc0f90abe155c2b08133009200cc23280ff0152027c27088f107de488434a8f0b11d253f431787c90b6616f42c48201041625d412583ed003d03e68a786c32456049c00680f8824f018c778874881f31f646dc81332426002c9b48251027a1b0c3e480f9024e093c2b884270149049e039822f0b0e049c5d18352824f453c9b492131b7204cc3de87c90d8603e40a188e90612049c478812c82973b6484582f720ed050e66180670dca0c24093413da6d236e40f341278d9a00a4128813d03d63e6c70883b7024d04f60f38055084e1e6c0018fd71f163d3c3b1839504d9049e74b8fd7024e3e2a035c0671e161f243718049009601ac2d641398ae245ba097c0a10f92012c024936d03e21cdc39e82bf025e01ac108412f8dc6012c7e8804b025e3a5a050c04b198623a43a487c903e202843cb81648173012c058806b8b1204cc02580651986019c78595d10f9216cc0a3806b017201044ba40b985d202e419141378092012c019923124ad04d62b085d521e904ce388813180960362047d5d10b0a161c2cd9141011d04be00d80c0825b3f4474b82f71f8904ae03f80731eb903f616d8ed4817701d40398050816b0dc41ad8a10802b03fc05d80b50152007407e85ab04020052081c22924dd03fe05d812b016a027c03b807f0b0a040c10082d308ca169c11486ed01fd04ae03b85850206080439f40bb825602ea084c6e300cd02ee03f8077001a01cc2c28f23182a040c08480ba825701fc03b800d1e464b0a04dd60907760ef47bd4015813602842c2807700fe06046c682d308ca005407c40ab80fe019c07d80aa82371614081411980ce03ec71841179e164a6405a8066821f02cc05086ed0ef5029612481e902d60292002c1310009042e0d8800480a7) (ReplayFast.packedGroup 6 0x2603a800d003a29940048a57001e282c3d488f30fea001c0008055080e03ac04180e501be1eba007c00d003a299431c91b100b605cc2858a50801301d4075800d003a299431c80070002015407280c9005d001e0068a5d001a0024007800706ce0d6c51e8a5702922932004c0090023015c07240099fa2042c34a86890d26002437186df00260044081800d0546007438082e700d6238c0604011803a004402a84191f55004e03a807300a2007401940098056015c072800d003a004402a800914ce423420c90490932004c0548027003100ae00e805701ca007c8464027801a0f7420f896b0281006624c8fd102ca488c3af8fd2802700340038a568013126400480570b0a039405587d9211900262c2801d0022015420c84990f6e015c0728059015601347148435008a0f740114007801a12640038a890012009c2c2808300ae0074072801f0156421a004c00d003a29943978a3d08fe004402a801314a2176c50580090e8d004e006801d14ca1cac390935d14d5001e1ad800d003a004402a81af0f2211fc20c8a6506da0d9c00c8013087e11a423689f110ce21ac43288a1115e20ac46f808503f207f40cb87af005a017404887ff2246202440d8d19030614ec00380e6802700343c8801d0022015423f841914ca004c302860b0c1a183c28f845b115622c445488ef10da237c6c280ad13e21fc43d782a506f21bec48c869680270074008805500321e4423f841900261d740894019801a0db400e801100aa06bc3c8847f0832299439487250ebe1ebc46f8865115227c41bd808504b20de436e86871b69004e00e801100aa06bc3c882d9003a004402a836d035e1e4423f8419003227c44358865115e237c0428013032d00660068255003a004402a81af0f221064532844d06f20ddc00c8085115622a4477887511be36143f887af054a1bec34b4019803a004402a87910832091c1878760802300343a3824f001a126411b8a0b003a29941b38a3d002200d450f804300320bf448e832d06da09cc1918a2b04e209bc5288d9f081a21f44bb882f1c3205e4a82802b0cb22a2456580448057003400e8a6501c611b4410802b01e5010e006801d14ca282c5358061017a0db41548a5102e628ac1f98f64803300343a34011801a007411b811101aa2994037807b00d201c4236863b12ee41841b6835b07e6100441b88f91c02004402190c5003202d2021c00d00f228545208a2500a6010a03dc071001a120c00e806f01aa2994236863b12ee41841b6835b080220dc47c8e0114ae003400e823702224e645148149149501be006801d01aa2994037848300e225dc2068a5080e30034067406f801a035411b801d14ca01a4037897713fe4314061406f801a10042068a13218a293a034c49908fe01a2008c00d00222872034c00d04ea00d2030c00d1416084c535405981ca02ac824404f816e553c0074017802e04b2011c023016501360398244808b009c0fd40438276028a01bc0372645010603c8d76807700046424035801a00d42418a5c806b003450f403380ae007a018c00d00c100be69b8a50804701cc2ea80ae803700342c2802703d6021c07280fd01563b42009c6dd00d204a2005c03100460034009800b1ed607ac05f802f00360b7c0f580bf055e03b42af8071127a3f847d28f931fda1b3c780402f83d6008c0068013001600bc020850101d900be0178f6a804700340058f6b004600c40f580bf05d600ba018c00b00660452011c00b00ee0454005800d00ee02fc175802305d20104280965d00de004c2538fb31f863f3c7d28f271f2659dc09083691b3500be7d981ef1ead004e0068012803701ec17280be802702ec0058907008a3dac03c85a100fa13ec2d181070026007407e8055250e453c05c803b006a06ac4f5804c8017002c03c8031001601e408a801b1fc204240e5401b801600bc03e84650dea006c0218ce312a5006e00d80d28063168c08a802f828a3daa005cf6b006202340058edb211a00bc84682f720f238d42328123012500be76d82f720f238d400684650ac21bb400e80f91e8601548a788f109c2157c8089037212a00bc369833900b1002e018808d11ce013c0468edb211a0bdc83c890d00161d6404a4031801a026c2668031018e239c2d5873f011602e2063c09b001a0464063808b811603ec84d40c79512031600081148137042483c405984aa0164000823715120434783814d018a04940158815036a4a5a045c5bb1ef9012600680bf01620bac04591a1011602c407d801d00ce1a4c0328049001a02fc01182e305d20bac09c9491294e031c1448f41013630c2063c0cb127e0b3c76e81012435022e0068139151203dc058800d01d202fa024c00d017e02c401182e305d604e488283ec807702ec23280b1001a01f40258a891b4a012401d8045011607241588002816302c402580ec81732a2404b89de814b003405f409986de0d8c51e407b840a00ca03bc201006501267508fe105ee3f3a019c057002b00cc00a807900e223ac06c4033806603ec006807900020122019c079001a000401980498bc603dc5444033806601e400e81051b42132c03c873f0d8e1e7408f8712806701e405d400180f20002012c5d71701005e2d0831080034ab40198001001a009403b8099094e24fc03182370f36037c00e8a65002e))) (q (ReplayFast.packedGroup 5 0x22540008024800f07ac02b80a5000a56a4ab98046800b00140048007049e035a002c05700b600240f5800d00090026000801316f1001e02b805b000a07ac003805b003a02941158061001e0ba4004822b003e0044195800a801308ac00780110012002a003c057000d002e0158031182d002603386e501f61c440058ea100de01c403682b705d2124c1f4893d2939000602b8001046e04540008237047a016c0078109003a00242dc8017002a36640208048802f002c0378ea0802b012c74b40098002001c06540018002002402b801d001e019c372806503d6004c0298b27002a01740138010802b243c587400f81ca04c47f0400980ae04540728079003a3f447ed8065001e1d6c7ea400580523a5a000c00500ae007411580270012000402e8011805a3c02004c0130032301a002c057003a004400480050026323a008c009002600cc6424009800a0024000805500b600440728e9880230024008800100aa016c084806500ce4c7c785803900d6012c01e4011802200540338f0b258e27541738710802b0c442b080448013000411580a500c20024008801504e201640584015800208ac030832b0646007c8db4011a29e0d32004c1d313a9001602b80090002015402d80890e7a025c00285a12be63a5a002c0570012000402a805b00c608ac11e80051d42000411e806f0015001602880e1012e018c3db8015002200dc002401580a203ec01140118002005c03080430035002602b8021002201e4040801f27f2004c01d802b0f6e08ac11e8ef91b1201340278187001201dc00a805f007e00d478d852b005e03c40f4889b187500460098057045632140158011005b015402d804b1df2018474b401b814200b404f400589b600843db85d50009001e00d8006801b003407f4071801a0342037c00d027101a600680fc807f003401f400580ea0012030c00d1db9011e0068075008d017e006805e80bb0034053405b810e001a02cc00d0a01014e1ae800680a321dc003404f801a55f2026c00d0219011672f800680870034a484035801a55a2019d537000d00c606d8006805f0474003402d829e001a015c0dd000d009e006811080330da4003401386e2001a008c00d000e015478080571dba0332007c01f00963f4a004c14700fe023a003c00d003a2994003800900c629ac31c872b000201540078a510ef2104c00880f4801f003400e8a65000e00240318a6b0e56016c9b28a0b001e28ac37f809d06ae0a4c04c8a4d0e9e12348d082fd23b23c2c40e400f801a001c004806314d60074532805b14161cac2148dab149a0d440a98a3c801301d40068007001229ac02780830061) (q (ReplayFast.packedGroup 1 0x6ca004c001218a001e00280088003000408a4005818a000602b800500b6000474b400580b600a4000c05703d6001c034800103d60294ab980048003) (ReplayFast.packedGroup 0 0x3000e087c0004003800a00243cd80030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35119 : (runProg 6 (evenMask 217) (s35119,get4 s35119 0) p35119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h63 h64 h80 h88 h94 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R Z7530 u64 64),(R u1 Z3 1)⟩,⟨Z593,Z4752,Z593,Z593⟩,⟨(R u60 Z1420 60),Z5458,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),Z6550,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z141,Z3618,(R Z7790 u64 64),Z141⟩,⟨Z931,Z4931,Z931,Z931⟩,⟨(R u29 Z1555 29),Z5720,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6760,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z289,Z3976,Z289,Z289⟩,⟨(R u93 Z1077 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1851 104),Z6082,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u56 Z2647 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z483 u42 42),Z4317,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1287 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z6314 u16 16) u80 80),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z2979,(R Z7397 u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,(R Z7590 u44 44),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4784,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5516,Z1442,Z1442⟩,⟨(R u109 Z2320 109),Z6588,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z176,Z3661,(R Z7836 u64 64),Z176⟩,⟨Z979,Z4967,Z979,Z979⟩,⟨(R (R Z1654 u88 88) u94 94),Z5809,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2518 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z317,(R (R Z4047 u63 63) u127 127),Z317,Z317⟩,⟨Z1140,Z5142,Z1140,Z1140⟩,⟨(R Z1894 u39 39),Z6148,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,(R (R Z7078 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4417 u63 63) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1341,Z5330,Z1341,Z1341⟩,⟨(R u106 Z2176 106),(R (R Z6342 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3051 u127 127),(R (R Z7419 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z7629 u64 64),(R u65 Z63 65)⟩,⟨(R Z746 u16 16),Z4814,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1471 29),Z5554,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),Z6666,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z193,Z3762,Z193,Z193⟩,⟨Z998,Z5016,Z998,Z998⟩,⟨(R Z1736 u42 42),Z5980,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),Z6843,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z4130,Z343,Z343⟩,⟨(R Z1196 u88 88),Z5194,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1951 104),Z6212,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2780,(R Z7154 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z541,(R (R Z4511 u63 63) u127 127),Z541,Z541⟩,⟨Z1375,Z5371,Z1375,Z1375⟩,⟨(R Z2212 u44 44),Z6408,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3180 u64 64),(R (R Z7451 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R Z7748 u44 44),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4871,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5638,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6726,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z264,Z3860,Z264,Z264⟩,⟨Z1024,(R (R Z5072 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1815,Z6024,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6874,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z4254,Z406,Z406⟩,⟨(R u24 Z1213 24),(R (R Z5234 u63 63) u127 127),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6270,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7294 u16 16) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z560,Z4604,Z560,Z560⟩,⟨Z1401,Z5422,Z1401,Z1401⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7536,(R u1 Z18 1)⟩,⟨Z601,Z4759,Z601,Z601⟩,⟨Z1424,Z5464,Z1424,Z1424⟩,⟨(R u45 Z2305 45),Z6558,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z160,Z3633,(R Z7820 u44 44),Z160⟩,⟨Z936,Z4939,Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),(R Z6772 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨(R u104 Z1855 104),Z6106,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7033 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z489 106),Z4336,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1304,Z5313,Z1304,Z1304⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2992 106),(R (R Z7402 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R Z7596 u64 64),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4797,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,Z5523,Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z6630 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z181,Z3716,(R Z7850 u64 64),Z181⟩,⟨Z985,Z4977,Z985,Z985⟩,⟨Z1659,(R (R Z5856 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6801,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z4072,Z328,Z328⟩,⟨(R Z1146 u94 94),Z5152,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6160,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2746 56),Z7086,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z518,Z4436,Z518,Z518⟩,⟨Z1349,(R (R Z5339 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u106 Z2180 106),Z6350,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3067 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7712 u44 44),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),Z4820,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1475 29),Z5579,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6676,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1002 24),(R (R Z5028 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u106 Z1758 106),Z5996,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2557 113),Z6852,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z4156,Z347,Z347⟩,⟨Z1200,Z5206,Z1200,Z1200⟩,⟨(R u104 Z1961 104),(R Z6232 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2784 u120 120),(R Z7169 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z545,Z4531,Z545,Z545⟩,⟨Z1384,Z5385,Z1384,Z1384⟩,⟨Z2220,Z6416,Z2220,Z2220⟩,⟨Z3195,(R (R Z7456 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z7754,(R u1 Z104 1)⟩,⟨Z906,(R (R Z4897 u63 63) u127 127),Z906,Z906⟩,⟨(R u29 Z1501 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6734,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1031,Z5076,Z1031,Z1031⟩,⟨Z1828,Z6034,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6879,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4272,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5249,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u103 Z2016 103),Z6284,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2928 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,(R (R Z4691 u63 63) u127 127),Z564,Z564⟩,⟨Z1408,(R (R Z5430 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u106 Z2269 106),Z6516,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3320,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R (R Z7551 u44 44) u64 64),(R u65 Z22 65)⟩,⟨Z611,Z4770,Z611,Z611⟩,⟨(R u60 Z1428 60),Z5475,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2312 45),(R Z6568 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z164,Z3641,(R (R Z7826 u44 44) u64 64),Z164⟩,⟨Z959,(R (R Z4951 u63 63) u127 127),Z959,Z959⟩,⟨(R u93 Z1590 93),Z5756,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z297,Z4001,Z297,Z297⟩,⟨(R u24 Z1107 24),Z5122,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1860,Z6126,Z1860,Z1860⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7067 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z496,Z4364,Z496,Z496⟩,⟨Z1322,Z5317,Z1322,Z1322⟩,⟨(R u106 Z2164 106),(R (R Z6327 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3009 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R Z7604 u64 64),(R u1 Z39 1)⟩,⟨(R Z695 u16 16),Z4801,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1460,(R (R Z5531 u63 63) u127 127),Z1460,Z1460⟩,⟨Z2329,(R Z6644 u44 44),Z2329,Z2329⟩⟩,⟨⟨Z185,Z3724,Z185,Z185⟩,⟨(R u24 Z990 24),Z4982,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6808,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z332,Z4104,Z332,Z332⟩,⟨(R u24 Z1154 24),Z5163,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1934,Z6178,Z1934,Z1934⟩,⟨Z2751,(R Z7100 u44 44),Z2751,Z2751⟩⟩,⟨⟨Z524,(R (R Z4467 u63 63) u127 127),Z524,Z524⟩,⟨(R Z1356 u94 94),Z5347,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u106 Z2185 106),Z6368,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R (R Z7717 u44 44) u64 64),(R u65 Z71 65)⟩,⟨Z776,(R (R Z4837 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1483 29),Z5593,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6692,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1006 24),Z5049,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1788 u39 39),Z6008,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6863 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4188 u63 63) u127 127),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5213,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1967,Z6244,Z1967,Z1967⟩,⟨(R u56 Z2791 56),(R (R Z7196 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z550,(R (R Z4551 u63 63) u127 127),Z550,Z550⟩,⟨Z1390,(R (R Z5407 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2225,Z6430,Z2225,Z2225⟩,⟨(R Z3208 u94 94),(R (R (R Z7468 u16 16) u44 44) u80 80),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R Z7776 u44 44),(R u65 Z118 65)⟩,⟨Z921,Z4910,Z921,Z921⟩,⟨(R u29 Z1505 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z6744,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨(R Z1038 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6050,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2617 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z4278,Z455,Z455⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5258,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u103 Z2029 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2942,Z7323,Z2942,Z2942⟩⟩,⟨⟨Z573,(R (R Z4730 u63 63) u127 127),Z573,Z573⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨Z2277,Z6528,Z2277,Z2277⟩,⟨Z3327,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7581 u44 44),(R u65 Z26 65)⟩,⟨Z615,Z4775,Z615,Z615⟩,⟨(R u60 Z1432 60),(R (R Z5498 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z6580,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z172,Z3649,(R (R Z7831 u44 44) u64 64),Z172⟩,⟨Z968,Z4960,Z968,Z968⟩,⟨Z1606,Z5781,Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z302,Z4016,Z302,Z302⟩,⟨Z1120,Z5136,Z1120,Z1120⟩,⟨Z1864,Z6136,Z1864,Z1864⟩,⟨(R u113 Z2708 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4374,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1329,Z5325,Z1329,Z1329⟩,⟨(R u106 Z2171 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7414 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7618,(R u1 Z43 1)⟩,⟨(R (R Z721 u80 80) u94 94),Z4808,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1464 u124 124),Z5540,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2337 45),Z6654,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨(R u24 Z994 24),(R (R Z5001 u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6815,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4120 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1167,(R (R Z5182 u63 63) u127 127),Z1167,Z1167⟩,⟨(R Z1946 u40 40),Z6198,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2770,(R Z7138 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z530,Z4476,Z530,Z530⟩,⟨Z1363,Z5358,Z1363,Z1363⟩,⟨Z2189,Z6386,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R Z7732 u64 64),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4850,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),Z6704,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z3842,Z256,Z256⟩,⟨Z1017,Z5062,Z1017,Z1017⟩,⟨Z1800,Z6016,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R Z6867 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4232,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1209 24),Z5224,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6256,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u56 Z2841 56),Z7254,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z556,(R (R Z4587 u63 63) u127 127),Z556,Z556⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨Z2232,(R Z6448 u64 64),Z2232,Z2232⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7472 u16 16) u44 44) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7781 u44 44) u64 64),(R u65 Z128 65)⟩,⟨Z926,Z4923,Z926,Z926⟩,⟨(R u29 Z1509 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2472 104),Z6750,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R u29 Z1044 29),Z5091,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R Z6074 u44 44),Z1847,Z1847⟩,⟨(R u60 Z2637 60),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z465,(R (R Z4312 u63 63) u127 127),Z465,Z465⟩,⟨(R u29 Z1267 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z6309 u16 16) u80 80),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u60 Z2959 60),(R Z7352 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4737,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1416,Z5445,Z1416,Z1416⟩,⟨Z2286,(R Z6542 u44 44),Z2286,Z2286⟩,⟨Z3337,Z7495,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7532 u44 44),(R u1 Z4 1)⟩,⟨Z594,Z4754,Z594,Z594⟩,⟨Z1421,Z5459,Z1421,Z1421⟩,⟨(R u45 Z2302 45),Z6552,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z152,Z3619,(R Z7793 u64 64),Z152⟩,⟨Z932,Z4932,Z932,Z932⟩,⟨(R u29 Z1556 29),Z5723,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z290,Z3980,Z290,Z290⟩,⟨(R u93 Z1082 93),Z5102,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z6086,Z1852,Z1852⟩,⟨(R u60 Z2648 60),(R Z6952 u44 44),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z484 u42 42),Z4325,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 Z1292 93),Z5305,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,(R (R Z6315 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u106 Z2989 106),(R (R Z7398 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7592,(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4785,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,Z5519,Z1444,Z1444⟩,⟨(R u109 Z2321 109),Z6592,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z177,Z3672,(R Z7842 u64 64),Z177⟩,⟨Z980,Z4968,Z980,Z980⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5810 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u113 Z2519 113),Z6793,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z321,(R (R Z4048 u63 63) u127 127),Z321,Z321⟩,⟨(R (R Z1142 u88 88) u94 94),Z5143,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6150,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2736 56),(R (R Z7079 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4418 u63 63) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1343,Z5334,Z1343,Z1343⟩,⟨(R u106 Z2177 106),(R (R Z6344 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3054 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R Z7696 u64 64),(R u65 Z64 65)⟩,⟨(R Z747 u16 16),Z4815,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1472 29),Z5557,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),(R Z6670 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨Z999,(R (R Z5020 u63 63) u127 127),Z999,Z999⟩,⟨(R Z1737 u42 42),Z5986,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4132,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1197 u88 88),Z5196,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1953 104),Z6218,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2781 u120 120),(R (R Z7157 u44 44) u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z542,(R (R Z4512 u63 63) u127 127),Z542,Z542⟩,⟨Z1380,(R (R Z5372 u63 63) u127 127),Z1380,Z1380⟩,⟨(R Z2213 u44 44),Z6410,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3181 u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R Z7749 u44 44),(R u1 Z101 1)⟩,⟨Z883,Z4874,Z883,Z883⟩,⟨(R u93 Z1497 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6731,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z265,Z3861,Z265,Z265⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨Z1818,(R Z6026 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6875,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5242,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6272,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u49 Z2895 49),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z561,Z4616,Z561,Z561⟩,⟨Z1402,Z5425,Z1402,Z1402⟩,⟨Z2239,(R Z6508 u44 44),Z2239,Z2239⟩,⟨Z3317,(R (R Z7479 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7537,(R u65 Z19 65)⟩,⟨Z605,(R (R Z4767 u63 63) u127 127),Z605,Z605⟩,⟨Z1425,Z5468,Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6560,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z161,Z3635,(R Z7821 u44 44),Z161⟩,⟨Z941,Z4940,Z941,Z941⟩,⟨(R u93 Z1580 93),Z5745,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6775,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z294,Z3992,Z294,Z294⟩,⟨Z1101,Z5110,Z1101,Z1101⟩,⟨(R u104 Z1856 104),(R (R Z6110 u16 16) u80 80),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7053 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z491,Z4350,Z491,Z491⟩,⟨Z1307,Z5314,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),(R (R (R Z7404 u16 16) u44 44) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7598 u44 44),(R u1 Z36 1)⟩,⟨Z671,(R (R Z4798 u63 63) u127 127),Z671,Z671⟩,⟨Z1451,Z5526,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6632 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z182,Z3718,(R Z7851 u64 64),Z182⟩,⟨Z986,(R (R Z4978 u63 63) u127 127),Z986,Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5862 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6802,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,Z4077,Z329,Z329⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5156 u63 63) u127 127),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6172,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2748 56),(R Z7094 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z519,Z4447,Z519,Z519⟩,⟨Z1353,Z5340,Z1353,Z1353⟩,⟨(R u106 Z2182 106),Z6358,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z7437 u16 16) u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7713 u44 44),(R u65 Z68 65)⟩,⟨(R Z772 u80 80),Z4824,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1476 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6678,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1003,Z5042,Z1003,Z1003⟩,⟨Z1761,(R Z6002 u44 44),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6853,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z4184,Z353,Z353⟩,⟨(R u24 Z1202 24),(R (R Z5207 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1962 104),(R (R Z6234 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2785,(R Z7172 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z546,Z4545,Z546,Z546⟩,⟨Z1385,Z5388,Z1385,Z1385⟩,⟨Z2221,(R Z6424 u44 44),Z2221,Z2221⟩,⟨Z3198,(R (R Z7458 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R Z7758 u64 64),(R u65 Z115 65)⟩,⟨Z907,(R (R Z4903 u63 63) u127 127),Z907,Z907⟩,⟨(R u29 Z1502 29),Z5661,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6739,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1035,Z5077,Z1035,Z1035⟩,⟨Z1834,(R (R Z6042 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z6880 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4273,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1218 24),Z5253,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2019 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2933 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,(R (R Z4692 u63 63) u127 127),Z565,Z565⟩,⟨Z1409,Z5431,Z1409,Z1409⟩,⟨(R u106 Z2270 106),Z6518,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3321,(R (R Z7484 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,Z7552,(R u65 Z23 65)⟩,⟨(R Z612 u80 80),Z4771,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),Z5476,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R Z6574 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z165,Z3642,(R Z7828 u44 44),Z165⟩,⟨Z960,Z4952,Z960,Z960⟩,⟨(R u93 Z1591 93),Z5759,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z4005,Z298,Z298⟩,⟨(R u24 Z1108 24),(R (R Z5126 u63 63) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1861 104),Z6128,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z497,(R (R Z4366 u63 63) u127 127),Z497,Z497⟩,⟨Z1323,Z5318,Z1323,Z1323⟩,⟨(R u106 Z2165 106),(R (R Z6328 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3041,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R Z7614 u44 44),(R u1 Z40 1)⟩,⟨Z696,Z4802,Z696,Z696⟩,⟨(R Z1461 u124 124),Z5532,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2331 45),(R Z6648 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z186,Z3733,Z186,Z186⟩,⟨Z991,Z4986,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6809,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4117 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1155 24),(R (R Z5164 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1941,Z6184,Z1941,Z1941⟩,⟨Z2754,(R Z7106 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z525,(R (R Z4468 u63 63) u127 127),Z525,Z525⟩,⟨(R Z1358 u94 94),Z5350,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u106 Z2186 106),(R Z6374 u44 44),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3503,(R Z7722 u64 64),Z87⟩,⟨(R u49 (R u1 Z840 1) 49),Z4838,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5596,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z6696,Z2382,Z2382⟩⟩,⟨⟨Z244,Z3828,Z244,Z244⟩,⟨(R u24 Z1007 24),(R (R Z5050 u63 63) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6864 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4198,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1206 24),Z5220,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1969,Z6251,Z1969,Z1969⟩,⟨(R u103 Z2829 103),(R (R Z7197 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,(R (R Z4552 u63 63) u127 127),Z551,Z551⟩,⟨Z1391,Z5410,Z1391,Z1391⟩,⟨Z2229,Z6434,Z2229,Z2229⟩,⟨(R Z3209 u94 94),(R (R (R Z7469 u16 16) u44 44) u80 80),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R Z7777 u44 44),(R u65 Z125 65)⟩,⟨Z922,Z4912,Z922,Z922⟩,⟨(R u29 Z1506 29),Z5693,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6745,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z282,Z3876,Z282,Z282⟩,⟨(R Z1040 u88 88),Z5088,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6062,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2626,(R (R Z6933 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z459,Z4280,Z459,Z459⟩,⟨(R u24 Z1222 24),Z5259,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z6306 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2946,(R Z7325 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z579,(R (R Z4731 u63 63) u127 127),Z579,Z579⟩,⟨Z1413,Z5441,Z1413,Z1413⟩,⟨(R u106 Z2279 106),(R Z6532 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3328,Z7490,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,Z7582,(R u65 Z27 65)⟩,⟨(R Z616 u80 80),Z4779,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1433 60),Z5501,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2317 109),Z6582,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z173,Z3651,(R (R Z7832 u44 44) u64 64),Z173⟩,⟨Z969,Z4961,Z969,Z969⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5782 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,⟨Z1127,(R (R Z5137 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1868,(R Z6142 u44 44),Z1868,Z1868⟩,⟨(R u113 Z2713 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4384,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1330,(R (R Z5326 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u106 Z2172 106),(R (R Z6336 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z7622 u64 64),(R u1 Z44 1)⟩,⟨(R Z722 u94 94),Z4811,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1465 u124 124),(R (R Z5541 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2338 45),Z6656,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,⟨(R u24 Z995 24),Z5007,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6817 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z4123,Z340,Z340⟩,⟨Z1191,(R (R Z5186 u63 63) u127 127),Z1191,Z1191⟩,⟨(R Z1947 u40 40),Z6200,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2777,Z7140,Z2777,Z2777⟩⟩,⟨⟨Z531,Z4477,Z531,Z531⟩,⟨Z1368,Z5361,Z1368,Z1368⟩,⟨Z2209,Z6390,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R Z7734 u44 44),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4857,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z6708 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1018,Z5064,Z1018,Z1018⟩,⟨(R u103 Z1808 103),Z6018,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4250 u63 63) u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5229,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6258,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7260,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z557,(R (R Z4588 u63 63) u127 127),Z557,Z557⟩,⟨Z1395,Z5419,Z1395,Z1395⟩,⟨Z2235,Z6494,Z2235,Z2235⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R Z7786 u64 64),(R u65 Z129 65)⟩,⟨Z927,Z4924,Z927,Z927⟩,⟨(R u29 Z1510 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2475 104),Z6751,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨(R u29 Z1057 29),Z5093,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,(R Z6076 u44 44),Z1848,Z1848⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z6940 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z471,Z4313,Z471,Z471⟩,⟨Z1278,(R (R Z5276 u63 63) u127 127),Z1278,Z1278⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6310 u16 16) u80 80),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u60 Z2961 60),(R Z7381 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z589 u44 44),Z4740,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u60 Z1417 60),Z5452,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2293 u124 124),(R Z6544 u44 44),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3339,Z7496,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z7534,(R u1 Z8 1)⟩,⟨Z599,Z4756,Z599,Z599⟩,⟨(R u60 Z1422 60),Z5462,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2303 45),Z6554,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z158,Z3620,(R Z7796 u64 64),Z158⟩,⟨Z933,(R (R Z4936 u63 63) u127 127),Z933,Z933⟩,⟨(R u29 Z1564 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),Z6766,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z291,Z3986,Z291,Z291⟩,⟨(R u93 Z1083 93),Z5103,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R Z6098 u64 64),Z1853,Z1853⟩,⟨Z2664,(R Z7017 u44 44),Z2664,Z2664⟩⟩,⟨⟨Z486,Z4332,Z486,Z486⟩,⟨(R u93 Z1293 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2990,(R (R Z7400 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z7593,(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4787,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,(R (R Z5520 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3675,(R Z7845 u64 64),Z178⟩,⟨Z983,Z4970,Z983,Z983⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R Z5816 u63 63) u127 127),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2521 113),Z6797,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4064,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5146,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2737 56),(R (R Z7080 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z506,(R (R Z4420 u63 63) u127 127),Z506,Z506⟩,⟨Z1347,Z5335,Z1347,Z1347⟩,⟨(R u106 Z2178 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3056 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R Z7698 u44 44),(R u65 Z65 65)⟩,⟨(R Z748 u16 16),Z4816,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R Z6672 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1000 24),Z5023,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u106 Z1749 106),Z5990,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2555 113),(R Z6849 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4136,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1198 u88 88),Z5197,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1954 104),Z6224,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2782 u120 120),Z7158,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z543,Z4516,Z543,Z543⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨(R Z2214 u44 44),Z6412,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3182 u64 64),(R (R (R Z7454 u16 16) u44 44) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R Z7750 u44 44),(R u1 Z102 1)⟩,⟨Z894,(R (R Z4875 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1498 93),Z5645,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6732,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z267,Z3863,Z267,Z267⟩,⟨Z1029,Z5074,Z1029,Z1029⟩,⟨Z1821,(R Z6028 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z6877 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4258,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1215 24),(R (R Z5246 u63 63) u127 127),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6278,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u49 Z2902 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z562,(R (R Z4619 u63 63) u127 127),Z562,Z562⟩,⟨Z1406,Z5426,Z1406,Z1406⟩,⟨Z2240,Z6510,Z2240,Z2240⟩,⟨Z3318,(R (R Z7480 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7538 u64 64),(R u65 Z20 65)⟩,⟨Z606,Z4768,Z606,Z606⟩,⟨(R u60 Z1426 60),Z5471,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2309 45),Z6564,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z162,Z3637,(R (R Z7822 u44 44) u64 64),Z162⟩,⟨Z957,Z4941,Z957,Z957⟩,⟨(R u93 Z1581 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z295,Z3996,Z295,Z295⟩,⟨Z1105,Z5113,Z1105,Z1105⟩,⟨(R u104 Z1857 104),Z6114,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2677 u120 120),Z7058,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4352,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1311,Z5315,Z1311,Z1311⟩,⟨(R u109 Z2122 109),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z7405 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,Z7600,(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z4799,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1453,Z5527,Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R Z6638 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z183,Z3719,Z183,Z183⟩,⟨Z988,Z4979,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5868 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6803,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4084,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1148,Z5159,Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R (R Z6173 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2749 56),Z7097,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z521,Z4452,Z521,Z521⟩,⟨(R Z1354 u94 94),Z5341,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u106 Z2183 106),Z6362,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z7715 u44 44),(R u65 Z69 65)⟩,⟨(R Z773 u80 80),(R (R Z4825 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z6680,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3801,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1004,Z5045,Z1004,Z1004⟩,⟨Z1765,(R Z6004 u44 44),Z1765,Z1765⟩,⟨Z2575,Z6854,Z2575,Z2575⟩⟩,⟨⟨Z354,(R (R Z4186 u63 63) u127 127),Z354,Z354⟩,⟨(R u24 Z1203 24),Z5208,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z1963 104),(R (R Z6235 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2786 u120 120),(R (R Z7192 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z547,(R (R Z4549 u63 63) u127 127),Z547,Z547⟩,⟨Z1388,(R (R Z5389 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2223,Z6426,Z2223,Z2223⟩,⟨Z3205,(R (R Z7459 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R Z7762 u64 64),(R u65 Z116 65)⟩,⟨Z908,Z4904,Z908,Z908⟩,⟨(R u29 Z1503 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6741 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R Z1036 u88 88),Z5078,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6044 u16 16) u80 80),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2615 113),(R Z6883 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4274,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5256,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u103 Z2021 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2934 113),Z7309,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R (R Z4707 u63 63) u127 127),Z567,Z567⟩,⟨Z1410,Z5432,Z1410,Z1410⟩,⟨(R u106 Z2272 106),Z6520,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3323,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,(R Z7560 u64 64),(R u65 Z24 65)⟩,⟨(R Z613 u80 80),Z4772,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,Z5479,Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R Z6576 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z166,Z3644,(R (R Z7829 u44 44) u64 64),Z166⟩,⟨Z962,Z4955,Z962,Z962⟩,⟨(R u93 Z1593 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z299,Z4010,Z299,Z299⟩,⟨(R u24 Z1111 24),Z5127,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1862 104),Z6130,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2682 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4368 u63 63) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1327,Z5321,Z1327,Z1327⟩,⟨(R u106 Z2166 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3045,(R (R Z7412 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R Z7616 u44 44),(R u1 Z41 1)⟩,⟨(R (R Z718 u80 80) u94 94),Z4803,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1462 u124 124),Z5533,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z6650 u44 44) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z187,Z3735,Z187,Z187⟩,⟨Z992,(R (R Z4990 u63 63) u127 127),Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5968,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6811 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z334,(R (R Z4118 u63 63) u127 127),Z334,Z334⟩,⟨(R u24 Z1158 24),Z5178,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1943,Z6194,Z1943,Z1943⟩,⟨Z2768,(R Z7127 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z528,Z4469,Z528,Z528⟩,⟨(R Z1359 u94 94),(R (R Z5351 u63 63) u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u106 Z2187 106),Z6378,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7444 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R Z7726 u64 64),Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4847,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R Z6698 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u24 Z1008 24),(R (R Z5056 u63 63) u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1791 u39 39),Z6012,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6865 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4211,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1207 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1975,Z6252,Z1975,Z1975⟩,⟨(R u103 Z2832 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨Z1392,(R (R Z5411 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2230,Z6440,Z2230,Z2230⟩,⟨Z3306,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R Z7778 u44 44),(R u65 Z126 65)⟩,⟨Z923,(R (R Z4920 u63 63) u127 127),Z923,Z923⟩,⟨(R u29 Z1507 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2466 104),Z6746,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨(R Z1041 u88 88),Z5089,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1845 104),Z6064,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2628,(R (R Z6936 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z460,Z4296,Z460,Z460⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6307 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z2947 60),(R Z7346 u44 44),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4732 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1414,(R (R Z5442 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u106 Z2281 106),Z6534,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3333,Z7491,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R Z7587 u64 64),(R u65 Z28 65)⟩,⟨(R Z617 u80 80),Z4782,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1440,(R (R Z5502 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z6584,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z174,Z3653,Z7833,Z174⟩,⟨Z971,Z4964,Z971,Z971⟩,⟨Z1639,(R (R Z5788 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,(R (R Z4045 u63 63) u127 127),Z308,Z308⟩,⟨Z1128,Z5138,Z1128,Z1128⟩,⟨Z1871,(R Z6144 u44 44),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z4388,Z502,Z502⟩,⟨Z1335,Z5328,Z1335,Z1335⟩,⟨(R u106 Z2174 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3049 u124 124),(R (R Z7417 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7623,(R u1 Z45 1)⟩,⟨Z724,(R (R Z4812 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1468 29),Z5542,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),Z6658,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z191,Z3760,Z191,Z191⟩,⟨(R u24 Z996 24),Z5010,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1725,Z5976,Z1725,Z1725⟩,⟨(R u113 Z2551 113),(R Z6838 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4126,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1193,(R (R Z5192 u63 63) u127 127),Z1193,Z1193⟩,⟨(R Z1948 u40 40),(R Z6208 u44 44),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2778,Z7143,Z2778,Z2778⟩⟩,⟨⟨Z536,Z4491,Z536,Z536⟩,⟨Z1369,(R (R Z5362 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z6394,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3158,(R (R Z7449 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,Z7738,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4858 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5620,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6712 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨Z1019,Z5068,Z1019,Z1019⟩,⟨(R u103 Z1809 103),Z6020,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4251 u63 63) u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5230,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6260,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7277 u44 44) u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z558,Z4600,Z558,Z558⟩,⟨Z1396,Z5420,Z1396,Z1396⟩,⟨Z2236,Z6496,Z2236,Z2236⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7474 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7787,(R u65 Z130 65)⟩,⟨Z928,Z4925,Z928,Z928⟩,⟨Z1553,(R (R Z5716 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u104 Z2478 104),Z6755,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z287,Z3938,Z287,Z287⟩,⟨(R u93 Z1070 93),Z5096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1849 104),Z6078,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6941 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z473,Z4314,Z473,Z473⟩,⟨(R u93 Z1281 93),Z5283,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z6311 u16 16) u80 80),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R Z2971 u42 42),(R (R Z7382 u44 44) u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4750 u63 63) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1418,(R (R Z5453 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7535,(R u1 Z12 1)⟩,⟨Z600,Z4757,Z600,Z600⟩,⟨(R u60 Z1423 60),(R (R Z5463 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2304 45),Z6556,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z159,Z3632,(R Z7818 u44 44),Z159⟩,⟨Z934,Z4937,Z934,Z934⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6770,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3988,Z292,Z292⟩,⟨Z1091,Z5104,Z1091,Z1091⟩,⟨Z1854,Z6102,Z1854,Z1854⟩,⟨Z2670,(R (R Z7021 u44 44) u64 64),Z2670,Z2670⟩⟩,⟨⟨Z488,Z4334,Z488,Z488⟩,⟨(R u93 Z1299 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2991 106),(R (R Z7401 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z7595,(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4788,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨(R u109 Z2323 109),(R Z6600 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z179,Z3677,(R Z7847 u64 64),Z179⟩,⟨Z984,Z4973,Z984,Z984⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z5855,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨Z2522,(R Z6799 u44 44),Z2522,Z2522⟩⟩,⟨⟨(R Z325 u39 39),Z4066,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5147 u63 63) u127 127),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z1906 109),Z6156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨Z1348,Z5338,Z1348,Z1348⟩,⟨(R u106 Z2179 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3061 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R Z7704 u64 64),(R u65 Z66 65)⟩,⟨Z750,Z4817,Z750,Z750⟩,⟨(R u29 Z1474 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6674,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1001 24),Z5027,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 Z1756 106),Z5994,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2556 113),Z6851,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4143,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1199 u88 88),Z5203,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,Z6228,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R Z7166 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z544,Z4529,Z544,Z544⟩,⟨Z1383,(R (R Z5381 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2217,Z6414,Z2217,Z2217⟩,⟨Z3183,(R (R Z7455 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R (R Z7753 u44 44) u64 64),(R u1 Z103 1)⟩,⟨Z904,(R (R Z4893 u63 63) u127 127),Z904,Z904⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5646 u63 63) u127 127),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨Z2435,(R (R Z6733 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z268,Z3864,Z268,Z268⟩,⟨Z1030,Z5075,Z1030,Z1030⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6878,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4265,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5247,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u103 Z2015 103),Z6280,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2921 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,(R (R Z4620 u63 63) u127 127),Z563,Z563⟩,⟨Z1407,Z5429,Z1407,Z1407⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨Z3319,(R (R Z7481 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R Z7547 u44 44),(R u65 Z21 65)⟩,⟨Z607,Z4769,Z607,Z607⟩,⟨Z1427,(R (R Z5472 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2310 45),(R Z6566 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z163,Z3639,(R Z7824 u44 44),Z163⟩,⟨Z958,Z4947,Z958,Z958⟩,⟨(R u93 Z1582 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z4000,Z296,Z296⟩,⟨(R u24 Z1106 24),(R (R Z5114 u63 63) u127 127),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1858,Z6118,Z1858,Z1858⟩,⟨(R Z2678 u124 124),Z7059,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4361,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1321,Z5316,Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3007 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z7601,(R u1 Z38 1)⟩,⟨(R Z694 u16 16),Z4800,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1456,Z5530,Z1456,Z1456⟩,⟨(R u109 Z2328 109),(R Z6640 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z184,Z3722,Z184,Z184⟩,⟨Z989,Z4980,Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6805 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,⟨(R u24 Z1151 24),Z5160,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1924,(R (R Z6174 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u56 Z2750 56),Z7098,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z522,(R (R Z4466 u63 63) u127 127),Z522,Z522⟩,⟨(R Z1355 u94 94),Z5342,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u106 Z2184 106),Z6366,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R Z7716 u44 44),(R u65 Z70 65)⟩,⟨(R Z774 u80 80),Z4826,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1479 29),Z5587,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2364 109),(R Z6688 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3803,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1005,(R (R Z5046 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨(R u49 Z2576 49),(R Z6855 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4187 u63 63) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1204 24),Z5211,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z1966 104),Z6238,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2787,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z548,(R (R Z4550 u63 63) u127 127),Z548,Z548⟩,⟨Z1389,Z5403,Z1389,Z1389⟩,⟨Z2224,Z6428,Z2224,Z2224⟩,⟨(R Z3207 u94 94),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R Z7765 u64 64),(R u65 Z117 65)⟩,⟨Z920,Z4907,Z920,Z920⟩,⟨(R u29 Z1504 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6743,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R Z1037 u88 88),Z5083,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6046,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2616 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4276,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5257 u63 63) u127 127),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u103 Z2022 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),Z7321,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z568,(R (R Z4708 u63 63) u127 127),Z568,Z568⟩,⟨Z1411,Z5434,Z1411,Z1411⟩,⟨Z2275,Z6524,Z2275,Z2275⟩,⟨Z3325,(R (R Z7486 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R Z7563 u64 64),(R u65 Z25 65)⟩,⟨(R Z614 u80 80),Z4773,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1431 60),(R (R Z5480 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),Z6578,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z167,Z3645,(R Z7830 u44 44),Z167⟩,⟨Z967,Z4957,Z967,Z967⟩,⟨(R Z1604 u127 127),(R (R Z5778 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2513 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,⟨Z1114,Z5129,Z1114,Z1114⟩,⟨(R u104 Z1863 104),Z6134,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2705,(R (R Z7072 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z499,Z4370,Z499,Z499⟩,⟨Z1328,Z5322,Z1328,Z1328⟩,⟨(R u106 Z2170 106),(R (R Z6332 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7413 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R (R Z7617 u44 44) u64 64),(R u1 Z42 1)⟩,⟨(R (R Z720 u80 80) u94 94),Z4804,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R Z1463 u124 124),Z5537,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z6652 u44 44) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨Z993,Z4991,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6813,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4119 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1160,Z5181,Z1160,Z1160⟩,⟨(R Z1945 u40 40),Z6196,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2769,(R Z7136 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z529,Z4471,Z529,Z529⟩,⟨Z1360,Z5352,Z1360,Z1360⟩,⟨(R u106 Z2188 106),Z6382,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R Z7729 u64 64),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4848 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z5603,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z6700 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨Z1009,Z5058,Z1009,Z1009⟩,⟨(R u103 Z1796 103),Z6014,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R Z6866 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z380,Z4216,Z380,Z380⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5223,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6254,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z555,Z4584,Z555,Z555⟩,⟨Z1393,(R (R Z5417 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2231,Z6444,Z2231,Z2231⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R Z7780 u44 44),(R u65 Z127 65)⟩,⟨Z924,Z4921,Z924,Z924⟩,⟨(R u29 Z1508 29),Z5700,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 Z2469 104),(R Z6747 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,⟨Z1042,Z5090,Z1042,Z1042⟩,⟨Z1846,Z6066,Z1846,Z1846⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6937 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z462,(R (R Z4310 u63 63) u127 127),Z462,Z462⟩,⟨(R u29 Z1255 29),Z5266,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z6308 u16 16) u80 80),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u60 Z2950 60),Z7351,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4734,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1415,Z5443,Z1415,Z1415⟩,⟨(R u106 Z2283 106),Z6536,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3335,Z7492,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,Z7588,(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4783 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,(R (R Z5508 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z175,Z3656,Z7834,Z175⟩,⟨Z972,(R (R Z4965 u63 63) u127 127),Z972,Z972⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z5806 u63 63) u127 127),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2517 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z314,(R (R Z4046 u63 63) u127 127),Z314,Z314⟩,⟨Z1131,Z5139,Z1131,Z1131⟩,⟨(R u45 Z1879 45),Z6146,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2731,(R (R Z7077 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u106 Z503 106),Z4400,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1336,Z5329,Z1336,Z1336⟩,⟨(R u106 Z2175 106),(R (R Z6340 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7418 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7626 u64 64),(R u65 Z62 65)⟩,⟨(R Z745 u16 16),Z4813,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5550 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6662,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z192,Z3761,Z192,Z192⟩,⟨Z997,(R (R Z5011 u63 63) u127 127),Z997,Z997⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6841 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4128,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1195 u88 88),Z5193,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1950 u40 40),Z6210,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2779,(R Z7144 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z539,(R (R Z4510 u63 63) u127 127),Z539,Z539⟩,⟨Z1370,Z5368,Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z6406,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3179 u64 64),(R (R Z7450 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R Z7740 u64 64),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4867 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z263,Z3858,Z263,Z263⟩,⟨Z1023,Z5071,Z1023,Z1023⟩,⟨(R u103 Z1810 103),Z6022,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R Z6873 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4252 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1212 24),Z5233,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z6268 u44 44),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7278,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z559,Z4602,Z559,Z559⟩,⟨Z1400,Z5421,Z1400,Z1400⟩,⟨Z2237,Z6498,Z2237,Z2237⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7477 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z7788,Z139⟩,⟨Z930,Z4926,Z930,Z930⟩,⟨(R u29 Z1554 29),Z5719,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2484 u80 80),Z6759,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z288,Z3954,Z288,Z288⟩,⟨(R u93 Z1076 93),Z5100,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1850 104),Z6080,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z6944 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z476,Z4316,Z476,Z476⟩,⟨(R u93 Z1286 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2069 104),(R (R Z6312 u16 16) u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u106 Z2978 106),(R Z7394 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4751,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1419,Z5455,Z1419,Z1419⟩,⟨(R u45 Z2298 45),Z6548,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,(R Z7521 u64 64),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35119 ok35119)
