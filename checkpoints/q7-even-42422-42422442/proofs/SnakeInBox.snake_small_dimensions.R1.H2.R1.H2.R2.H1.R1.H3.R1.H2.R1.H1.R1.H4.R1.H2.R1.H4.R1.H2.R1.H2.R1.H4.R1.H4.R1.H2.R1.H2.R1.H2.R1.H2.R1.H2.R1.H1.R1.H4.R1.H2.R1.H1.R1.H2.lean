import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 7305649325995941199894) (lf 57349)) (node (lf 88859811120685952352403462) (lf 878307492533633076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 6641602572536254922782) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1130538755527983112) (lf 1925283) (lf 1925283))) (node (node (lf 40133852274697) (lf 3342691) (lf 135256305746036) (lf 40133852274697)) (node (lf 11611234445) (lf 117655261069347) (lf 11611234445) (lf 11611234445)) (node (lf 12101532526851584983048) (lf 7379508369780556333096) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449960491) (lf 1130531060959739942) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389073414974177288) (lf 117653515821072) (lf 9002902928456405270596) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 963865983540641808) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040648847) (lf 963864885774172204) (lf 16040648847) (lf 16040648847)) (node (lf 68727329300533) (lf 114358336749576) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1253401) (lf 963877533244899358) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 7084324427007554584600) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255881) (lf 7896107283534492270646) (lf 15101255881) (lf 15101255881)) (node (lf 3293443) (lf 7231862344203410636812) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3408193) (lf 127554355527716) (lf 1335443)) (node (lf 57727112241161) (lf 900819985864507427) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559225) (lf 783713204097630238) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 16845537300) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 1153022670682914852) (lf 7379454317793297612932)) (node (lf 11142328850567594852366) (lf 711652306021711888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13490495625) (lf 7527172394363048755240) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429613) (lf 1130517868833275972) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190675) (lf 783709902542848024) (lf 9002947965552190685254) (lf 99516071190675)) (node (lf 65424767508503) (lf 1008906378532012048) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750363153) (lf 9297978763947629002798) (lf 53331750363153) (lf 53331750363153)) (node (lf 135805995245751) (lf 8707610875103090622472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828746454143238280) (lf 878307491728326696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 6715425574329711493144) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 8265042170506912530496) (lf 2056415) (lf 2056415)) (node (lf 3375377) (lf 17181032462) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 129754720993336) (lf 13221568645)) (node (lf 101716168335497) (lf 1008911876090232867) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 7527136360068471586846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1130517865746268182) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626565) (lf 3473789) (lf 1153056755543883812) (lf 42332338626565)) (node (lf 105564794618024) (lf 810734797835190288) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928820162573) (lf 7379481350381815316524) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856929839) (lf 1130538760359821392) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830433718291) (lf 1008889885857701912) (lf 1153052362060709992) (lf 47830433718291)) (node (lf 135801968418983) (lf 1135019264605519888) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728709) (lf 9298122879135705120814) (lf 1728709) (lf 1728709)) (node (lf 206715971502136) (lf 1153030365385375752) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 122058542669974) (lf 900827139401121836) (lf 122058542669974) (lf 122058542669974)) (node (lf 1466539) (lf 7527136356769936703512) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 8265105225299742343240) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 107762072190996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 127557308317776) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 1135017068199903304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503777927) (lf 9298122870339612098590) (lf 15503777927) (lf 15503777927)) (node (lf 7047274537) (lf 16375513115) (lf 7047274537) (lf 7047274537))) (node (node (lf 25840603750411) (lf 92369915805712) (lf 1153056755678101542) (lf 25840603750411)) (node (lf 31339638579237) (lf 1134999473395925008) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062963875027697860) (lf 8264961094718503436332) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657386792662138960) (lf 78074452492296) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100615582834823) (lf 878297595452440606) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558569) (lf 711652311524687896) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038389123694614) (lf 9298059832039456702516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014640652382) (lf 81373255860236) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88255274414894044227608610) (lf 900815587818102830) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548469) (lf 9298122867041077215256) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 2056219) (lf 843877) (lf 843877)) (node (lf 3424553) (lf 1153030366190682132) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 7305658333195195957270) (lf 1106053)) (node (lf 127005875364007) (lf 918833290969448500) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069))) (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 7231871364596804927524) (lf 79791760533807327459983364)) (node (lf 15906218149) (lf 1135024762163740707) (lf 15906218149) (lf 15906218149)) (node (lf 13490512069) (lf 9297969753449839362088) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 1130538757541249062) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 123151745310736) (lf 9002947964452679057476) (lf 1204243)) (node (lf 134702859460757) (lf 819754091852234768) (lf 134702859460757) (lf 134702859460757)) (node (lf 1071971074081079438) (lf 1135001672419770412) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104664461493) (lf 135249057988616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 86868935073822) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 8264916047727113371672) (lf 106115288719513) (lf 106115288719513)) (node (lf 1646745) (lf 7896125297933001785398) (lf 1646745) (lf 1646745)) (node (lf 3482023) (lf 9076536751577721241612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 17181212708) (lf 1409359877)) (node (lf 57728185999369) (lf 963870386754863158) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 7527082316872943042590) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130512368053829652) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3252619) (lf 8560181053094384680996) (lf 1006739467)) (node (lf 16040452267) (lf 810731499300257808) (lf 16040452267) (lf 16040452267)) (node (lf 128107132035209) (lf 9298059825442386935848) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 1130538759554515012) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925139) (lf 819744752580083736) (lf 1153051260267364422) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 918839882200645648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396644407632368042000) (lf 8265006131814288850990) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 135805928128694) (lf 8707691939896383438856) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12617678988) (lf 963862685005930536) (lf 12617678988) (lf 12617678988)) (node (lf 516139) (lf 7896017195049270280216) (lf 516139) (lf 516139)) (node (lf 137453853360330) (lf 8265060184905422045248) (lf 137453853360330) (lf 137453853360330)) (node (lf 3490065) (lf 7305649321597894688782) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 108864805060676) (lf 11074183301)) (node (lf 11342749833) (lf 105564055928896) (lf 11342749833) (lf 11342749833)) (node (lf 112713432342661) (lf 9298023791147809767454) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 16845668388) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758472331) (lf 3383707) (lf 1153022670817132582) (lf 13758472331)) (node (lf 12886311080) (lf 918821190502694928) (lf 12886311080) (lf 12886311080)) (node (lf 100344827885064449117683724) (lf 783720900679024684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960495) (lf 1130537662458789992) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 107212585173016) (lf 1153056760509939822) (lf 47832447000599)) (node (lf 135801968320663) (lf 123152819290128) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443400341) (lf 7084369478396991160372) (lf 16443400341) (lf 16443400341)) (node (lf 2072701) (lf 9076734907762302648328) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 9298023787849274884120) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 9298167929425630068808) (lf 1826975) (lf 1826975)) (node (lf 3522847) (lf 134150351650836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 135253889826896) (lf 11208302727)) (node (lf 15772016811) (lf 963882476215304259) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 6420241649148895789096) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161833) (lf 2097179) (lf 7584161833) (lf 7584161833))) (node (node (lf 10671480971) (lf 107214061027344) (lf 1153030368606601272) (lf 10671480971)) (node (lf 64325255864357) (lf 864785690750451728) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415751) (lf 7896071249239915102252) (lf 14027415751) (lf 14027415751)) (node (lf 16443662547) (lf 8707529810309797806088) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 819741998096760862) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 6641584554839210524696) (lf 3825655833) (lf 3825655833)) (node (lf 14967038103) (lf 963869283820683316) (lf 14967038103) (lf 14967038103)) (node (lf 1720439936224313406) (lf 91268860657676) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 125905692598437) (lf 963865983540813870) (lf 125905692598437) (lf 125905692598437)) (node (lf 2072765) (lf 6346436652957855711262) (lf 2072765) (lf 2072765)) (node (lf 106994141370981130044981282) (lf 1130485978969063432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 8707908119275567382548) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1153035863883120662) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1008905283517022260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 9297933719155262193694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130531059214909452) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869320014209028) (lf 3162479) (lf 8781397866791225835556) (lf 79791760605869320014209028)) (node (lf 8707709974640019669132) (lf 123156241973344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 8264961092519480180776) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722712141) (lf 1130517868027969592) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161191059) (lf 138549404860432) (lf 1153049061109858372) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 963869282075574288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 7896017207143898185774) (lf 1712209) (lf 1712209)) (node (lf 974963) (lf 8560027915313891016712) (lf 974963) (lf 974963))) (node (node (lf 1261038683667202056) (lf 1134996726899245086) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 101716973658265) (lf 6715398552731947221016) (lf 101716973658265) (lf 101716973658265)) (node (lf 761939) (lf 8265105215404137693238) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 90169483231246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 127554489745446) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 1135007172595253302) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1614019) (lf 7084369466302363254814) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130537656821645332) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3449251) (lf 8707908128071660404772) (lf 13624254603)) (node (lf 12819226767) (lf 918817891967762448) (lf 12819226767) (lf 12819226767)) (node (lf 1679563) (lf 9298077839840896450600) (lf 1679563) (lf 1679563)) (node (lf 1135037413930598604) (lf 1130534361642156102) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190661) (lf 864774695835664408) (lf 1153049061915164752) (lf 99516071190661)) (node (lf 135802102669491) (lf 1135012667535654928) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 900815590502498350) (lf 15101206729) (lf 15101206729)) (node (lf 7986913385) (lf 8560172030501967134728) (lf 7986913385) (lf 7986913385))) (node (node (lf 12617678988) (lf 1134999476013858856) (lf 12617678988) (lf 12617678988)) (node (lf 11584834534455200006170) (lf 7084369463003828371480) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 963875880890449984) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 1153022669206519822) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 134153572876356) (lf 1006706695)) (node (lf 12416524425) (lf 1135012667535679552) (lf 12416524425) (lf 12416524425)) (node (lf 12027736542807803314182) (lf 900806794409476126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 16845930564) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758734477) (lf 3506559) (lf 1153030367398641702) (lf 13758734477)) (node (lf 7717953587) (lf 1134993975837704208) (lf 7717953587) (lf 7717953587)) (node (lf 114912724082885) (lf 7379508371979579588652) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 1130537662727225452) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 756694358199435294) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 6346391613663047041048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443285653) (lf 7379562419573154644020) (lf 16443285653) (lf 16443285653)) (node (lf 1711436585126035516) (lf 1153049057083326472) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 900803495874592792) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 9298122895628379537484) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309861) (lf 7231862348601457147924) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 135255500439656) (lf 13355835527)) (node (lf 59927477723173) (lf 1008918479804039244) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259986953) (lf 8264916056523206393896) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 1130531060825522212) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222791) (lf 105564055535632) (lf 1153049060304551992) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 1008900880973791248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027382927) (lf 7527172396562072010796) (lf 14027382927) (lf 14027382927)) (node (lf 9224480056519836713138) (lf 7674521149379438624776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 900806791725080606) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638497305) (lf 7527028270378879615000) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 1135006070466281524) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304157438144) (lf 114358605185036) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526037914533249156) (lf 95665028186147) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 7084306415907579953182) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1130504670667014152) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 90170020102166) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 101166076067876) (lf 1597575)) (node (lf 22542605918217) (lf 1135006073083625524) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223011896) (lf 7379481342685233922078) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 140754333827084) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 3342703) (lf 7305739405685070168100) (lf 110512261243017)) (node (lf 61026049777679) (lf 1135030259721961539) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399365) (lf 7527136365566029725736) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930637) (lf 1130537659237564472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 711652308504789016) (lf 1153056757691367492) (lf 1220629)) (node (lf 1499191) (lf 864791188308672528) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 7379517380278345973806) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 6789149491433807593480) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 783718705078321192) (lf 10268893321) (lf 10268893321)) (node (lf 833265998702641304) (lf 7895990173451506008088) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778267) (lf 9298167919530025418806) (lf 778267) (lf 778267)) (node (lf 3293453) (lf 114358739402766) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 17181229094) (lf 4630814725)) (node (lf 128104447402149) (lf 918839882200670272) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 8264961087021922041886) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130494776001740822) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820592747806859) (lf 3375485) (lf 9076861023945032040484) (lf 909820592747806859)) (node (lf 11745468585) (lf 1134990677302771728) (lf 11745468585) (lf 11745468585)) (node (lf 1663115) (lf 1008898683024703528) (lf 1663115) (lf 1663115)) (node (lf 9298226494919463764140) (lf 1130531063778312272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220741) (lf 918817891968114712) (lf 1153056758496673872) (lf 1220741)) (node (lf 101717107859607) (lf 1135017065582231568) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761491) (lf 918829989012013102) (lf 1761491) (lf 1761491)) (node (lf 206716105818216) (lf 1153029265873731592) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10551960982613777399830) (lf 864785697394393132) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 8264961083723387158552) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 1135012667536048192) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 8559964871516177481748) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 127556637229126) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 963880277192015907) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 918821192918990878) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 16846225512) (lf 15503777959) (lf 15503777959))) (node (node (lf 25839664226315) (lf 107212584452112) (lf 1153035864956862502) (lf 25839664226315)) (node (lf 12282388627) (lf 918826688060915728) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 810742498443296812) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 1130538762775740532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 774706001822973982) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 7379409281792660979736) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672326) (lf 864790092018352180) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445872513900345131196) (lf 1153052355618258952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078370853) (lf 819750794189783086) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 918817894384107544) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1008923971792142422) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 8560117993903508357140) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3162467) (lf 17181802604) (lf 1122313)) (node (lf 11068532857727317475340) (lf 1135019264605519939) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 7895990182247599030312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 140754334023716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898509) (lf 109964249595920) (lf 1153055657374416952) (lf 44531361898509)) (node (lf 99517816152213) (lf 819750793317302288) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040681671) (lf 7896125292435443646508) (lf 16040681671) (lf 16040681671)) (node (lf 68727329415221) (lf 91268592222216) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551489900690) (lf 918841536971112478) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543145) (lf 9297915701458217795608) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 8265006136212335362102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 135249326424076) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 1135002771931029550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516151) (lf 8264898036627138740254) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1130531058946473992) (lf 1892547) (lf 1892547)) (node (lf 3408175) (lf 135249997512726) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3391797) (lf 8560027923010472411158) (lf 90117)) (node (lf 100617059377319) (lf 900818886352863267) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575599) (lf 6715389548831227346974) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 140754333794312) (lf 1990851) (lf 1990851))) (node (node (lf 40134926016521) (lf 3178857) (lf 17181868148) (lf 40134926016521)) (node (lf 15906218155) (lf 117658683834454) (lf 15906218155) (lf 15906218155)) (node (lf 12101532530700077023240) (lf 7527082322370501181480) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040960235) (lf 1130533259983028262) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 117653516083216) (lf 1153030369411907652) (lf 1225023080250851340)) (node (lf 134702591025317) (lf 1008901980485435408) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040845455) (lf 9298122878036193493036) (lf 16040845455) (lf 16040845455)) (node (lf 16980549875) (lf 127552476479496) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 1008893184392323102) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974313) (lf 7379472332187444281368) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101255833) (lf 8265042165009354391606) (lf 15101255833) (lf 15101255833)) (node (lf 3326211) (lf 7305649320498383061004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3440961) (lf 129753378816036) (lf 1597587)) (node (lf 31338833158153) (lf 900819991971561526) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559293) (lf 9297942726354516951070) (lf 17248559293) (lf 17248559293)) (node (lf 15638241477) (lf 1130493676355878932) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812294652502150) (lf 3482023) (lf 7305793448880598712356) (lf 900812294652502150)) (node (lf 11142328850567594819598) (lf 756688302966505488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595131529) (lf 7896107275837910876200) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1130531062973005892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876947) (lf 878297595049787416) (lf 9076734941847163109446) (lf 10268876947)) (node (lf 65424633258023) (lf 100063074762768) (lf 65424633258023) (lf 65424633258023)) (node (lf 62127843385361) (lf 7379562416274619760686) (lf 62127843385361) (lf 62127843385361)) (node (lf 135805189939383) (lf 1153012773199069192) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 900812295390167080) (lf 253979) (lf 253979)) (node (lf 499755) (lf 7084360455804573614104) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 900825486107148352) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 6125057700878335901710) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 134152767569976) (lf 10000375941)) (node (lf 128105521160359) (lf 1008911880586788928) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940559313576148996) (lf 7896071241543333707806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 1130531059885998102) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3506557) (lf 7674674288259443916838) (lf 42334217707533)) (node (lf 11678351528) (lf 819741997224149008) (lf 11678351528) (lf 11678351528)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 140754334384208) (lf 7584211047) (lf 7584211047))) (node (node (lf 17044108140551) (lf 1008913529116033048) (lf 1153056760107286632) (lf 17044108140551)) (node (lf 135801968418967) (lf 1008923970718318608) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728661) (lf 1008901981559586862) (lf 1728661) (lf 1728661)) (node (lf 2072827) (lf 8560226073697495678984) (lf 2072827) (lf 2072827))) (node (node (lf 122058542669966) (lf 918828892922937388) (lf 122058542669966) (lf 122058542669966)) (node (lf 2056371) (lf 7896071238244798824472) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 963880278936961096) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 114359142055956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 129756331606096) (lf 4765048839)) (node (lf 11745468587) (lf 1135017065582231619) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 1008893185466564638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161893) (lf 16846323828) (lf 7584161893) (lf 7584161893))) (node (node (lf 9961376916589078724614) (lf 94568939094032) (lf 7674728341350577111096) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 783720896249823248) (lf 29140480991253) (lf 29140480991253)) (node (lf 936861435992506508) (lf 819749697698054188) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792527921232) (lf 8707502788712033533960) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118207768879239) (lf 810737553727979550) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558553) (lf 9297870665461944008728) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134471) (lf 8265060178308352278580) (lf 14430134471) (lf 14430134471)) (node (lf 210014640652350) (lf 6051198665889813790732) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88255274378863047984037892) (lf 918829992434565166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 1008889886931681304) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1130480481410842632) (lf 876645) (lf 876645)) (node (lf 3457321) (lf 8560226080294565445652) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 7674728322658879438870) (lf 1138821)) (node (lf 6715398561535624495238) (lf 918833285130903604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1130504670935449612) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 7305658340891777351716) (lf 79791760605864921497911300)) (node (lf 12684992653) (lf 1135024764781297750) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 7379517376979811090472) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 140754334040102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 123158389325840) (lf 9076734940747651481668) (lf 1543675923)) (node (lf 134702322458773) (lf 864790088797028368) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 7084360467899201519662) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16980549813) (lf 17180983304) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261021641035644936) (lf 89620801781790) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717107875993) (lf 774702706307989528) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101141145) (lf 8265060179407863906358) (lf 15101141145) (lf 15101141145)) (node (lf 3514795) (lf 1153022669072302092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 101166210285606) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 963870381587324982) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1130517865612050452) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3375481) (lf 8781541981979301953572) (lf 2885804043)) (node (lf 12819226791) (lf 819738698689216528) (lf 12819226791) (lf 12819226791)) (node (lf 15638012041) (lf 7896125290236420390952) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590605) (lf 1130517868967493702) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268876933) (lf 819738699561877528) (lf 1153055658313941062) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 963875879145439248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716465226405969936) (lf 7527172397661583638574) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1112522164304265398) (lf 1153022668803866632) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1212556) (lf 963877533915988008) (lf 1212556) (lf 1212556)) (node (lf 516123) (lf 8264952076524132401176) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 918839884616663104) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 8560027918612425900046) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 114362363281476) (lf 13221666949)) (node (lf 15637749925) (lf 105560633008192) (lf 15637749925) (lf 15637749925)) (node (lf 13758931077) (lf 7527172388865490616350) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 16845684774) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 3408255) (lf 7674728331454972461094) (lf 11610988677)) (node (lf 1466419) (lf 963857187447488528) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 9297942734051098345516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 1130538761970434152) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327059) (lf 1134996726496591896) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 1135030259721961488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2007237) (lf 7379517383576880857140) (lf 2007237) (lf 2007237)) (node (lf 1711436585663037532) (lf 1153035862943596552) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 352291) (lf 1008900880973979692) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 7527172385566955733016) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1135017065582559304) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 135249863294996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 17181573200) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 963882483530252364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 6641602578033813061672) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 2097403) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222795) (lf 98966985670672) (lf 1153035866164822072) (lf 11745222795)) (node (lf 64325255864341) (lf 900814488306286608) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415695) (lf 8265006130714777223212) (lf 14027415695) (lf 14027415695)) (node (lf 16443662515) (lf 82472499068936) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145171) (lf 864780749256523806) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 6715371531134182948888) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650887) (lf 9298122882434240004148) (lf 16577650887) (lf 16577650887)) (node (lf 141304224555201) (lf 101164465455116) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6641602578041397330052) (lf 963877534318641198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 6420223629252828135454) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 16845438984) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 9003056024455457079316) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1153049058022850582) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1008905279020490804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 6641611579735509680158) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1130533258238197772) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3211631) (lf 9002758795676143108132) (lf 110511187370119)) (node (lf 1433647) (lf 123152819290179) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 819747498674798632) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478797) (lf 1130531062167699512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013723795) (lf 138546787147792) (lf 1153051260133146692) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1008905279020367888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 8264952088618760306734) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 8707601867903835865096) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 1134993975838007326) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288604825) (lf 7084333434206809341976) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 963870383332311094) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 91268994875406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 129753513033766) (lf 4630618117)) (node (lf 11342766245) (lf 1135007169977540662) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 7379517371482252951582) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1130538756333289492) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3506553) (lf 8781695104366632828964) (lf 11476787339)) (node (lf 16040583343) (lf 963853888912556048) (lf 16040583343) (lf 16040583343)) (node (lf 15772262603) (lf 8265105207707556298792) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 1130537660177088582) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268876933) (lf 878307490654584856) (lf 8781713142954398154832) (lf 10268876933)) (node (lf 105015777091751) (lf 918844280247222288) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 9298059828740921819182) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913337) (lf 8707745983091911983112) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302559) (lf 783720904101576748) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7379517368183718068248) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 9298122889031309770816) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 8707800029585975410702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 135253084520516) (lf 1543577607)) (node (lf 15637881001) (lf 1135014321366990912) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 9298059819944828796958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 13288128539) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 3539327) (lf 8707800042780114944038) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 774711497837576208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082829) (lf 7527082324569524437036) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 140754334613612) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 756691603313459230) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 6420178589958019465240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134154513055892) (lf 7527136372163099492404) (lf 134154513055892) (lf 134154513055892)) (node (lf 141304224719085) (lf 8781713103371979554824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1400995) (lf 1135001672419401772) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 9298059816646293913624) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1008918474234003532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 7305649324896429572116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 17181769832) (lf 11208417415)) (node (lf 59926403915789) (lf 112161125695564) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 9297933724652820332584) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 1130533259848810532) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745353871) (lf 105557613084688) (lf 1153051259327840312) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 94565516541968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040845521) (lf 7896107278036934131756) (lf 16040845521) (lf 16040845521)) (node (lf 2007157) (lf 9076473698983914684424) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 900827138461597726) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639465) (lf 7895963151853741735960) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 7379562420672666271798) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304157438144) (lf 127552744914956) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 8412526040113556504708) (lf 95668451278894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 7379454321087469649950) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 1130511267736879112) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 108861718052886) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 107763145932836) (lf 1204363)) (node (lf 57727112241189) (lf 864791194952532022) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 7527055295275178770462) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 16845488142) (lf 7852564517) (lf 7852564517))) (node (node (lf 756688309476966532) (lf 3375473) (lf 8560118002699601379364) (lf 756688309476966532)) (node (lf 11142112669538808283150) (lf 1135030264486920288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035269) (lf 7896071247040891846696) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 1130538758749208632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182836929063844724740) (lf 878288798956634136) (lf 8560226107782356140102) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 900819985864507408) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 7896026214343152943150) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896983) (lf 7305658325498614562824) (lf 7986896983) (lf 7986896983))) (node (node (lf 12416393367) (lf 810740302842593320) (lf 12416393367) (lf 12416393367)) (node (lf 864792845495894168) (lf 8264925054926368129048) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12765570287955020955674) (lf 1135007169977909302) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162383) (lf 127552879132686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 108863999754296) (lf 9463472261)) (node (lf 12416524455) (lf 963875884313002048) (lf 12416524455) (lf 12416524455)) (node (lf 55530505183301) (lf 819742001116659742) (lf 55530505183301) (lf 55530505183301)) (node (lf 7986864231) (lf 1130504671606538262) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3391869) (lf 1153051257985663012) (lf 1155085)) (node (lf 12953444525) (lf 756691601501437968) (lf 12953444525) (lf 12953444525)) (node (lf 1679437) (lf 9298167911833444024360) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 1130533262801600592) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1482901) (lf 918841536568459288) (lf 8781713156148537688168) (lf 1482901)) (node (lf 135802102669479) (lf 963882476215304208) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990867) (lf 9298077843139431333934) (lf 1990867) (lf 1990867)) (node (lf 1693418338862825528) (lf 7674737322161552801800) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10551960982613777399822) (lf 864785690951942188) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 819738702581776408) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 8265060189303468556360) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 90169885884436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 129755660517446) (lf 2617368583)) (node (lf 1400875) (lf 963880277192015939) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 9298077834343338311710) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 16846258284) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204103) (lf 89620801110032) (lf 8707908129171172032550) (lf 17043571204103)) (node (lf 16308953267) (lf 963862685005709328) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 9297969755648862617644) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 140754334679156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87421443301511) (lf 878296495940796446) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813353) (lf 7526983234382605828120) (lf 31339772813353) (lf 31339772813353)) (node (lf 12617996332616565440534) (lf 9298023803242437673012) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609606975676) (lf 1153055654153191432) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 24741763391493) (lf 864786796906020910) (lf 24741763391493) (lf 24741763391493)) (node (lf 1581245) (lf 9298077831044803428376) (lf 1581245) (lf 1581245)) (node (lf 17248821471) (lf 9298167937122211463254) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13745036271623) (lf 3195235) (lf 134156391448686) (lf 13745036271623)) (node (lf 11068532865973856059404) (lf 1135019269370642508) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12101532530700077023300) (lf 8264925063722461151272) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108541313192) (lf 1130504672680280102) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 44531361898505) (lf 112161125400592) (lf 1153056756886061112) (lf 44531361898505)) (node (lf 134702322573477) (lf 864786790262095888) (lf 134702322573477) (lf 134702322573477)) (node (lf 13624729743) (lf 8265060173910305767468) (lf 13624729743) (lf 13624729743)) (node (lf 8389566565) (lf 101164197019656) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026202252887867526) (lf 963857187447529502) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543129) (lf 6420241640352802766872) (lf 4362543129) (lf 4362543129)) (node (lf 1843415) (lf 864791191529979958) (lf 1843415) (lf 1843415)) (node (lf 3187075) (lf 17181016076) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952419553314) (lf 819754099167117364) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 756691606333358110) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1130533257969762312) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 17181098006) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 8781388851895389683734) (lf 155653)) (node (lf 100616656707719) (lf 900818892459933748) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 7084324430306089467934) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 1130484879725854732) (lf 1990819) (lf 1990819))) (node (node (lf 40134926082057) (lf 3211625) (lf 17181884534) (lf 40134926082057)) (node (lf 12684992677) (lf 117655261069379) (lf 12684992677) (lf 12684992677)) (node (lf 12101532530700077006856) (lf 7896017203845363302440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851336) (lf 117660831105040) (lf 8560226106682844512324) (lf 1225023080250851336)) (node (lf 134702591025301) (lf 95665028186128) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978771065159878) (lf 1008900882047959084) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104664576181) (lf 129751499767816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301653) (lf 1008893184392585246) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 7527046284777389129752) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843401) (lf 900819988549009462) (lf 1843401) (lf 1843401)) (node (lf 3350935) (lf 8560027917512914272268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 134151425392676) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 900819985864613942) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559289) (lf 7084360459103108497438) (lf 17248559289) (lf 17248559289)) (node (lf 15638241445) (lf 1130494775867523092) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294652502148) (lf 3506545) (lf 9076680879959936892964) (lf 900812294652502148)) (node (lf 11745452199) (lf 774702701744422928) (lf 11745452199) (lf 11745452199)) (node (lf 15638077641) (lf 8265042157312772997160) (lf 15638077641) (lf 15638077641)) (node (lf 110016824881924623630630988) (lf 1130533261996294212) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12147925139) (lf 810737553325326360) (lf 1153035867104346182) (lf 12147925139)) (node (lf 65424633159703) (lf 1135007169977434128) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192721) (lf 7527136368864564609070) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805928259798) (lf 7674674271766769500168) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 221203) (lf 918826688060915747) (lf 221203) (lf 221203)) (node (lf 499739) (lf 7379508360984463310872) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 9298059838636526469184) (lf 2056403) (lf 2056403)) (node (lf 3440913) (lf 6789140487533087719438) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074117765) (lf 3490121) (lf 135252279214136) (lf 11074117765)) (node (lf 128104447402121) (lf 1008911876090257472) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940561512599404548) (lf 8265006123018195828766) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 1130537656955863062) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 8560118003799113007142) (lf 81000834017446539126980612)) (node (lf 12886327468) (lf 864777994168942608) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939109294114947140) (lf 7895990184446622285868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856897071) (lf 1130533264412213352) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 30238650343447) (lf 83570400190488) (lf 1153052362329145452) (lf 30238650343447)) (node (lf 105015642742935) (lf 117655261069328) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443400389) (lf 9298167915131978907694) (lf 16443400389) (lf 16443400389)) (node (lf 2056435) (lf 8707800026287440527368) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552427150) (lf 963864889196724268) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2056363) (lf 8265006119719660945432) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 9298122893429356281928) (lf 1827031) (lf 1827031)) (node (lf 3473695) (lf 127553281785876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 130855843250256) (lf 9597689991)) (node (lf 15772000427) (lf 1135017070347386952) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 9298167906335885885470) (lf 1646665) (lf 1646665)) (node (lf 7047258153) (lf 16509747227) (lf 7047258153) (lf 7047258153))) (node (node (lf 9961448974183116652550) (lf 95668450738192) (lf 1153029269094957112) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 810742494416699408) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062963875027697804) (lf 7379562415175108132908) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986913395) (lf 1152999579059339272) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782161559) (lf 810734798842003486) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 6346436649659320827928) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 9298077846437966217268) (lf 14430134423) (lf 14430134423)) (node (lf 210014640521278) (lf 8559955859918876213260) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88255274414891845003001860) (lf 963865983540641827) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 9298167903037351002136) (lf 1548461) (lf 1548461)) (node (lf 827427) (lf 1130481580922486792) (lf 827427) (lf 827427)) (node (lf 3244331) (lf 8707800032884510294036) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 7674737329858134196246) (lf 1204357)) (node (lf 8486322024707362447522) (lf 963869287243235380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1130512367516958732) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 8560036937906308562980) (lf 79791760605869319544422404)) (node (lf 15906218125) (lf 1135024762163740739) (lf 15906218125) (lf 15906218125)) (node (lf 110514274869385) (lf 7527091329569755938856) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 10939662352) (lf 1153035866970128452) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 900818886352863248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 7379508373079091216430) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1135041812513980596) (lf 6125057697579801018376) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1261038683667218452) (lf 86868935335966) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115288703145) (lf 9297933715856727310360) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159665246360) (lf 918834387058524214) (lf 123159665246360) (lf 123159665246360)) (node (lf 3547567) (lf 82472901722126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 108862791794726) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 1008906378532118582) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 614467) (lf 810734801861902366) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1130531059751780372) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3408249) (lf 9002902910864219226148) (lf 9597722763)) (node (lf 11745419407) (lf 864774695634010128) (lf 11745419407) (lf 11745419407)) (node (lf 8560226109437932765320) (lf 8265060171711282511912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 1130531063107223622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957909) (lf 864774695634100248) (lf 1153056757825585222) (lf 12147957909)) (node (lf 101717107957927) (lf 1008911876090232848) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 7896107279136445759534) (lf 14027432137) (lf 14027432137)) (node (lf 135805122822326) (lf 7305793433487435923464) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1540244) (lf 1008913530189774888) (lf 1540244) (lf 1540244)) (node (lf 417835) (lf 810731503327019032) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 9298077853035035983936) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 9002749776382260445198) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 127556503011396) (lf 13221798021)) (node (lf 128105521160357) (lf 107215269527616) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 7896107270340352737310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 16845832248) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 3441023) (lf 1153029267886997542) (lf 13758472325)) (node (lf 3691421747) (lf 1008893184392282128) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 6715425585324827770924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 140754334580840) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371475) (lf 1134990677303123992) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 138546787516432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1613973) (lf 8264961099116549947444) (lf 1613973) (lf 1613973)) (node (lf 1711436585663037500) (lf 8707908112678497615880) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 417827) (lf 1008913530458210348) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 7896107267041817853976) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 8265105227498765598796) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 17181081620) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 129757942218856) (lf 10134610055)) (node (lf 1417261) (lf 1008918477656555596) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 7379472340983537303592) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 1130494776941264932) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911367) (lf 100066497314832) (lf 8707908139066776682552) (lf 96217938911367)) (node (lf 64324987297813) (lf 918828887084204048) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966988999) (lf 864785693971841068) (lf 14966988999) (lf 14966988999)) (node (lf 16577880275) (lf 6124994647185017716744) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 864777994370547742) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 7084306412609045069848) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430036119) (lf 1008905280094470196) (lf 14430036119) (lf 14430036119)) (node (lf 17249042656) (lf 107761535320076) (lf 17249042656) (lf 17249042656))) (node (node (lf 8412526040113757855906) (lf 1008901984982138926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 6641584558137745408030) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1130493675550572552) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 1153049057888632852) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1153056754604359702) (lf 1204359)) (node (lf 1384489) (lf 1008913530995081268) (lf 1384489) (lf 1384489)) (node (lf 175926223028284) (lf 6715398556030482104350) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 1130537656284774412) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3244399) (lf 9076545771971115532324) (lf 110512261111943)) (node (lf 25841409253391) (lf 123158389456992) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512009) (lf 9297978760649094119464) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478765) (lf 1130533261190987832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 138551552344080) (lf 1153052359644790852) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 98963563118608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 9297969756748374245422) (lf 62127843418185) (lf 62127843418185)) (node (lf 974935) (lf 8781388844198808289288) (lf 974935) (lf 974935))) (node (node (lf 101715094462613) (lf 1135014319085289502) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084382990303170461848) (lf 7379481339386699038744) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 761883) (lf 9298122883533751631926) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 101164599672846) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 134151559610406) (lf 2483200005)) (node (lf 101716168335525) (lf 900825483422752832) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 7527091324072197799966) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 10066550806) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3187075) (lf 9076843009546522525732) (lf 13624270987)) (node (lf 16040452239) (lf 1008889885857349648) (lf 16040452239) (lf 16040452239)) (node (lf 13758980235) (lf 963862686750916648) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 1130538759688732742) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147957909) (lf 900827138058944536) (lf 9003074071839315427408) (lf 12147957909)) (node (lf 105015777091735) (lf 1008916274136809488) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159329734856) (lf 7896125293534955274286) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986815033) (lf 9002893888271801679880) (lf 7986815033) (lf 7986815033))) (node (node (lf 10551816850382935736334) (lf 810742501865848876) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 7527091320773662916632) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 1008911877164236864) (lf 794719) (lf 794719)) (node (lf 3293463) (lf 8707908115977032499214) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 17181474884) (lf 2617319431)) (node (lf 15637749897) (lf 918844280247222339) (lf 15637749897) (lf 15637749897)) (node (lf 12027736550504384708614) (lf 7896125284738862252062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 16845946950) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 89620398407696) (lf 9002947947960004640806) (lf 1171471)) (node (lf 12282405043) (lf 783718697226534928) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 7896017206044386557996) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 1130537662861443182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 878294296917508126) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 6641539518842936737816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 7896071253637961613364) (lf 1761367) (lf 1761367)) (node (lf 139104664527037) (lf 9003074032256896827400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 7896125281440327368728) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818512) (lf 9298167931624653324364) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162407) (lf 8560027921910960783380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 134156257230956) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 112163273179212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 7379481348182792060968) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542568) (lf 1130534359360454692) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 783713206178758790) (lf 107215269134352) (lf 9076870042139403075640) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 1135001672419213328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966988943) (lf 900814490990870572) (lf 14966988943) (lf 14966988943)) (node (lf 8389566579) (lf 1153003977105915912) (lf 8389566579) (lf 8389566579))) (node (node (lf 6715326495144419672198) (lf 918823944785068062) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 8264898033328603856920) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 7527136373262611120182) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248813248) (lf 129751768203276) (lf 17248813248) (lf 17248813248))) (node (node (lf 1368103) (lf 107214061568046) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 7527028273677414498334) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1130512367248523272) (lf 1925351) (lf 1925351)) (node (lf 3522861) (lf 114359276273686) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 108862657576996) (lf 1335435)) (node (lf 31338833174537) (lf 864791188510081078) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744825) (lf 7895990176750040891422) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 1130531059349127182) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803497552822404) (lf 3408241) (lf 8707691955289546227748) (lf 900803497552822404)) (node (lf 11142328850567594852390) (lf 138549404860528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455598217) (lf 8265006128515753967656) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 140754334187576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243022085866012676) (lf 756694357796782104) (lf 8707800060372300988486) (lf 1243022085866012676)) (node (lf 31339772698647) (lf 918834384642424848) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843418129) (lf 8264961095818015064110) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896951) (lf 7674593206973476683784) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876937) (lf 819747502097350696) (lf 10268876937) (lf 10268876937)) (node (lf 864792845361676440) (lf 783709905562746904) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827027) (lf 7527172407557188288576) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 134149948997646) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 114361557975096) (lf 10000343173)) (node (lf 11342766217) (lf 963875879145463872) (lf 11342766217) (lf 11342766217)) (node (lf 11953940561512800755778) (lf 9297978755151535980574) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927751) (lf 1130511268676403222) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740152582155) (lf 3416479) (lf 9076870031144286797860) (lf 24740152582155)) (node (lf 12953444521) (lf 774706000279355408) (lf 12953444521) (lf 12953444521)) (node (lf 59928820162629) (lf 6641611587432091074604) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1130534362313244752) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 963853888912646168) (lf 9003074085033454960744) (lf 1237015)) (node (lf 135802102669463) (lf 1008918473160097808) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728659) (lf 8265105211006091182126) (lf 1728659) (lf 1728659)) (node (lf 206716105818168) (lf 8560181037701221892104) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 104464276177038) (lf 878307491996762156) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564843) (lf 9297978751853001097240) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 918844282663174216) (lf 778271) (lf 778271)) (node (lf 3490073) (lf 91269397528596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 135253218738246) (lf 4764852231)) (node (lf 3154485291) (lf 109962102440008) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 8265105202209998159902) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 15972810779) (lf 1908841) (lf 1908841))) (node (node (lf 25839664226311) (lf 86865915133968) (lf 1153049059096592422) (lf 25839664226311)) (node (lf 8929043885775664726162) (lf 1008898681950502928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323533) (lf 7379517379178834346028) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792662171752) (lf 140754334695542) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985504407) (lf 783715955963707422) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 7895918115857467949080) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248672278) (lf 7527172400960118521908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606910140) (lf 1153056753664835592) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 29140078338053) (lf 864786790463569966) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 8265105198911463276568) (lf 16980123837) (lf 16980123837)) (node (lf 17248821457) (lf 1135024762163953750) (lf 17248821457) (lf 17248821457)) (node (lf 3309863) (lf 8560172037099036901396) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 135255903092846) (lf 13745036271621)) (node (lf 11068532865973856010252) (lf 1008923970718318659) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12101424440460528091144) (lf 6715425583125804515368) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 128108407095464) (lf 1130511269750145062) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 44531361882121) (lf 112155286855696) (lf 7674737355146901635140) (lf 44531361882121)) (node (lf 134702322573461) (lf 900815587817930768) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040681615) (lf 9298077842039919706156) (lf 16040681615) (lf 16040681615)) (node (lf 8389566517) (lf 107761266884616) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551489900678) (lf 963859941058854942) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825541145) (lf 6641602569237720039448) (lf 3825541145) (lf 3825541145)) (node (lf 1761481) (lf 9298023804341949300790) (lf 1761481) (lf 1761481)) (node (lf 3195139) (lf 6125057699778824273932) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 864790095440904244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516143) (lf 9297915704756752678942) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1130534357481406472) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 6125057705276382412822) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 9076536757075279380502) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 900818886352986164) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 7379472335485979164702) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 16845471756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 6789149506826970382372) (lf 79790579942186610048679940)) (node (lf 11611185293) (lf 117660831318102) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 8264952085320225423400) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250834952) (lf 123156241842192) (lf 8707800059272789360708) (lf 1225023080250834952)) (node (lf 134702859460773) (lf 1135002771930857488) (lf 134702859460773) (lf 134702859460773)) (node (lf 999913480043151502) (lf 9298167914032467279916) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980549861) (lf 134149546344456) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301641) (lf 1008913529518686238) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719529) (lf 7895981166252251250712) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843353) (lf 9298059833138968330294) (lf 1843353) (lf 1843353)) (node (lf 3449251) (lf 8781388846397831544844) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3506497) (lf 135250937036836) (lf 872488965)) (node (lf 57727112224777) (lf 963870381587218467) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 7379508364282998194206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1130504671472320532) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3539313) (lf 1153029267752779812) (lf 1138699)) (node (lf 11745452175) (lf 783709901133381648) (lf 11745452175) (lf 11745452175)) (node (lf 14027399305) (lf 900812291967615016) (lf 14027399305) (lf 14027399305)) (node (lf 110016382146554406048989228) (lf 1130537660042870852) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220755) (lf 878300893584719896) (lf 1153049061244076102) (lf 1220755)) (node (lf 93694038668630720082395158) (lf 900825483422728208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396716473473078755400) (lf 7896071250339426730030) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 135805928259766) (lf 8560117987306438590472) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12684796045) (lf 918841537642201128) (lf 12684796045) (lf 12684796045)) (node (lf 516147) (lf 7527082313574408159256) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 7896125303430559924288) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 7231862345302922264590) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3539273) (lf 17181376568) (lf 13221601413)) (node (lf 12416524453) (lf 1008913531800387648) (lf 12416524453) (lf 12416524453)) (node (lf 13758963909) (lf 864777997390446622) (lf 13758963909) (lf 13758963909)) (node (lf 16040927463) (lf 1130538756467507222) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 3359103) (lf 8707691956389057855526) (lf 11610988683)) (node (lf 12886327464) (lf 900806791724777488) (lf 12886327464) (lf 12886327464)) (node (lf 100344237589254090412032012) (lf 8264925065921484406828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 1130534363923857512) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836387863) (lf 89620399128600) (lf 1153055660864077932) (lf 47830836387863)) (node (lf 135802505322663) (lf 1135024762163740688) (lf 135802505322663) (lf 135802505322663)) (node (lf 14161584277) (lf 1135002771931398190) (lf 14161584277) (lf 14161584277)) (node (lf 2056427) (lf 9002947931467330224136) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 963864884029186092) (lf 303139) (lf 303139)) (node (lf 1126004373065187498) (lf 864774698855563288) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14967038111) (lf 1008916275210747976) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 129752305074196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 134154378182736) (lf 10134560903)) (node (lf 11745452171) (lf 963882481382768716) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 1134993975838375966) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 16846340214) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911371) (lf 95662008287248) (lf 7674737348549831868472) (lf 96217938911371)) (node (lf 31339638464533) (lf 819749693805658128) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062962225558880396) (lf 7527136367765052981292) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 81372987424776) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 6420223625954293252120) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 8265105214304626065460) (lf 14967038151) (lf 14967038151)) (node (lf 210014103650366) (lf 90169349013516) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99517413531813) (lf 963865988708352046) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 1134990677303492632) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 1130484879457419272) (lf 843843) (lf 843843)) (node (lf 3309867) (lf 1153035863748902932) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8707800033984021921814) (lf 1335429)) (node (lf 8486285992611741450374) (lf 963869282075697204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 774706004842872862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 1130517865075179532) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869320014209030) (lf 3309933) (lf 8707610890496253411364) (lf 79791760605869320014209030)) (node (lf 130303739076749) (lf 123152819290147) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 7896026211044618059816) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930667) (lf 1130512370469748792) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 13087146000) (lf 9076843027138708570180) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 918833285130780688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 7527082325669036064814) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023543) (lf 6789140484234552836104) (lf 2023543) (lf 2023543))) (node (node (lf 1261038683667218440) (lf 107212987826206) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115288703129) (lf 6641611576436974796824) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 9298077847537477845046) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 1153003977508569102) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 114360350015526) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 100066497790006) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 680003) (lf 9297969747952281223198) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1130533258775068692) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3424633) (lf 9076689887159191650340) (lf 11476770955)) (node (lf 16040452263) (lf 900803493189845008) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 918826690477129768) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 1130533262130511942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253525) (lf 864780748853870616) (lf 9076843033735778336848) (lf 1253525)) (node (lf 101717107957911) (lf 105560632983568) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206733) (lf 8265042160611307880494) (lf 15101206733) (lf 15101206733)) (node (lf 1112522164304265398) (lf 7674728314962298044424) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1540236) (lf 92369916395560) (lf 1540236) (lf 1540236)) (node (lf 417819) (lf 9297969744653746339864) (lf 417819) (lf 417819)) (node (lf 8389369933) (lf 8265105220901695832128) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 1153011674090078222) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3490125) (lf 129755526299716) (lf 1105927)) (node (lf 128104447385737) (lf 1135012670153392192) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 8265042151815214858270) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 13153894427) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3473791) (lf 7674737338654227218470) (lf 112711552835717)) (node (lf 3557187603) (lf 86868935032848) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114897932) (lf 7084360466799689891884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 1130534364192292972) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 1135014318682636312) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 6198817661073102192664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2007189) (lf 819754095744565300) (lf 2007189) (lf 2007189)) (node (lf 1711436585662906428) (lf 9076842994153359736840) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1351843) (lf 94568939651116) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 8265042148516679974936) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 963882477960216652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260709) (lf 6789140490831622602772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 134155988795496) (lf 11208351879)) (node (lf 59926403964965) (lf 1008918473160097859) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 7895981175048344272936) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 1130504672546062372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480967) (lf 100060054863888) (lf 9076843020541638803512) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 963864884028997648) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730823) (lf 9298023798844391161900) (lf 16040730823) (lf 16040730823)) (node (lf 16577880243) (lf 7305586267904576503816) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532423) (lf 900809546275553310) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 7379454317788934766616) (lf 4362543157) (lf 4362543157)) (node (lf 16577650839) (lf 9298167918430513791028) (lf 16577650839) (lf 16577650839)) (node (lf 17249042624) (lf 108861046964236) (lf 17249042624) (lf 17249042624))) (node (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 6715371534432717832222) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1130494775062216712) (lf 1990885) (lf 1990885)) (node (lf 3440941) (lf 1153051256911921172) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 91270471270436) (lf 1335431)) (node (lf 31338833174565) (lf 98966986162228) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223028280) (lf 7084333437505344225310) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693605) (lf 1130538755796418572) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111941) (lf 3285391) (lf 7231952429390097743908) (lf 110512261111941)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 7379562412976084877352) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 1130534360702631992) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 945853788350218387) (lf 734173610880778264) (lf 1153055658179723332) (lf 945853788350218387)) (node (lf 9002857885867424645268) (lf 1135006070465789968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535388905489) (lf 7084369475098456277038) (lf 44535388905489) (lf 44535388905489)) (node (lf 974903) (lf 1153011673687425032) (lf 974903) (lf 974903))) (node (node (lf 101715094462601) (lf 774711505823563816) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 7527055291976643887128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778315) (lf 1008906379606097974) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 108861181181966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 135251071254566) (lf 4630683653)) (node (lf 92919941079177) (lf 918839888039215168) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 7896026205547059920926) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 16845553686) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3219847) (lf 1153049058962374692) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 83570400100368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925323) (lf 9298122875837170237480) (lf 1925323) (lf 1925323)) (node (lf 1135037413930401964) (lf 140754334302278) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147925125) (lf 918823944382414872) (lf 1153051260938453072) (lf 12147925125)) (node (lf 135802505339063) (lf 109958679560208) (lf 135802505339063) (lf 135802505339063)) (node (lf 7718232147) (lf 8265060175009817395246) (lf 7718232147) (lf 7718232147)) (node (lf 7852597305) (lf 9076680864566774104072) (lf 7852597305) (lf 7852597305))) (node (node (lf 10551960965571011592206) (lf 819749701120606252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 7896026202248525037592) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 9298167925027583557696) (lf 6510338079) (lf 6510338079)) (node (lf 3375385) (lf 1153052356020912142) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 114362497499206) (lf 4764803079)) (node (lf 128105521160329) (lf 918844288233209928) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430052551) (lf 8265060166213724373022) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 16846028880) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 83567380201488) (lf 9076734924254977064998) (lf 17043571204107)) (node (lf 12148170899) (lf 900812289282998288) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 8264952087519248678956) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 1130538762373087342) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834835) (lf 774708756708950046) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 7084261376612771282968) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 8265006135112823734324) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606975724) (lf 1153051256106614792) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 8265060162915189489688) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802128) (lf 1135019264605814860) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211559) (lf 8560036929110215540756) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 135255768875116) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 1135019267223158860) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259970569) (lf 7527055300772736909352) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 1130537657895387172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 109955995164688) (lf 1153052358839484472) (lf 9346855575561)) (node (lf 101716973740197) (lf 810743593928343568) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730767) (lf 9298059827641410191404) (lf 16040730767) (lf 16040730767)) (node (lf 7852679221) (lf 90169080578056) (lf 7852679221) (lf 7852679221))) (node (node (lf 7895918115861830975622) (lf 918821190502998046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953443865) (lf 756688307798474776) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116066455) (lf 7896071254737473241142) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 134149814779916) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 30239724216359) (lf 1135002774548742190) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 7895963155152276619294) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1130517864806744072) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 129752439291926) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 114360215797796) (lf 1597579)) (node (lf 57728185999399) (lf 878307492667850806) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559295) (lf 8264925058224903012382) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 1130533258372415502) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812293645844612) (lf 3441009) (lf 9076626836764408348708) (lf 900812293645844612)) (node (lf 11142328842320922066958) (lf 138551552344176) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638012101) (lf 9298023796645367906344) (lf 15638012101) (lf 15638012101)) (node (lf 68726792429645) (lf 1130512371275055172) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876947) (lf 774708756306296856) (lf 8781587036667273412678) (lf 10268876947)) (node (lf 65424767508519) (lf 963870381587218448) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192777) (lf 819750797209681966) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 8560036922513145774088) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393353) (lf 864783498371137576) (lf 12416393353) (lf 12416393353)) (node (lf 516157) (lf 9297942723055982067736) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 7896107289032050409536) (lf 1827019) (lf 1827019)) (node (lf 3293455) (lf 135249460641806) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 127555697705016) (lf 11074084997)) (node (lf 15637749927) (lf 963877535526600768) (lf 15637749927) (lf 15637749927)) (node (lf 11953832472922519257092) (lf 7379562407478526738462) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927719) (lf 1130512368188047382) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582149) (lf 3441021) (lf 9076897052742051069988) (lf 24740152582149)) (node (lf 12953428137) (lf 783713199668314128) (lf 12953428137) (lf 12953428137)) (node (lf 44535388872717) (lf 6715398563727063498796) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211051) (lf 1130537660848177232) (lf 7584211051) (lf 7584211051))) (node (node (lf 17044108140563) (lf 963853888912908312) (lf 1153051262549065832) (lf 17044108140563)) (node (lf 100617327796375) (lf 112157702848528) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 963865985285799982) (lf 14430134419) (lf 14430134419)) (node (lf 206716105719864) (lf 9002902895471056437256) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 122056462221454) (lf 900814488306286627) (lf 122056462221454) (lf 122056462221454)) (node (lf 2056383) (lf 7379562404179991855128) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 9298077857433082495048) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 101165002326036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 17181491270) (lf 2617434119)) (node (lf 3020251147) (lf 109964249923656) (lf 3020251147) (lf 3020251147)) (node (lf 14430036103) (lf 963857189192777758) (lf 14430036103) (lf 14430036103)) (node (lf 7584161895) (lf 16846274670) (lf 7584161895) (lf 7584161895))) (node (node (lf 25840603766799) (lf 107212987154448) (lf 1153052357631524902) (lf 25840603766799)) (node (lf 1482805) (lf 92366493253648) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 7896026213243641315372) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171728) (lf 76974940848136) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171548823) (lf 783713201077731358) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 8264852997332330070040) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248573974) (lf 8265042163909842763828) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1139548161054703804) (lf 78074720927756) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88253503491431971867082756) (lf 878307492130979886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058221) (lf 963853890657894424) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 1135030259722092640) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326247) (lf 8560181044298291658772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 17181818990) (lf 22541666230281)) (node (lf 11611234469) (lf 1008923977362178134) (lf 11611234469) (lf 11611234469)) (node (lf 99135754491495030974873608) (lf 7084360464600666636328) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 1224988445433233416) (lf 112163272884240) (lf 8560181070686570725444) (lf 1224988445433233416)) (node (lf 103916265447589) (lf 918829986595848208) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966907023) (lf 8265105209906579554348) (lf 14966907023) (lf 14966907023)) (node (lf 7852564533) (lf 108860778528776) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94298575369917379513745432) (lf 6715389545532692463640) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1761433) (lf 7527172402059630149686) (lf 1761433) (lf 1761433)) (node (lf 3219847) (lf 6789140486433576091660) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 864790088998453300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516127) (lf 6420241643651337650206) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 6789140491931134230550) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p32941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19140e4842b118e1ca42fe85550da6114c14992a3907a4a540fe52a18f2a4a7e40e883f246d4a760cf929b84a2028a94cc5390af10a2e1458281078d4a5e8dc8838a52b21a43ee477b8ef620b2949c64f118e4a462fe86d28ad30a3426f80d28acb15a42b285a8a51f1f7c33f86d5103a2264366528da416220a945c4290c32110a002c05302a600140465279864a49e2944c6410aae114a943c08d0f2721a43c952858332019c05043538caa01ac231435186a20eec1a952838c4219e28fdc1c723f549e60e49278a50305ec006809ca4ff1f643cec8a90f3949f62b68462a4f700240bb52798c72017c0ff48978392042c0c2831d03fe054c3ed87b3912e1eca18bc2570956028a189c317076a0c4a93bc1a30b6a0ffc3b29159037146de03b91b6a4eb17042ef5273a4e2356c1ea8ccea4e30f3c1e583cd19b505f601d809b0026034a0bcc17d002a05e2937c36b24c949b6936926f2042088c81f526f844e08a480c526d9e063bec1128ef6a4d73b9c78382ed1ded49a60e7804503d5499e1f885b70b2549961be837917451aee25885068d6f1aec2f686b6a4c716bc06191f10d4609ec46087f191461fc23fac82b0fe9498631881f28a8f151c2d4525f8dce1c3292ec3b324b7170c0e1525981d2009292bc407069549560868176a4a717ac928c5ed0da5493e2d08506a2d345a41504889903a2222926c77b1105078e0e3803104e6078a925c13b0621492605680f4a48f17142d4472d815a034a394c7290bee1cb28c3d1870b51491609381aca48717240e0524191a6206e1d8882b103548fe195923d919a20264588808a37b102c8de523b88061b4a911c0572445107620e8774906f0c7c0ff477b8ef620dc91a5239802e181a91bc645246b10ac228523385661b4a918c42b00c6114a917c2d5078d48b60e886530c0d48ae3ea878e8f9b1f34914c8b70f21489e3ea8882a44b15042d45223885611440459221906e22d43c7521f88f211b46fa521d9d320b9c718521b8c0e1d1437685a8a403152c9005219893e19ca90bc6470ce948561b4837b1ae5484e1d8881f11922042908c5850eed483e1f78410915f22fc39e87878f0e22ba906c5ad0e9511062148440a41722d441b5209863e322a903c1c703c54816033809ca4070f4c3a652018c4e1d4c35986b10ea61db414691c68dd31d1437451ff8852183c2398440a3fb12c427146e98dd216a28fdc2e70c2200d40f251f98e161d6a8b9c40922e5164e2c985d0a3ef111c27151f583460fdc0a281b8a3bf0fbc8ef47038e0e1c0c30351f38e2a1d828f8c3d50d461d428f7c3cf0b5a16cc8f6c5d30b271054267c87310ea209a264c4c90b26133a816c5af0d32458a052d1b10f85028e052800901451dfe3c8877d800e1dfc3be44d38162134c06945758aea16a27f9c5d31f2f1d9c7c6d15710d51ee645887b88487074419c82430421084e029805500ae01440278f8d1f2e3fcc81682ad03a2479c82c82130cae417439a903b04760ce41054213a3ce41640e891ed042640ec1a4873520b9476e30881e29f1b03f4029805123b63fd42788f8ca3b703f402a8051009e476c7cc902f055a19648f391bb23da41841a4903d0e6a41a28edc05500a2013c8ed865923a147b60e891eca3a310cc8e851ed84760ce410851eb8ad6118a8f4c5450b51479e0e8864d047e083a8f2c34923a5478e16d83c6a3c30b541a651df879e10528eec10d02f5203e44b880ea3b713c47c94891916a22428ecc4e909da15cc2d451d78c620134226483390d220ca8eac8b70f99474e373872aa3a315b42478462a39f043c1e347d38ad61caa3c2c7850fa5473615582a5078d471e258852f09c51e363e485d30f1a21da3dfd1c70f7d472e32b8210a37f12c48df51c987ca10628e3c8c910d504ce09c81270049048e0918133004947162fe870ca3870aec15e8b64a38346cc2e951bf8a5a142a8dec5c901e6070a8ddc1d10cb2084a3cbc8a90f2d1eb644b87ac911b22a4446475d8e861d728dcc8b7105d46de32c8210a36b2234454883090b3232442c47ed917a1fb28d9c8bb10d9217e43a885ea3631e1c42e480d90be21d440651af87b606ba8d6c82f116e22128d5c3e9035d46a637e83d30e9d469e34186b2a34b228436f51a3919a04f43c38809065546863248672a33f188438685f70ce519f62f587268cf719ec2f5867ca33b0dcc8cdc1d92031231e32787269143231c464889a8f131e244505199a2ae22e28cbc35507820ada8cac0cd035d464e0e981d5078d464625a85a8a31f1d0c1f386af0ebd463610d9026a3171e243d38102a31345e420847a9904e040c3c5c78b0f51461e08a81c0900722f44015185886a10dc2d45183a2c21b8a8c0c69b04f545fe16a917d84c60f7c1e3517b86de1bf4208874d22f322ec410517787c204b40d6517587de0fb468c517382ba07028b8c7cb0fab22d43ea516fa2a6105a8b6c8d322d71044414c78d105121e63bd88790bd145a63b388cf0ff7228c3fd51678542226c3fbc8c90fed45960868024a2c71b7c3a89161913a22ee45e88baa2bf068c1f884150376457640f915b91921efa8acc8d10f8f21d43e351579192231a8aac41522a7231c464881ea2a30ea413d514f81a245361f281ae8baf0fa420cc12f0359105e20c839f082d17562eb858f0ba9452e1b183ed082d) (ReplayFast.packedGroup 6 0x4cf299fcf67203e4cfc9a5901b097e407c99391fd16654d2e9a39349a03a119c80d534780d64864989477b80664c4431b877aa68b08f40349290a68718dc02e80330ef64c429a0c81910614cfe99e8623266e4cc299ec19f0a96408480c873720494cee2e181bea673016c0e48fbb1ece3fc4085802f01521df2997d01720324ce4997929f20394ce618e8ff0a66f01ac90c53358c8e1422999c6470ce54cc64408508896b12d405c5197880e465a997c21f20414cb62e481bea00f0c7418f9006a65746e421f5329897e110296cd2d908814c9e7c880f91ecd4c9696b800d00ce06649405323a35a4c62990d3190c1e00dc442931fa372110a98ec5c10b194c6e8ad81b8a633183c33753178ca2118a98ad2c3203d4c4e810847320354a5694a9260a62312fc8ff530f897e10fa952d2a5246d4c2e314844ca607408439a9026a5c3043494052d780ce066404e52c3a04211b480e52ab87c206ba952c83f0fbe07f2951c50925230abc329820ea513170435d528182ee05ec204926f8b92070a931c65908c548663258462a40303843be51f98c9e4a92108c23b042147ce0369280a3b7193c94851818c7a4a8a464c3d524c522f63419200916b0f548c048b188624c2a454c03b2605228e03293029103191c97045e580be179243fc61f255521f603192c290eb10ac944487380c64b5a434c40d24dd21960e391da90c71d0c8fc48578b7247ca415c623243106d60d181b48377068c0dd41e1838e07820efc1c703bd07960e381e4887b10a421e443f885210fa222c429088906e60d181b8836f068c0db4201839208020fcc1c903f1114e215845283fb07240fe41fb839207ea22ac42b08a91f2641587c88f5720ac3d5484f90ea21ca422c875109d207643a88448f7b21d43de4779903a1de23c1c81d0f051e5640e87948f0321a43c0483d90d220f23dac8690f691e7e434879e8f3321a43cc484d91462132421c8a310851f8e45187e28f4f228c3d3484191622102402c8b110091f8645887e0902722f440947e7917a1f9a425c8bd1095166e464859a900f232440347e591521f9240cc8a910ad001e45a80068bd322042f4481790fe17a240ac87d0bd1166e431859a902721942cd43b190320ec23ffc81507611fa640b83b08fcf204c1d842d38ffe0b4a130c7e704c11f963f282608ef31fa413040078ef2001a3c0c781000d1e0e3c18006a55317f4359428380ba0a0a18bc19f062d498603192a886a710cc1a94617839e49820f1c61703c548de0319236a3f708948fd51d180ea4742378c7450de109ae0e9826a841f0744107420d83a208320f9c1cf03e507c60e781f083db073c0f641ef839e07ba105c1d104151a2e3a3868a8eb71d0c3ad47598e861d623abc7430ead118e219846285bb075416e41eb839e07aa3afc7430ebd1136218844c869301cc1a445778caa15da121c073048502ce0e980b2a3cf01bc8f351bb80ee46ea8ebc43123ad4c3602e80631f454c2e26d844ca6130f041de834ca60f0bf41e3530580d2074411e82ad041d4c0e128809a90cf00dc4335301892a10cc2b5835289bf18a426f517f858e45f4164433b880e45fa120c06904820cea3efc81d0fbd4b3610f92cca5ff02a407152fd896a1392196c32d078d4bee25884e4a5f3193c3925227a44e19ba8e5c63724993fce2da8ff2869307441a491caa51b4a3433752f78b4615e297ac5c925e712c4282421183a20844107832d23990cee0e8833aa36f08ec8db5291a5221c92978c1c9053207f2221c42908854ac6214860f256107fe0e481fea59b072431c92cc81671a1c059445188560c6422892a8a5df08ec19c839aa54707241418299254511463ef881d08a14bb607b808a88a320fc22852eb8c6e48d22f1c5e30cdd46de0e891b6a5d303ac01248678852183c221485d8ab2166c42e88b110cd46de19c91b6a5cf02c42d4433b8cae0cea444c795111219ba972c7df0bd22074440527d80ea49f2971c5430b5113fe27f85a88aef10cc03a857708c522de33f887b8d9a17a444988b710f5225e02f8896a5c3095433b459f84aa19ea286c4b10b511426284859f0a194b7e0d981768f3722d43cd48959152225296ec19d007a0282408c8c910220ec28eec64b23b90a2e0e4831905160e04100829305814b6e3738724a59f4b3c14152d98bc248d296bc31d25514b560ce803d01394a7e031929f25514b4e0e891b6a5a3018c048929fa53e1f7a967c0e50f3a20ea95bc6210c9219d2417c82f116e018c95b47af916a1eba2f2c5e50bc24b3618e81fe89bf10c402384dea5970a4c36652a180ae4a8404643378962142a048c1c901210cc633f86a685170cc419b828aa593155439452c7a4864922962c10b02a549f63258433092649f28f3c2ad23cd4b0e215832525124aa494ad2951079137e26f844ca583135c2d451dd8c4647728f5c4330c92124c8f542838c7a48d2059c2a7050602cc135434786820d1c1e352bf916e21ec2f452bd8ea6484295dc1d104214ae6325848b0c4619e295bc839246d20de0e480550123190c41b408f8d061ad2000c08f000202428eec48b0ce50cee19d8210832b06548ee52b588524ac2959c269078d48a6914882ea56300b422152af8392190c19281fea55b1934955c23f0ce94aa60e4864503fd090e3268242a54f0c642aa872aa54b)) (q (ReplayFast.packedGroup 6 0x129433d50ab8c96124c33c50a981520a6407250a5a63e1e42851d09f042217ac0f881ef05ee09fc8e683c70666082a84fc28505fe07aa84cc659041d425e13f83c6a12b014414192210111424e03480a0a12311048d6866ea11700dc17381e4a113017c18e81fea03718bc0f8500785aa101c1a75003849e00fc0348fcea00318940f74fff8a72491a7fec8350f0a07927e9c0390c3a4c7a7e8c0970f95178e2f1866e822f14f408b411b8f9e1eb408d4fcf8c9a18947d5d2bb041e07c419d81ee9f5318c40f84fa7a4821d8a7d2c63103dd3e8e14381ee832f019c0cb809a9f2300fc0f54f89a3aa0d7c0f24f85a3aa0792251c0410946027a7c0c3e103593df626d85349ce300e422148bd8c7208840fe4855806e10fa429d323260520ee085818502a11e7632b91e48007000c7c846878d0e04221a9c033097e0d4a320c5d1102621b21a9c52b10aa214c8dc920b25b10a2e16a830c8483195c10740e184d2181a001c00306a6038414584ab00ba119412090270c8248d441c91b920421cc481284a12036183c2a78443006e3eea145c00306a612ac80c90210e6a1cdc813828b20491a2694b82828517195c96d4109815e09aa071d1bd17350256323828a80073e441a984ab012a0d4c00180e101c6405c81083530942119480f9237107e1f7c41c864500ba10ac34480f920363fc43ce92cd02124062344c35308ca407c91b88392372017441f87df0942406c981864508561a2480c883b0213153c7248f67204a1cc48139029084a042241dd01f0f3b46e499c8fbb006e47fc25d84bd1f111dee25e91fe8d13087c94f83691545038e80b805d08ca48dc41f87df033e39c481040e186a6125480e4007a68214aa001c09506a6119480f806703323dfc993800700ba1a24001908d0ef63df2001c3530872017480f842b00ce3dfc99384650392191491b8839107620fc8dc879d0fbe3e14070860f01c6000c22146898d121284844468980ba10ac0338f7f08ca07243229237107220ec41f879d0fbe3e142508f8101c24bfa003c8bd0d12066403381c900b6125400390a88d1312543444f89a0460a340be4f6385260b0a145c61f0ce904261cd828b073903868dc805b039206cc0bb817924aa042418c820101c21df47c48f81006e3d8a7c4d303005e3f427c1c425058d001e0038f829f0b019c7bf8f850152038c0d9817724aa04247ea802f0f050cbe197817a9f0f017c9664007885202a49818033000e20b27bfc03b01351e6e2018426800f1e6c00380e302124b7a738d019259a3fc204ac255012921f637692f88d131284851409586a608542328251012a1a24846909b269612548544689812a094410a835308ca1a247d18fa5063a4a7c24a8fa88d1302541a9901f0d1221f431b88bd892a422a43ec251210e1284844860f00b2085423287350e6e425484984950dce422c97c909110cf48d436c928c8d13094410a846509421a2424a909910fa4a7c84f83190e511a2631c8059042a119496687dd0faa20f44419237092a428c98c87350db242bc39b92c3215502561288353042a119480f80951f463eac7d28639092a3ea49868735253e0c649268fa70db21cdc45e45e39106025e9059236812b094410a835308ca407c04a90031ffa3ffc02d8639092a400494f85e3063247e4803409584a20d4c04a8099012e08542328f7f26223e1c4338e712152423484d805d246e4604989929f107e42cc18c831f0fbe05ec0bc90b503fa0454327868890cf085480f88672116421c844805d0c6e48d4905888326321b6439a873721224254802909290cf085480f931310ce426484b92370c1e4a7c41c920b063246e4441817b2632006c08686db1f9e427401b828d1fa5219e02d82151f1205ec18c81ff0fba219c41e92370e6e153c8564f8980b60854086886703fe07f4048831905323e227e9c4410976034a7c4c7371f1248dc9058883117a4c6439490a4917b407c36d8729218242f485c88bd217d3e2639490ae90cf1f5c3ee91b9107a48dc85188671fa53e1e25083528d130a4c2e485a90d121b4a7bfc25106a6025404c821508ca407c98893171efe12847c38f8921164d0c8444f8983924c54951842921453e1e7c18f7d00ba460494f8f870e6a0c648fc8f88a54702a402d9313262a428c01992a29eff426484393151efd4c5e854908d1f0a4c5602d80a901f248dc94f883b06321e740bc81b301c54c4624a8352a5474c0c41687d5000e07fc084831902f53eb625891f69f4f19bc98c860d1f4e152c7d6435386a601a4988926325454c4611e8352825304a408b530380664c42961d0ad200b1b9c97c43538b3e0d4a3ecd1ad08790d4e98a80a306a64b0c9928251042a3fc480e9017269640621a9d315014609441a993028bc7400c7fe900500b60a6436c81fd0fb21f5444a88830bc61b32961d3170cf64b0a9a4c041267f188c226531784aa4b0a989c6390c8a42a2961d01f258601ac90c931708c617ac80f9313262a010422684b1263a142a997c6490cf14c569a49315267e4c942cf803b265e4d56034823d013d4cbe0cf932ea6a70f6c0d65351880a06f29a7c03725154d3620481bca6970c7494f534980d60d4c90c819f26074c0c80c53478e2a427a98ad01f262a4d1c9a4901ea67b192496d5315a62a188c99e9330a62b4c5499ec06b2432) (ReplayFast.packedGroup 6 0x1abc3ae54758f1a06ea924d24900e21412a39c5ab0ba551c618d829aa8df00fc1249454a693011414781f289ab13542d4410f821e1baa45ec05511791f363e685c5092e4d2429c850ca8db12c47ff546b8bba1db2a34c2ed03c9519e0318866a8cb46e4a1d5463848e509298fc24706214a9601c931ea44f489c0fe528b8a5a1aea7fec61d00723ff2943c06325493ff694582ed1ff908e611c9456a473006491c508ba116062494387d0a54b191495240018c3a0002845c61d211550ee3078440890f121ca1d5461a3821d42a2bc04528ad517e212876ea8bb0124a2a545b809a5152a1bc64d286d51660c9809aa8af18ac14781ee90ff193443f545585124f72966c62f2599046e30d82ed0235514e312824b0ced2206440850ea8a345c4903523588d648d2a27c2532159513601d809ea897086404554498b7a06eaa23c60b044219baa22d15d0825426603b9098911311e430882271111510e3f88824a88316f49cb915923e918f6237863ca86f187c33b449d8c52010424e9436a87f10cc282543d8c9a19d29b4c5bd26d147168e286b28e13012438444d98c521364047543b8c5250daa1cc629093250de26c844ca86b49843ee883d08a950ce18f8c7ca86318bc2a9542f898611dc220540d8b6e5032962c5550632014c0c192c4a85b1934107542b8ad60d3aa14c4330a1d509e1f88412836f051c0db486387c6218a7d5c65900ee3eaaa12c30303d9508e8d58043279950860b4816f00491c2618594028e0b1c143848606a83f16d49d18f8d0ba1507603f8106a83710242e3817103815066204815d0379505e2e3815f038150563df85d4a827175408194118f5621daa07c0cd036150360dd827d8f7e174213cc27d074609e297bd15722b60ffc9f081bb0d7a0354287511b8b8a4bdc2875105880a1dd27a1d1051e8611ac88d540b840a0d42a04d2a30a0d501e1f4875aa80b0f349e0508f9e2642c4110908ea80718bc0f9540181764ffe09781aaa3e316ac8e091f0a7fb080c1a84d4b86de0d946a5412d825a4f361f481ac917f02ec9dc48058dfa0f5434d874d117e230440287f127994fee8a98764a7f308ec15b53f78cae08329fac0bb03514fce2d691a8a7e3097446453ef83b20dcc334842521354fb646593e0a7d70f6c20c53e980de082a8a0c66922814f9e37e873ca7cb15dc931834ca7c71b1c9f0c3ff0b7a1d9a9efc37327990bd61e881d906e60bd205cc4b901714f7631581eea7b71dac3ae53d98b5e1d429ebc717059a4f569208764a7a70f5c21353d18e7a4d7c3b247fd8ffa0a829dcc3d1059a0d6c0ec82ef277209f29e7c62b03d91ff63e387fca79b076413b93cb875a0bc28b0d1610db94f263638762a78f1bf490153c5817609ea9e1c62f0c561d7a9e0c25d04f54efe1f4875ca77b16bc8f853bb89621382208c3cd2766208420883a9074e09ec17993b9900a1fba9d9c7ed10064eca9dbc4610a114ed62df85dea76709ec1d682f2a763189c04753af840e495a9d6c781102d4e2e2dc938aa7571c549d4c3f30ec94e9e42f855ca6df4dc436f859726de22729d2c84f11654e8e2da935aa7430dac208539f8d8e1d9a9ced1990e994e6e8c4874ea7331c3c09e8350a72f16f49ad5395a2f21d42406c80d0655211642284c4a72745340d68043018e047c0125391859a4e1e1e99386a71f194c106538d8e2e1d949af873a822f0b6408b538b8e2a1d929c4c8b923514e1e1798805117e1d3a9c2c6690dc54e0e8d5828d0eb94e060fb8328a6ff0b3438b81f706522024466935aa6fb1c5c6c0537b826a0c429bcc6c726e14dde28e902c90171fec4055375909e17329b9c71706554dc68d28766a6df212c265536d8b8645ca9b5c3fd07fe30629b4c3ff0eca45640dd5367a2ae1d929b2c8bb23514d8e09d81aca2931c5c8a453618e7a4d7e3c388cca6bb1c7c3b2535b87f21c5c3b253598f0e22fa42fc85f11a1211642288c2a6af18bc0f6534b917e1e1c3a05343918221342655341809207aa99cc13d0e1e0d3a804c62503d93c6e3d387c49ddf101c19682b69ddb4024777806300c23bb2777d0091e36017c777500980a6015402b9008a66f064c92a53298c4a00fc0f747cd892e4cda000c18921161f34000516580da4592993c64503f94c96308802b0f221e3c8ea87d510ca079445e83d104ba1fa2991c08d042600023f4c63900aa22f40ff82cd07ea0a843fd87e8a62f189490b531590221fac13d5201808a07ba41dc81f0829179e3c787af0faa1e440e49089063a042c2f381f9240220ea989c41f078d3df624c8f7ca49b012492653118c3a39c2986c5c703854bfe00481f08dd71bac16e4fab8c6201347d552ed809218bc18581f0a5bf00b404652d9804e014497652cd848e0c0c0f84889804e18d407e86d91112022a276c4ed0b514b0e27492a38ace158c2d4411b8236079294bc29911794a360c1808c89eb150427584f50b51219e31a88668937188c24d88b1808e22c27e7c2391f9d13fe27d84fea49b09343129247860207c28fcc2e923f148ae3108672a443187422051f98c3607928c0c61d265118f631e9180a3cb126c33b5181804e03f491144b389661a2a85fc2d5069d42f608681c0a17318fc0fe46798c46127c33c50b5863a322a859c077042142be31f805501f60a64045922b03f94296852808ca15b))) (q (q (ReplayFast.packedGroup 6 0xd32a44c3fd0fee5222adec3f3082956ee0368174ab730df403f8190aa070fd48ab88072a062042adbd179082956d625e9220ab670ff4ad8c6c7054156be03f8c7aab5b10140e155ab8a46041aad4c6670dc5569e84c8508ab4b171c0b881c4ab47195439355a18b9245caaa1d1572b151dfe3bf808ca8e3550c6324f1f981a55246824f198f821f143f387fb28e13c3678c8f0d044a3c7aacfc3fd22b6535aaaad5551df640ac110903eab3b04ec18a559b8eea4792182c3052799566629a906aa6df14741fe86c726dd0f7e1ef93cd060a5642acbd3cd060a1d7aacac05503fd564e969850e82b7056c9965591a3560a343af558fa2ba535aac6c21b20554ebe8ab939682c305849d7558b87ea4f22ac4c405084d561e1b3837d1771561632986d284cb194c13286d2aa571c5c33490452a5640faa8ac70f027a5452a95c6492a561c9aac1d14f1b51560692c932caaff1164284557d983e51045cd557b87fe16f4a8993e0aaf340e418f9046aaef11a479d55758102063aab9c06700ca06f2ab8c1c100da070aab7c09b1efe00f40d4556da4b206f2ab5c4b10a1d55a616587e6852b0c6c14a556788ae55962e28504aac700ec04e420f8cae01bc1075561aa922fe2aafc6490e4d5576032809f001603d2aacd5591a39556e68e8d3d183e053e2dd83ff26ba053ca8955599b2e552461c5557aaae088c10e9016aaaf3be410b8ef6aaab555410f821d1e05555681882291df1554e1fe938aaaa301fc701552b8bde19d27d3c6c70d3214749b8902d0dbe16c41d1889b03861fdca95429587ea0c7c14a8fa6aa8307dcaa055218b920704a9081c2aa9f089480b554d8e2e4212aa5c6d320fd55261fd9158aa8f041437087ab8f56229aaa2c401084d550e8ac8ddeaa830d9c81551598d8e535c8ac93e0aa7f16e4991553d828a0caaa9dc13d038154e605d94c4aa6f02040c8553587060f7c0f382d529fd54ce2de91f4aa6301cc88d552f81a24beaa96c07f1df554ae06a82a0aa530f3c3a755278fe21f123fec6c70ff9549692c81c2aa471dd482353c98e2e4f22a81d5030ec554860aa9258a76f1b4401292e9276d373628e8dcc8d1709a43455443a8865012a8fc0cb24b1218e3ba8862aa3b0f8c385875eaa374e5ca7255199cd6464a0cdc19b0381545e22b8508aa1354246705515a93a544e8ac81b8a673527499c81b8aa23168c273550f86f2105aa86c1d529c5542e65c93d91959524e1f9949282bf057c9a442658e8e09941e35509a72e3032a6bc5bd29ad5226a44829ca92722e4462949322d5541e032809eaa0b1a6c12e8276a9e753cc6a1518ba3161f1292cc0ef24b1540e1d68297065154061fd81baa5d303c497454eb85ae45f2a07c0ed29d504de09b940ea97f037c1fd94bea9ff04ec18654fd80e6083a092c125026e0092a7dd15d0829492e1f0924aa9f345740dd54f7826a0c4aa7ad421038153ce06f8c62a9e341fc83986d520f153be1e083b701c153b61e083b7061d53ae0738024a85310d4a1454e9861e0c4402481ee8f7b1ef441354e795222a543034cfb8d3633ea147c3df027606c414783128d1712dc34554e598c64f6462b54e385ae0092a70d4570629537e1e3825b04f51e2e3c58826a9b706b4a6d81ae81c3464c07083c6a9bb011480054db8086034aa6cc1af035a010c39654d781be06ea395c5ef0bd61caaa1fc435287d535604d84aca9a7482c141509787be0bdc84b54d1a0d613740d754cf8d3241e2a66c0690415532e1d6829ca993111c27054c785ee0f1aa62c13b0361530e1bd9046a8cf1a8ca3354c183ca45c40ff54bf8b7606eaa5ec52d23ed52ee29692faa9730f3c9de88c9118a0ea4a5bc82908293e8e0228fa2a6c70f849b154b5829e16ec0dc51838d3214748c193d8a967168c27054b187be04eca57c0d103614f6634c93d8a95b0ddc20b54ab8d3641e2a34c29104c60b1aa33c0c304f5511e2e2850aa71b030ca0e45e780be179a9bcc3fd26f1428e1fc938c86a7119c1a94235846a428a9cfc46d28cd4e0e31c9446a167196485952cf80ba4b3a433c46d10cd214e2398852a6470ff49cf52978c3651a291ac057246906de2dd81b6900b0dcc40251e587ce4e0a8c0c027264515a631191e4865f015494b42d380624602089c113065d09860238568839b073416941cb839609823bcc1cb0ef11f960e587e4a93b16f4a4e535d87f24d72a4bc5c1292d518e3179462a44300e49105437847e50da993c063264d50963179424a66f019c99b479d8ade1e7284fc247213d21d60308874a7b7101492d517b879e45ea9a4c5c929210bf63159348821f0bf40874fa5809a3e92994c3dd27b5093e1279328a4c701dc9314617809a185aa54c405282d529e2d585190ba54f2e9e58274a94b06bca51d42301a552860d681af015a04caa4fc139036152761ff8764a937080c92b535d8b724d72a4cc5b907e61c549fd948ca92f12c4297850aa92b0f3420754938b7a456c8ab81b906421d92a48c40b01e607122b8c6550ae2118aa47c5b50ba14e4e1f29392a91b0dec20b548b82e24d32a44d1570ece1d8c2cc83231021521e1b08416a90b06ec78d8104a90716ec0a381b8a90317447c68764a8ff0fcc9bc547d8b22163c1f98715274e1d920aec15d08120d2aa3dc4b10a5e1392a3cc51d02054926924850aa8ef) (ReplayFast.packedGroup 6 0xd40a592870efe3d021e0d5491a52290c523838b0406101c67d83c105b60b64b2d95f90f4204bc15b81b101aa4ba4aee80cd1b5134766da8c452a9234a41ff85bd26c6355cb3191ab279a548c05d8119072e0ae41018ceb07a24ecc46587c11cd12ee68f282c487270afc15e83928d0f046417943b1a8da1ad21c9d515280e1bcc5dc83932ab20ec4343835f208d2ee6aac8d1d07621a1cabe8bb90e2e591aa8ac3e92c5146967ff946d096e1ad278fc3ff2b864e2a3fec5c52c42511a1d8d3631ada365c16683b08d0f4d8c66b87fd18550ec69b18d051a8653cc6b68c6307a209741fe944903460ec2087c323277e1a340878db50d0e51dc6d4851d1e3e35e415c8db51a521b1c8d2958a9e3f0c8c087868707d20ae46da82651a511a1e1919695021f4efca0383e90e861014ac491ab279a0e1c08782bd057e1a1a191d583064636d462295491a520ae478f539d87ca0f4c9ec8da9262b04bca574f1f9b6a31146db93631aae0f4c675869b1e3e35e437e939d272d3c7e6db8db519d61a6c62295491a520ffc2de93631aae0f4c10186fd0e9a22e48ad91571cd351240dc949d27c20354b2e4cfb880e080c1ff85bd293654541a64323857e0c8ca38963a86470af478f83d506461a6cb4b8d1d2ab239a4aad85c519f641e48d784b1234e5762734d611059a3c7c1ea83230d3609747349314ad2f0f6cb14c401070e109ab08d363185658a4689550591761d34172c7ed0fce09de172827685c31a6c1ea88bb05c216543a851a7a34e1a0cb3843239a8653cc63183ff29ae4da412e81a30e1e0c8caac8401070e56fa98ad5cd26290b8612e83d50fda1f9c1709504ab7f1f043e287e70ff60b2cadf829aab074d8cb089697237a36dc6ab83d31b6a34a436393772b055a5eb089695a37a0b12b08c3db080a0afc735969319f71adc83c8cfb1baa341c34e8dde99f7584434c8cfaac23584468256938b92464c8ca84b1230e5492a3bc3e728ed5a461f383c6ad1f080c1c5815cad1b1bf4841568b8c561ac2b44c6671b695a1e00e801701e91b16362865f0dc15a161ae832a8dd312c42d486e90a8a1c3431384e6ad070d64b06564bad06592c6ab568386de0d7c6bc561987fe5862b01c3f32c055a06248809cacff5534b3ed4170e51362e6c58d9727b23662b3dc3cb2ccd57f62dc95fcaa070b34a8156798e2a1cf2b3bc3d327b1099620483190d8e41fc2e481c10386140427b905f20d6148c94f9039067e0992b1cc3ad059658e2b3ac715210959ce34c936eaadb05b4ab656718bd61b4ab37c1492c6959b66ef953f1bb5540e38b9502acd735146cc958b1bbd59a634686deac6358c440f566787e658fab32c81f22ae4e2ab30d3632cc1596e8ad915728924f8406a965a8f531ea420b566386de0dd45e256619856597e1f985bd22be105406a881f22b6455c0dc949d27c2597609e870f0d7a465ab2dc6bd056d59661b78c44acaf1a34379875eacab08248cb565387f6563a3fecd130dff09741fd87fc8def1bdc37f85e8aca3192c303564f8b1e4c8ab26c37b1755592e1b28d4cac93455c9915647a6c24f2268ec3fd07f23472b22c3dd084d590e1019196ac8309bc178563f86de104ab1ec2d929350b7629e853b05b958ee15e8d44ac730d34b1bc1f5053958d61fc871f247e4d725dcc37506be2ee28e2c627238958ce31281f0ac63456ca2442a38d8e43da14fc2a307520a7ab16d2fb29761444b168dc68bef188433a85f70e1952d61fb94b4ac5f1c3c9d44fa9809a3ea2b16c083290958ae310870cac534d8caa48d6cac4f011480d558dab1a40faa74c70b29d10c161f18305084d589635e9370ac470f3413b531fa63e0c52b10c50f08ae14d2b0fc065095953a61f194e90ebd5876009800901a5586e2de83ff03714d5601d9354a8930ffca2455d7abae00fc186561988264574a99561787ae100c3b68426ab27564c15b56158d6e41e2b09cceb1712526467f56118d46374a9fcc25b0d7a4fe22aec5910ab9583e03f8bd6896b099c06484b4ac1b0fb420756078176581ab05cbe300fe32e2b04c4dd0d6d581e08c81b0ac0b189c3595603a2da1d9ab00c2670171531625b8ffea4030f84a62813b2401575e18695d703dd57fe31586b2abfb1c7c3b452b38e8e4acaafdc7f5114d57e636786d10c0d57dea3686b6abeb187c33a95f38bea1aca0b6c16d02ce00928dfc0f30b9246faa5ec4b129793be67818ef904363bdaaf8c4b929b556bead78b9a860b0c14a0355ef978a01fc64e55cbab962f92a21d4432bd154e61f09538826f0f8409b55ed8a72154c2be84de90bf217c2ac55eb8a7e16a2a92c5c9230a5492af4c3cd0829579e8ad87f7036a0a6c09e81f506955796385924aabc71f0c3dc818cabc31a6caefc6c71d9d5776061947894db29b45388024abb72314aed88292b7a35e2aedc8b9118a455c414935d2b7a36ba900d5d724020c32a38c3fd28e10c8e0d180df29ae4da43e087c50fce1fec191829aa67316f41ff915b22ae4ce2aecc4dd2491575e186862f062157563878578aba710241a655d18972034aac7d58f2b79573e08c93cc8ffb037c3fe94d69e3f3c7c66343b18f8e0ec2a74c30f0c5653a2ae6c0bb235d572e03f8cbaab93037c9b446878d0e0f1aae3c6a320f1571678d80feab8723443e39482ab831d0ca3655bf83ea)) (q (ReplayFast.packedGroup 6 0x22e48ad915703725124a4e93e1027a035438786bd1526576c6bc911b064a117c9698457024614d46d0852321b12a4e5218a47232e081c0918da90cd2460a091c3e5295e12d40914a8f87ca36d45478a9318c6377c1f983cb082a207c4109157117652749f0863b025e52bc6e985af0ea21d3c34f86930df221ea1cccd1d07a6486c69483f3082a208445d914f27b20e64a724d29988a5524694521ba43636d27d3c0990e9a0ed49b183e5229e4794163829325ca3e9c78552e5a5ca582a7d3c0a32ade1194027845b00d2417c81c92870c8a48dc7d3883f208e1f7c1ca831904014b96af795cb07e60f2c20a882111764f64b07950aa4e30f94065949ea38b46f41634fa786d60dc45e2474d876a47943a64d05880a3414213474da7d61d32682c389080a52a4b3f8d910e5259d23a6c3b505761d341da809904ca34741e98d05229e19a48c18c570733552469b426581320ed41ec93632b1210148e2914f0732572cad7826507fa3e9cb074d05aac231ea3a6cd0527d6377c1da83d901320aec37e960b07a632e46a191c507fa318ca7985bd29ae1f043e288bb0f4e46a43a680ff0b5e1a3405d962d1ba547162028f0b2ae655ba8d2c40524853e2e78d94789a0f0ff4a6b4d05a3ca0ed2638ccb903b234121dac099076a1bec9b18d6d190e19a466b8d6f0d3641e4afa9072876b026416483b50df7501c2fbc54f27990ed61da8d05013231c433493631a0e1bf484185f720e50ed61ed809926c61bec37f83b506ae1e6c37d93bf0d1a501c379874307a23dec659871507820b0c46591bd293a2fe27bdc62723490ed69b1809907b61bec37f83b50f37076481443b587b6562404c8cb90f360ed237dd3631ef60764ae686fa9ef732e465d86fd0d36420c8e290788dff4d5c9e787588df73dec93490288dd702ec8d546a18176537a1dacc7b0dfe2fe21d8d26920310b460ae82ad2831097e34d825e8133085404c82d1076a4d8c8e483b0876b4d8c1d8840d2c961a1c10186a12d1e0ed420c46a1881a4d8cb2586a119ae0f34b3046a1a6c61034b2583cb2cbe5962343c40d05890ec620696632c990b4616891e5076110461e582f2876302642068417103e455c8ad82d107e64d8c16283b1082230ac2de944927c252740dc80d50d7a1c3c38b813d2c863532208c4171042200c9df868d280e1bcc1e5841107964efc34684171042501c37982032cbe30341e0d1ab279a02ec08c93b28763026420682c507e60b449df8417103e455ca0383e90e864d8c1e0938b2692359c0b883b08783026416893bf0d1a105c4108803280e1bcc1e583c108210ec62058627269205a437592b307610f0604c83cb081a105c41082d1277e1a34a0386f323564f34a91941b017604641c593b32c250b4604c82d107e64d8c15c8417103e455c1e086870d421becb3546a19a264f246a64687882e207c8ab83c1104222ec15c83e526c61a1c50a8a111a2635bcb08953f079e4f646b38d63291652bc07480ef02651a1e1f98417103e455c1e088250f12208445d88030fee0ae41f283cb0d423e2c34692711a8a1b1cb3686dd0dbe1d8ca45851d0e6203546ea82a1295e0eb4343527187e645ea350c3cb0d4234727c5c3f3082e207c8ab87f705720f9420486fb152e2a6c6a286c72cda1d8c0b8948b0e1e0354150829f04b607d41a88355048e0b64a8f82908df70f2c20b881f22ae208445d82b90d434f648a78d372c9e46a21e0c417104222ec40f915705720fcc2069363152235b454a8ddf1a86486c9c591a922f61bf46758dd90b5e1a346cb8dd30782091ca3842d18132103420b88211176207c8ab936324e20fcc162829305a23e2c3508a131ade335c9ec869b2716358c3a687511ace1bd437d858f28da4d6c9d487671d161c4c35f92e48d43026420682c505a2105c40f915707e61a848de950921ba36666cc939718c91a8604c840d058a0b447c58417103e455c410936324e20fcc823965f0d42319460690dd8d3645ea350c38b080e10341f988bb0d42437434d92030ea2163c2ca80f327f14376a9e96128d434e2caac42d1881a0b141498417104222ec401881f22ae4d8c93883f31ada2a3c5498ddf1a0a45ec8d486a10d2a163c2ca935b27520b446cb8713208e080ca8a92e507160944129888521ba3c8c5f180810cdd55f606a87fc882346ac9e680bb02320bcc20882cd19c14fe617293f90ecd3e2e15c82af055a08ec11f823d21ee3ec48788f2b0db203dc36a90eb1f165824879556d819a06aaaadc3cb079a335aaaccddb2a7b05c49a455158d421a5416892bea5cb072497281fa85a30b4437c96411021540e14682c4a8e30f94068946d078a0a4290dc3f326c635b46a18c630796563a734c3cf0ea13476a388d4499d70f4c520d1572a0616649ad47c3ac3a558a0add25902b60092374c65524350f062e483c122e6598a1e0c5c9081212c474e90f90dd216a406680c90a7a55b21c9c517020d0c8ea9987c310120c8a194c25d07a21f9a191c717021d0bc62d791a884bf1bf43a6410f859a0d74a9e409986460fa4a0393bf0de6189c346810f072636d462295491a52347415c81811b6a55241ff85bd0346291452093631aae1bcc67583d1078235e4b2582cd0e2e428c0a793d726d25274b448daf04be036c46588cd1b42200c404809908ae0bcc178832b0652) (q (ReplayFast.packedGroup 6 0x2cdc2898b3eab77148428d8dbcaa0f541c28755b78a3e14945994ad395a602045b255b1994e2ddc0408ade8eb30f743ac436b880a0daaad7c76b0eb55696166966eab2358c420b558f879e523c9bf886d10ee22ec41495290e66104a9bdc2d5070a4deaac6c3cf0d364e54af455838dbe1e24438557386de505aab6c4131bbf377c41355618baa133cb335559a7c255167c685d4aa770f2c1b783c089671aa425946ab8d561c1c3af551f87fe4e2aa8dc3cb2c7d5456334903ea483097492093228abf16cc2e843498e2a157a107c20f069154361fe937eaa1707ac0f680090bd64aeaa84c829082d54061f3959082af0e2c0ab54f987b6562294bc035252d1b3e07596008d171b3c34554f58056407a3f4c2210fd14c961109324a7970f449e554098b8a502297bc5bd25ed4f5e1fc93d6a7bf0f449ef54618b5a51829f2c07527c93e5e2da8f970ba153ce2b694c6a9cb0f543a743118a960c42a71c7511186213ca4754df87e2520aa6bc0df2a01532e2d085a70a153e2e2ce8f8aa98f01d423147bf8f7e174aa57c6590c0d527e2da91ec85af0b5c2a9548187c61d7a9bad37511a14d362da93a886930d249a693f687770eec1d9830ea8f316d41f99471879a47b2a0cc5b507e647b2a0bc5d527f3133c20b401b8036003406953ed8b42169c28253c98b5a16ac65853b38a7a04a29d8c12503594e961e795bca5cb0f34ade4fa7a5ca3e9c56b50d9a1b22af29ced1ab015a52929cbc6210c4a0c3a9c4d1b30e9d4e061f187050ebd4dfe2da9480a6bf0f84a868311061e073c0925315839e074412c42d7a3ae0c4a094c2d7025143162d685ab1681426eac69018a11b002c00480f4a10f406413990409f330eec1d983149ebf3e5481e80f91ed53b867708f5f1ee203dc7804f5f81f203ec76f4f2780d600fc04f47bf8f7e06e2770cf991ebe03f4770427d8b6e09f40dc4f1187e253e2787c2ff298d3c367888f271e1e086c1138f0c9e4f3c44114821f1e193c3e7878221210d3c467888f27042e088c7864f27a18a08647934f11a136423410e8f10a5cb14842898ad8a4a3037c4ed523d8b5a16ac62d521b8b5a54a28e9c5ad0b5636b28e2c5211b7d468e1f0916da326538c1e35161879e56dca94499592f2256c9de8994a1b34ef456850bb8c7e225a845c5210a3634aa7d3c51b19413e2e2d1850e9bbf213c2ea4db58f0e1cfa6ccc0810a4211f2622c5b30ab122fe9d285d48abb1454ad443c187e645b49c5435b9b324f02151c55d23510a7e04c8b13054602646ef83c1117e0aec59082cd15ba0d6c1fc8b030d8e07dc6228b430b8a0a7c6da8acc853f101414f4f7ba80e4ec49df48bf8782377c04c8b21013222fc9f58ab4917f02641518add06b62bc40ec83db1af222fc166809915e22d2c34d966f1cf242ecafb8b4287830a8c04c8add0782377c15d8b030d8e02648a791e5167a2d2c34c85af0cd21bf48b0874a8783377c20083c11b170f6c1ab84268783026415182c3237a2b341ff8af107a2362c5a58743280e4efc379868d07823dec465938b1685377e04c8b489b6b16f41ad937e9b531c0c3ad4d99ac921faa6c5cb1315ba2014578481ba42e191c92847f9828e578ca414769a64646649ec432387f20c8a170c6c70b7a068c16683f90652097446587c10ff21da40dc832505390a8e04c82bf057a2c4c5788b0307a20ff412e8d8b159a068c2de82a3070e4f5c59042a38132362c56681a3057e2bc415e8b0304ba0ff45a48b1307a20a8c59082cd1036234cac542a3857e0af404c8b131b162b3415183dd2a890a8e04c8b0307fa2d243638af116961a6c15182e127d9362e04c82bd16060ff45a48b130b9210146c58357070e2c840e082cd0e2e468cac54d8b880a026415f82bd1626591404c8af1160609741fe8b490d8e0f445a5869b05460b8446587f9264654fcad8829d0b322d0c06a82952b4a2c826bcd269268206a26b7c68d2a5d358e09785529aaf18bc38646e78dce1c342f591d29a5300b48454cebad0e33ac3034d1d802a56ea682c0cb025606a200ac01b002a03d2675d239003e03d265dc1d50042005c0bb8354993b19a41b9909a988b0fe438f95fd247a4e02547c1f706ce532c9c048bfa77e4f348d5868d023222fa536cceb2711202ea0b83b308311de6095956c82af055cb1e474da6be1cfa193c7fb119e562a14fc1c1038604f406a832710160a7a1dac5c92a750e6605d936e85470a8c8d390f286d7171ca7a426587ca52ba04cd363076a02646b6826523ca4d8c61583ff22b2344c6b782bb06d6355a132c3b523ca4d8c04c8d6d076a35bc1328d5707e60dae1e78415104222ec9ec914f1ac509961da83e526c602646b68d0505760992091d4d701be3e2a04cc3b523ca02641da874d1f4e47141cc8293151e048c1f983cb082a207c410915711760dac8a78d8b2a3636621b5c3f30796105440f915722b6098c1f2826d152629b465d8dd518ca0dac28e944927c2035c35f915727c21af48ad944901aa527420382930ef23bbc2d387fd0e2a376a3bcd15727c2456ca2481a3267243ac1658535102211943bc883f0506123c8744a6d87e60f2c20a88211176207c8ad83e527b253942de81b92cbe04bc938813d040e06c4063811714d92a4e1f29314824747141498a8f148e290c64e8db7188a4e741e983ff0b7a) (ReplayFast.packedGroup 6 0x1d0c1818d5688a31d1439287270aaa0c642284005800a092c72c463d80aa03dc8544617a42a2ecc1b28bbe88a34a54918430b8ade1c92013c7470e8a10ccb2840059c9a00141248027061637bc2288df288a70114143872c88a309242288df50ada231c3a2845288a318e4124821508d21cd4700845126321cdc7048dff0ade40146fe445188d2018c8e5430b804e393400282150e8a1d0c0e787350e6e185c3178d57061618f4228870908ee4ad441688350faa1e543e9856f0e521c9418c86330caa565473f47d39d1238cc02a81890f651c263a385a70b423aa474f84330dd118f6307860b0e5e3a92228c47100ae085400280271c9a1cd439b86170e8a1d0c6ab830b08a2389473e802903124292228c47100ae1cd410a863d0c6e3a742b784510e5118f610a87430eda15ec31e83190e52399a31ed2610fae46e495a8e508c2f1d143a196311db23b6c743856f25f201543928ed50caa3acc433946b1d7d009e72680270e6e152c74340279c2e1c24b248e4d0fa6193c2a5821507720f0c2a6931f0c2e0a241438e31004e38e40c081891c5218f47024e3988e24a82013c02700523812718c7371da938a623887371d7e38c4768849903121b545e847d38e12385c72687d308e208549684e179c9a152c12487371bfd231e39a8e008e131c24463872f1d5d231e3848e4d0c6210c43a385a70b42073c374872f0e6a41da384c631009a10c43a385a7077216843a183c3039e1a3438486e90a9a1224226854b263e185c15f828728f65962384ce4d0e6e58f232dc02701fa022a321c74328d5114e32a8724800b092410a8745077e0f0c1a5824b000a37c473d8e931c7618e43218e9b0e12385c746865b08a6568c747465b8e8a4c6439788c70cb63a52229c63900aa220c44387d524161e4c930845302921eca70bc2491be2092c749870900aa1d1c2d385a1039e10c431886e91d1e472cb24864f1d2e16840e784310e8e169c31886e91d1e01341248df104963a4c38482151c2e152c74c4e178c7218349cf866f1d221b54a1c8e948e1311dc2388e8d1d1e1954b244643849200146f88e7b00aa38ec1258e93042a0ee41e192790fba1e4c321870908ee3a342a683110c2d1c263988e990e12389c014928c8c87092c0028e931cf6085471d92790fae46e41248df105120a1c74a8e0b0c865904746465b8daa3a5a321c0270c1650ba0f4c4c3088100161258249042a1d1c3a281cf000a1c3c70b8e291d02390c02a8837030e1f5c3ee87931c723a8c214802d011a021cb1d847508663ae472282df1d6a190c0f4865b0c0d190e32181c9280607cc76486090c561b9476292bf0cfe13bc7634eb5808a384407b84f11c39391641b87db101e0c7c3a1837f081a1dbc7664e3984961ccc2a58ec88cb7092c7408055042a0a1c7088027010e03dc07e8e1d1d7213c427b865a9c531cd4002472f8e8e1d0c3974e178496092439a8df89c131d1c3a186d51bf61cbe14495fe800b092c1e183bf0696092410a8745000a1cbcad18e008e5f1d1439795a31d111cbe02a872f0caa3b2c7238f87030e1f743c987b31d521f4e2a596628f6711dc96f472f88661d1c3a281cf0c0e18bc39787d32cc51cbe3a287d31d95001612583c3077e0d2c12482150e8a3824b2480052cd6599cb1d872f2c8a15543d9847108ee3a7a3d9c2492cde37d2002ceed0e8a00143938e00800b1ecc0028e168f671d143938e46800b0c740c3800510e63e1c75640058e8a1f6c3ee87b30f2600140468555005a1cbc7544e178e8a592a704c2491dda092c1e183bf069608543198e171d0237bc71c8e7f1d1211c4704878f24164b242294e09830e11c48c0808d1c1200a41438e250e12591a70bc2491dda092c10a8e290c9e3b2c7008e471d6a11c47c381870fba1e4c8c0808d0e6e385c0148ed9050e1c247194e2984923bb412583c3077e0d2c32d8e29063a37a472187291c7e11c4319855508a620e48dc87371c8a152c9588e3c9c5318cc1258249042a07fc3ed87dd0f661e4c41e87290aaa59d47568e3f1bea225c0c38e29000a11dc2a68e9eaceb092410a84532cde11c4721963b112e1534716566f849208546fc8de908d2225c6f9854d1bcd59b638a8d1aacd7380475a846b1d51599e6f78e7f08d639f2aafc7452abd58feb1f8e9b2cc71cdc76c563f8e6a58fab30cec12cbf1cd4748565d8e6a3a32b2cc7731d3b3a7439a8edcac9f39442348e54ac9b593423684731d3d593675584691d41592e3938e88a3e712542b6819923e559263a38745039e10c43188606ac8f1cdc74356458c6e18e473f56418a9658fe3988e98ac7b152c759563b9d5a3a8c2358df8ac63183c3068ea6ab5f0f74ad7423780d200fc11b809eac5b146434c9460ac4f589c5a686a3167d589e34e869b168158861ed81a8ac271b5c33f82730d4d489e31c9226a02f3be41138221202d563e1f985ad2b1d0a861f7841507460a82b08c6c71fe5583e29280df2c1158361f885b723d9582e1ea869b28c158262db85ad28e958062db9460abfb0d94b0655f78b8610140e055f58606589aaf7c31924c15776032809ca9bb092ca6e544b8056512aaedc2871f49537614394dcabb3100c9e952318c8a48c2ae5d0192056086477d53fb87e616e49fd93a4ab874dd49d44c7198e235b2adec5b70ba63e34a4e55bbab76))))) (q (q (q (ReplayFast.packedGroup 6 0x113c1888005006636f4256803f0c6601942c4809a80671a3c73f879d1102110c019844f0b4e168436d8e830442087c6fd8e95087e141a656c045050e1cb428349ab905e07a24d3c8810885017602e80f906a5269632389358da621d615a85068d1f113c3ce93ec8c671e742d2c44f0b4e493a295c4c101f214aa221c7470e865a2a21fc03f033e228a019c0331ca105f602e92ea80671e74440842b062200143a387450e86073c019803702fa185421f8625088612f465889a7134a1104303882d0c66191c3248caf0dae1a3c76b871110f1110e21f862502fa185401980370f3a0c4400285a508860c0c41688351d22482c3ca89351bee00fc2559285265e390443a8ec0926b015c49a45a582323a3a21fc03302321694a18843e8d731dec8d68e14887f05f430a8033006e1e74440842b062200143a387450e86073c21f8eb9097a32c44d389a5088232bc3478607105a1b5c31987d51d8e21e4916864f1d023b2c38e9260887f05f43ce8881000a10fc25e86db195d10fe31b817d0c2a00cc01b879d110210ac18880050e8e1d143a181cf1f4610fc70786d5098607a475e8cb1134e2694416868f0c0e21e432787111d8110fe30a86370cde22148dc877b03d2383a0bec79d11021d1c3a1817d2d163aea0bec03302321e7444083110b4a154c317830302fa0014188843f0afa15ec6508ca50a32329a21fc3030c5e113c00287470b4e1d142d083bf078610fc387871513561c5c647834d245a141221fc62f0e8e1d0c21f82890d7110fe762933d20ed05f63a387430c6e4c8436c86b11da63a54767876d0e6a15ec802907680671e744408311000a38cc0be8033097e32844d3843f0afa161441691b9195632b43ea88850e2a382c7158e050c6e214c2928ad89c571d1c3a28743039e189430386490d6241da705c3111c2a3a34702cecb1c721ca4af78e8082fb38cc0028e0525da1e74440844f062238b47568e0b097a328421e84ad0b1246e44428e1502fa384270ac6370db64c62705c0051c1638f4180862b26820a1c7094e0b800a4bb470a8e2d1d6a515c7158e0a9d6b3a5439b8ec49c2b001476894571c293ab630786191d9138b60248e8d0c4a00147d18e2c9d1b189418880050e8e1d143a181cf097a32844d3857d0b0a181c65586490e2a1db476e4e338f3a395a0bec28702f907a601981e89c5b0014a2a8e129c571cdc7084e058f3a38ac7028881062200142d285530c5e38cc7468e2c9c0b001425e84bf1c5e515c7024e33994215f4655933d0e2a38ca746c7470e8618dc7468e0510a61b6c3588e2e9d1b00147d14de98c6e48d26f3c057005224d60c4808c8f3b190c73546578452087c725800525da18bc18887470e8a073c7468e011bce1e7432b8e391bd2181c2be857f030a24d2747c5a50aa53a3625382369cff1d1c15795849cfb067c0514e3f84423a2a71ec049248d32563218ecd0e623b6a41bc21d106d324e65386c718e92fbe3218eb686230c4423280050cf522663238676910300142d384e328ae1382188ce5911320c4472a84711bd51f6e3a1876c86ff487c6fb84711d550c4644c8465000a00fc75a83112c660dfc75680a300d2019c71f87db1cfd0dfe00283111f5200fcb198eb500ce01a41bf84691cb10dfe23283bf07863a8c73e8e3d253a0dfc746480fa152475a188c465000a028c75a80650b42006444c87470b4e1d140e78311101e3ab431290a50c0d203e75a8067113238fc0348e7f000a1f6e1df83c306fe067c747437f86ae087c18e834b0cce324a188ceb503020b7c1df80650b42019c0e28069000a1d0c1e1888108d248541ab834b0fb60dfc1dc83c3062238f23edc3b9078639f4188c19d06210dfe18e821f1f0e32545f787db0e6a0ffc407949d06fe234c1e794b6a42b0ee41e1819f033a0c447464881910239628e5c5a10b4e143a440ceb500ca226423285a70b42189444050a58c8e143a75ac03f08ca001404f4e099d5a3a8c2338eb89133119400288991e4e382244cc8991d3a119475a8ea323ae4294854c0050b4e516caed84e4a14b3ad474e874328d63b3275ac89908f21d0c6ab8eb50e6a1cc4b2083031d7e51ac76d4eb58b4210cc0e787470b4e18c437487431d8251ac76e4d578e8a3a9c6ab8ea89d4f1cd43988e8d06063a9a759c67f0daa1a9a704c1cf113237cc31885a108661d1c2d386e91c023a746fc854b0e6237fa44cc1cf0e8a1d1c2198eb50c0e194431985a10b4e1ba47438ea108e611dc307842908ca3acc6fb8def1c0237f42788de50532016c0e48e090e5e37ec33f86cd1126226495f87df0dca07f46ff821f060637c275acea108e611dc23280050c5e013c6fb8ebf007e01ac050819f0e6e3a42027c62f0c56183c21484f11d6a013c03a807700d637a46f78dfb1bfe379431c84ef1bfa19fc14c8ed91ddb38a47004ed983921b9419285e91dab1f7c1004eb58bd6118c3178eb31bfe15ac3988e009d6700147934ea19cb23a760e78625004d3a6e969942b24c51ece02981870f653a6673187371c993a26016877a9d0f1d1c3a28433295d001611980049c8b15bc71c4e438f2238ee8dc87d29c731d1432b87249c630c0c7438e290e623a22714c7451aad38963a295a2800b091c0024e17860637fa6abc6550ad61c923e9c60f0fa5231e23b8ea08fa711dc95a43038e8a) (ReplayFast.packedGroup 6 0xdbc37e83cf23524e1c46283a722d51a3e397870915360f4c34747099216291c9f58dff0b92250c38485c51bfd242e39783cb0d1d1cbe485872f193a291a397c90b01321a3c3978a95139a261c6ff85b107d21d0c16f80110be207cc2ff85f9003e109420f89ad057a27bc13586d307fa1b1c991825d078e3974ab488ca930f273416f8a950bfe17c4301870d0d662a6c34d86fd20e91cbe3478dc70e5e59ec523472f921629c46ff8a950b92261caa4872e94e31a3c16f85ff0be2180c3868a9b0dfa453c3588a7120e9371e485868f086a10c440f882122ae22ec64e8a471c2a2a6c37e92030d1a371c5384e15952a37fc2d893230e5d32762068e0a935b180c2f885f90bfe539c4d6867503b23272709d179284d38461f4870c9c1f0fa40d84e0d8cda3c0a705c775013138161e7939a9bff1d0c8c24dfd85aa0e046fcc4010695269e219905f134e11a48394df58a4a23fa6f2c3fd1f2d378eaab95ca9b8f03442734d578a3647b265cc51b0ba532be36995de995b4f8446f4a5794ae297c2ff85f1086a10dc53286b10d323b4c2d449f5931e037c4fa4c95880a4c32538c5ff0bf217c430194e714e21a6454d47bf8b6e0fdc3df4a9f953e149448a49358bfe17e42198435086e17042d4893527d92fbe2e0943e94ff1c5483b4a15a2e247e24d3c465110126962198431134a4124236904c934b119c2399058910317e42f8867290a711dcabb466b8cd6020c37081050d7a0354a14482f87f6583a407c62f1cae41ac3cec5db23091cbe15d89ee8e1329fc78f89868d1f4d8c50a462f8bba176430ace6b2309169697a8cea866712a433d432d86660cb2295c0f7010d14a602880fb08f2022a229c05308a51306308866e88a700ac0c382230119110e385937a887f0f5434d85ad0ea10c461ed94a086074db4b3e424f8c4e1d4c92f41e98c2a07a2050c467105e56d2027c6832ce21ac2019c0331972199c65240338cd219b46e340058f3a00cc0028743101e16143b68ec2800b0014019945b1cb600cc288880f0b0a00cc288804f101e1d0c250876d1c05013e28880332c9200143a1804f093e028432995db215216143b68303049e38fc76643038db63b32127ccaf09823862050c033009e122428893ec809f14444078033800a013c28887090066426403b8852806702843848e9d0066013c188824f1d463a040168615097a01542208831106a20643ca83030116087474987430a52172c76684250ee50c0e3848e9d0066013c288888101f603f470e84531c21093e1278d570e11093e02780a10db61c2401983111d1246e44429383049e08a47188e7a849f028402786db097a14444408005195d02863848e9d086600cc027851111020c4400287470e8a073c05085a51d4a3b1401684bf1c2601141278ecf0ca2181c3178ed106063a0c110805508a60a1c70f81eb01f6022c3c891b9269e1cdc71783011d290c0e2d28709049e3b3c00280772521093e2d2804f0e12093c741800521321af4288872e849f169402780a11d4a12fc70987091d3a3b14019802d0a2222041888221215e114c70f40a1809e144444080a108863a92050c7091d3a013c28888810a5600cc016804f23fe20b43ea85a501421c24019824f1d0618e402a81ff06321c5c7129076849f1c240e78e870c5e1a3a050c7090066013c28888810452110c74a83030d1d00ce05080331d3a37d4127826d1d3e1894027851111020c4400287470b4e16840e784431f463abc7068615097a07a4418888d087e1b5c4d28eb0887f1d1c3a283311d62191c53a8606814300cc72a804f0a22220421f8bef0142110c6fd45a5809e14444d340a18066073c2d2803f009e14444408311000a0efc1e184952602028464a928525a612fc71b8d7f1c960c947334c95800a396ca2b8e0697df10fc0278511110214ae2218ec4887f10fc72c8e51007e00141df83c30a5602849694853a5221cbe15694ca814301ac24a930101424a140cf834e8a57013c25e8e4b009e14444408311000a14ac10f8495194114ae035803f000a1254050819f1c9910fe21f84330e8e1d140e78df91bfa1944303862f1bfe1cc4776443f809e0c44002867f0dae10fc6fc8df30c1618d425e872f1bc6214c981882d1062223440c86a50a5637945f78def055a42625f7cdf30852072410f88791be21bd470b452b8dae14aa397c04f0d7a14444408453299510fe00284951e4d013e21f804f00662fba027c04f1d41195e3a1945e809f013c32b843e8dd3019ca2c46578e1213bc72f463384420154913404f887e1cbc38486e90c6a18cc36a8311000a013c2478e4d0452329a027c6330c160c446f8804f110a19bc39b87350cae37fa027cdf30c66182c1888005237207a46f1804f1f451cbe397870893574b2c84c472f935638a439749ab8606197464a472f8c863b72384c0331ca91ba637484a7007e1af400285a70b42541a374c0050921013e247804e8d1f3b443988e2920ed18ce39786431da512462488f268b4b3a943158ea70e1110fe0198eab1d3a3ae421f80331d563a7475c84330e8e169c2d081cf0c5e1ba41819660887f3afc3988e291d8100ce71980050d1e4c5c7288033097a12fc3ce8881089e169c2d08443195a384a019c68f1ca21e74440803308863b1430a83111cfe3a042d2845313563842019c79d1102)) (q (ReplayFast.packedGroup 6 0x85ca19430b9cb2195c33d823f06161e74aaf8e631cce1ccc726497994ba1a6c530496186c658624aac00512aa39bc73b82eb1c45255690e82e905da389a122c069048a4b724a7c34b2169252616992290cb524ee61d869b187924ce02a944a8c9f193c72f46578cae39aa463c8c708f211cc6f948c7918e37da493d64d1c11246e0028e488fb31f643374915a6324a94442490f8c8a018ca1a430b8e8a0efc1e1834d06961924185479d800a1d141dc874307861e74b15490b8cb253ca47ac03d00ce064c04e48e98bd61c92462c3bf07861c3c1a69208822304448c383b30359203e1b68a7a8d1f151c8fe466ba3be457468346038a4a47b22f8c45d2235137605492ce886f076413c4435886a2db41b78b68886b0dd41bd8c7e8863003493d4023838e187401c93ac803f0f2c9d04011a6c600442f8860308323844335401180221a3c40780110d1e008c26e4019903e509a008c011086a00640088435003e23a44998369143e0b541ab84312bca294a218c749118900662188437130d004600f88e911ea293429285d510da22ec43591571266172c00c80110eea16d499193a313be287c4858a530b5a10fc8d489bd14020ae419d809b2aa22682485c86f0f0e007c6ff94070b8a1bccb3c8a3e91ff1494a0b48e9ab1e23a44a7837b153e505a474c5cb003e237e3ba86fa8c5f1dd4a3b46158a4a17522fcc3cb06da104a26ec51117dd10d621a801f06f60dd45004435803e24cc1b7892681eb088c694401f8c5e1a3c00f85f911fe16ac21a80f5121e13742da85d310d6455c99182bb11d1066e0cd95888bf3453c26e44358bf2007c46f890f09ba18bc3478435086203446e384e70a221abc1ff89150b5a0aecb0888e88bf3007c46f862f0d1e007c47f85ab14ea243c26e82bb11d20fecb08443387fe5054a4141b790d6175207ac62f0d1e008c219851125ea29d200fd3eb09ba18bc34781b70b5617e400f85c501ea371c2ffc52d0b1903d64bc893b1e3e29aa00fc4dd004610cc00c8435003e143c15d80f48bf318bc34784dd229e172448541b7836e18bc2e48dff0eda18520dbc4dd057618bc34780230bfe17e42f88433086a180c675850f0a1216c42e285111236523c435915b22ae25240db80df1e3e27aa0dbc1b713012526317868f131e2582491c40112a9246e4a4891b2a92248a54dc38123c12a1e2da932294cb149452fc3fd2c21295e81b907d05323e7a4fac5b5197125561c090be89bb13744aa49a787fe520a279c07f290913764fa83db09e646bc26e875d0c5e269c347411382260f1a4fac4f3235e13741ed81ad0a9e1d7c52b49c19ede4074139905a934f269c4e0498f87fa4c8c4c789f52819291e1fe9240934b47048d448f98b6a4de2440c7272a9913ce440858909e5169616a8381249513ce4aa8881004617fc2fc85f10866180c27982bd0b4a1422440c9a512aa299405d84bb0c5e1a3c2ff85f1086a10c427086b307ba220447c8a4714be18bc3478023086610c4780904b20ae4194830802d287620b4a699412934b22044d24a65886a10c42714a5f8032256a52bc62f0ed92706288852d1382299452f85b52c15256e96a81ac92ab46bc008801f01a524d623684791e5918be317893490eb46649de479d8a9e0c32335c431086e358a283c3f12bd1140e1f7841489e717e42f88433003200442188954804713cc3358dc70f3a17e42ff86d309e63274011898f0d7a10cc21a85030a0e1704aac868e8f3b17fc2fc84f3086a10cc3ce85030a0e170434780230b8a2a1c3698c9d131e0ffc35e8a4727c223443e38a9a8a0719ac27985ff0be210d4218850309c237fc359479d89e6371c33540238bf217fc36984f3086610d443a80230cd617e42ff86d309e6327435e879d0d1d2416ac185d48f3b14942da9559086210d427180bb09c21a346e3879d12b622743f6937111b30ea41cf827a8f3b10d4218966909c1008e2fc85ff0da613cc35e8c9d0046237c9f088d1109e1e742c3868e8f3b17542c48a468047327446f88d927c223443e380231bfe171478f89048047237c21984350046171428380d52891008e46c88df0bf2008c00c86030e4a24140bb8715028e4054723879d0ed919ae2fc85ff0da613cc21984350cd621d62e088748cd719ac279876d0d1e29d4835499587fe3e5a4b9ced5107d255633a94d48cd717e42ff86d30cd6170434784f3003e29d41f494db20d60aec3ba466b8bf217fc36984f3086610d443a44f389e619ac298852f1bfe177452b91850bf217c433984330862593c72c466b9bea17e42ff86d3237a1a3c27985110d7a19ac2ea8dff05762652335c5110a5a46f434785d510d621c48ab87a70f1232b44b991bd086610d497b898f0cd60af44aa4973886610d497b89729beb13cc3ba8614921746143a1890a932b21ac436915711764f844ca4dc7886a10c406884e2993b10cc21a85c901e6141a54dd4830b12252253aca9b121e146c53a49f593ea243a54dc5191be92a561e793d894f7537c8ae9426934b269421984312096415c234906094e316b41e7960c934f10c44d39054930326044f585b707f651d2523ca47121e148452f4a478a4a147c47c49efab761464adb49cd88e23cba4d6c84d10e1261e09d8552899f133c2094943a6ca21b2485c5ad0b5629ea462c5f10c061cbe9b1870c8e13) (ReplayFast.packedGroup 6 0x29c65918e011af638746cb8d1f1b3629c46c6851b07e638746cb85ad1c0235ec1e7949e94e338746cb8d1f1b3616b47008d7b14e230ec2e48ce309620fcc341868d25f652ec288824123de16a429c8d9294e3338c5388df49a3f338c8d54a719c0235ec1f88e1d1b2e338c1e785ad14e21a0c71485110d1a4bec6c6428f8e160a3ca8e4ce39bda30ec68f8b231c4e363470e8d970a3616ac7008d7b07de355c2da947119c5389e1498e01229e0b126f6c0bb1c4e2c8c7008d7b19c60f3470e8d970b6e0fc420a8827109e37b46c68e2d8a3651ca6f6ce1d1b2e38046bd8ded2b1e366a6f6ce1d1b2e37b46c28e2b8a421752714c51b0b565832713ce1d1b2e453c6c685ab1646146c2db8e011af60fc42e9886b10e221dc8ad87a7105206e4b068107082e0f2c0c38d4f22ee2eea710c40b1bdd38767008d7b0af6364c9b1953b1a9d38069f58b231c3a30ec5dd8e271b2e38846c98e011c47051c1ff827c9c43387461d8bbb1c4e365c7118bbb1c4e365c1ed81ad0232175443787b926c6353c1ba81910afa3882713cbbb1c3a30ec78f857b1b25388e28d8e231b193896a0881049c4712c41ff85b70a2214846c28e230376520c06a8d930b8a115c35d4e238b6e456c3e3886b11a24f8435e95671c021742710c0811b09387e2e0852f0bbd38561ed81af1c2a06b270ec40507b628bc70cc5c91c2f070cab889329c2b57dc65c93da9bff16dca6b4683879e4e5420a45458d561d0c2e4850d0a7612c428586bb1bfe1a0c2a2875e9c130fa48ca4dff8962142c35d868309c137b625883e90d561d0c517852d088e112427086a91bda1724286853b0a7a38226f6c74328da364c2d98c3b0b122eec6ff8dec9c2312c429691f7088e143429d853d0c0e00944ad845924924a2c323961e9c13181c4de8459251537b66bd8147279a4d8c08c8d4f06da37b2700c5ab1b1a16b46cd8dff9b260fa43a18f1f187637de20296929beb46ac6cd40eb87e617e205cc263018e03ac05c4df38aae120a3dec1910f7a104a6abcd571b361034acd4d5787e60f3c2d78df31b2e16d46ab4df38cd630ec2e4874907ca10348a681ad0176032c0638df30ede177a6f9c5311b0a14445178def080a35ec6f98bbb023e056a6f9c081274a1e2e3c581069be30af4ac94def8b86496c00881c09a3f46f468f4ded87e2578c0dc4dc786f60f3c53d4da987e64dfa19cc3392999358e015821900aa51440ff4d298132241a65cc0ad00860042656c1c3193b0ecc0d74c7f8e1657b4a8e4c7d8b860fa40d681af2846496c0e080ad002126860c189a0987b18744d092291ce11a0e34186510c0d2fbe8348f9f01f63c225d2c5bd16dd112622480cd09c52dbe1ff915b22ae51243b38b6981aa1af4a4b46538ca60abc196820c802300448b2436b80220daa54fc011276129d6008935e94d700449c04a5d802245b2529c011234529360088da8824b0044092416d802205b20adc01102b528fe0089580943f0044afc49eb802254824efc01125d126f6008925892b700449db49558022503a070c01101c1253e00894ee92670044a50492780224e4a463c01128411c16008870482670044099470380221c0a303c0110c0d00960088024918b11d4ada479d8c720154111802b0f3a07fc4628369011923163088f890f211e7602a8611044600ac3eb87dd23aa1e4c0f283750119195e146872c8c9f015499289328c871db404c44918962475a228c0fb24450dfe0248fce861708cc7d5430384921242120ce6b0cae0c2c12083030c86261c32e80050b4e0ee42d083bf07860dfc228857729e615b41a686510a1647cc12c88c70a9a0c342a5895518fa1e7464284790e3e3b02228c37f077e0f0c1a58e2508a2152c3278ec108e63aa2327c64f08e6597a327c54b2cb911461bf83bf07860d2c712963e86ff0f0c1bf865d124e152c02083bf25ae0d2cb1f87db0af61ca21a7c5ad0b6a4dfc2e8839f27110c0e120830b0cba195c7358005060609643ed8987000a177472b8e4b1c92393430887351cce4c0472a939f0c9e1142181c3030cae0c2c12089870b420efc1e18e4b1c9a070c1a78bf311a20ffc2de87c7037204f44a7434f8cae0c2c1208987060616841df8e4b1c9a070c462949d17e50c0e32b830b0482261c32e80050e860d3c12c8ca9060632942d685b50ba221ac8ab8e4b1bd6392472680550c2223149bf950d0ec20e7c91386d50d710c0e32b830b0482261c32e8005069e096406a83bf1c9637ac72688c526d2399c5f9830316de1cdc0c48e630a9e388235cc5ad29c50d3e03283b912b50c460088310848326f432b83bf0786090432b89eb13be39ac185834f12aa1ae4722963e8d7300141e183b9061a068471b8ba51bd6060c710434f800a0f0c1dc830d069e19743a287430c861c342a5862724da001472a8e491bd6394472b8e5b00561ae2500c069047a4b724f5c6570616153c74c49df937a39ac32b830b069e277c321837e93bf0efc1e1824180d208f41208199014526f67358657069e0abc15691ca869f0f0c931856b077e1964a79834f23763a6c3a182bd0edd0906120834f041526064c08e48934300ac029808c930f00144d089871cdd26860028225043e39b244bc639112d263e206876e930f089410d8e7a930339341748e628f3b38040028ded1be20efc1e18def069a))) (q (q (ReplayFast.packedGroup 6 0x4740ea834d0be618143d687430e5d1eb62f9800f03a6005c0ea801d14a60f1c1f4925e8583398c71387ad003a003c08e801700323ddc53a8e631c4e410c160891f080e5a1c7ce892506de49444b5492592c6037c4ea491f85820074007801714ea398c71381cf204a410c0e881d303aa0d2c1e3813d034e3f2417389b513fa28644b183f12bd2458445ec81f0f9f163c98d42c1803a003c00b8a751cc6389c0e79025208607440e981d5081205741e381a71f920b9c4fe837b1249047610985f30c0a0e0c3e7870d023a0c6400c838707160b04162891f0526074481a86010be6094c12882b520de3c1c359907b0c7222f49479074923f003c00e829303a240d406982151f3a016c12881f91e0e1f5c8dc80fb20ce094c26d906f0fa641423e7c213070e1d0c3d6c3e9071338bc8c9433d8eea1d7208ec00f003a0c6400c821307060e1c1c582c101a618042fd86f3023a1d0c1f494072326102420387752d0e1b4ca4b411d84260e0c1c58389001e007418c8019070e0b040698357042a247419e89fd1432105c41188270f72213c08e81192a6e247c502411d801e005c0e7891f140a0204aba809d1dee3b9c01a929702161f3c3d6811c923f15f45068585142216b42af433d87060e2c1c486f3070e0d5c10a81cf06320f4437e8a4f123e094c49b894b2326069c4ba926b1f7640840c187311fe20cf48134975897607440ee82ed1dce3ef47e28055010218e453081ff088e1f5ca328fc0929737ac04083c114c215f454549378812101c4c8965313ed247e1c5801711510b068d582c0923b26d437e89d0858317cc302870d1eee0e2448e82c100fa094476f491d83a23da40e78f67042a0bb47b0825304a23dcc76f863900aa02040ff87d70a9a3f4c7b64389924a1bf44a542c183a23da40e78f67042a094c1288f731dbe184431c80552981084e00c81d303aa247c49b8e070426267c20083c707ba0f5c1c442138032084c49b8f6b123e103416084071c0e003c0e98017003a294c4cd836d27fe247249bc91f042617ec2f981d1001e074c00b860503aa073c00e89371c9a406471382c1080e03841a68a53034e0fa44cd8fbf05da497c821493784260b242fd85f303a2003c0ea81cf08020f6c9a9834b23261ba47248e4b048237ac232879d0cea396248fc21303a2003c0ea81cf059210041ed93530696464c37495571c990e264cd89b10be6181438686fd1eed084e16485f303a2003c0e980170c0a07540e7840107b60e241c083c701361d0c7248e4b1bd61c3410c8e6313361bf44d84019926e006471883db0581006649b821303665a1c00c891f0176003c00b89791f2a3d7c07b80df1df625d4700809c92f324dc1c382c492eb030c29689e2842702ec64e80190186247c05d86010be6073c4ba941b0b9245cc10983871c9a421c8c983dd0d65084e05d91ab0032030c05d8213096218042f981ab035e0ee42a386b309cd25d60e88975235646bc4c881af12d60ee49ff946d197625f438793fa926f0064061891f1bea02ec2fd81d10c0a101c8de8937057a25e44ba81af07724ffca368725197525e68d589c114ee28dc4bc93a4938327040d783b903aa33ec1c5892f28da3c7c51d49c1879a0fc42078979903e101c4bc4937817607440e98951235e0ffc4cf94950eab596c40f4213926e299ca4c8a3683f73c4420b4019923e37d44cb81fb07060e1c4da89b90796084c3aa91bd12ae00644bcc1d103a6596a3aac91f1bea265c0fd838713720e0c4da83cb13660fbc207881f22b61d54a0d953b13891d564d98d0712ad084e204840712ae26cc06f959083f7247c0fd89b3042610244ab968701be3e52109c1fb123e39348c982c50846411a0fdc1cf123e406401881d1205639346fa89970c0217ec2f9860503aa0c641498407293603841a681fb0fae47540f192072082186c82187550d6507ee93081fb03f240ec31c82130aee40fc24b8efa849f07540e8834d03a6073cb1483c7049e260248fc97906ae02ec0e881d5123e05744ab89c1069a100420389b9136619ac8d589d0938325e41ab891f0bf61814392870f03a207540ae895702ca495cae489b2923f25e448f80bb13820dd44da83d7035d270648f837b137125e61ab8df503a2075418c94011c660d341a58e3d039e02fc05d800f03a6005c0ea8e37078e0fa4504809d0aee270471f82731dee390404089789c83251c34d894a9c7f0d5c2fd81d1039e408c8198f0524c21f5c8ea91f920ea48ac98a906d08e2268a504c1d31c6e07541e380c3017652ec49b83e107b628241b68a369c7b38cc30085f31c6e1acc71cc3e9232538de30085f3039e1d0c72486b304e6396a719c3b31c6302ec0d74e2f880e0b12700c1d103aa06ac0d7819307660d2a6fac0bb03a2003c00b81cf042a38046fa95569c4f10041ed91929c03380405d86010be6073c713901904e646ac35990409c4f02ec9ff95392b9a38ba700c215001e005c7008e270136247c03f8deb1c6254e47174e31880210848c94e2f842a0e72713c3890591380610a80bb03a2003c00b81cf2b9637d69ff809a9bdb0b34b424d9b840647826c6c71716412bd6b138aed15e61a6457a4d578b6e58b2089c5c508ae4a2a059c4050b8655c4afb93db0e860f74994876b084e02cc0894d1fa88a06e2671c3f129f6535a259c2690965) (ReplayFast.packedGroup 6 0x181444089630e4a4214010871513cd008630285fb0e4a42140e89039002e0084205840702fe3fec19287151451220649785fb0c0a22046ab4963879e25ac2bd89630b5a34a24b1c57b07d60efcac6946d081624bc35e86010bf617cc358896329e20ae433a496b877e15eca3689ed13c616d4b16492f925e41fc20f896787121dba4a3c6010bf648ea497c6010bf648ca494c2150c0217ec36985f303a218140e787270cea24a438b90c121c2086c8a1492993ae1b1c8a0490793322674363892891f718042fd86c72a950e260ba890d0e8618042fd8605049e23ec713840311da239436986c70712241c3b589298e4e45221c4c1750712236c12785bd080623943a18e2711da2a1c46887c70bae47d446a48fb82ea23c448688fb11b6093c1f4892908322352494c37b288223b420388e5122f45bc9f148fb82ea23c48d583e9049e243430085fb0c0a102c20488e511da1b4c363872706ca1c5c87a95032b2e10641cb47bf8eea4efa158d14f11f505d68d580bb049e251c0ba82b114861efc204840712d6276c00c914f122e28da3dfc175128e0ac4521824f07d24d8c4fe87bf11961f04494840b13b62a1c52449299436290c4b585b723ea106449747bf9096200c0ba89470562093c4b78a370f7e29d49df47bf82ea251c1588a430b5629242928967143646ac05d824f07d607443468753099624a42cb896b294e1efc81c886b064a4d9a4b7c9470562259c3798a1b059a4f3408c914f13720f441af82f292cf25f4a034929949214942058928856305d415889471c151ad68c6903685630ac44be91e48563259c1f48743003a529400c82b112ae26dc0a7946d13890ac600c8967049e0fac1f489472bd2207c8ad897d0d6a2ee415882b30a4a29844b7898a92fb251c0ba877492df52d45174967849e251c0ba840b220a2ee24a3c175049e259c201894713e614941ee841f0d6b18042f993bf23ca534435a49478712093c2019687128e18042fd84030da6262c363841f20fd259e20f8d28928f037c20f8fa09253276c47c8a48922f146c50846038796180a1efc9fb082d05760ae898a82eb0f7c12785d714ce101c20581751c3a251ca20898a82eb102c0108017080e05d430285fb0e4e24a41f58417103e455c48b896f12fa1604511871712cd288e20b88251086207c8ab915b27c25644a9986bd01aa288c88d85230cce02044e0c44f090525f64be8f1f288228a24b7c407081624a420b881f22ae245c010801702ea18142fd872707d617cc007949d0ec625f435e82b12236115c339809d12de199c0408f4e922f245c4e0949c94cf17dc1ef840d2a020b121efc3e9083237d43b5824f0c0217ec302892f14ce10242058a1b0e4e1b4c6ab871706d243d41cb83df0589299e49783eb12d651045338407143537d61f484191c02093c6fa840b177137d6700892f049e25ac6fa8bb91c030fa412786010bf600741c4840323ca5a1c3699497294937e62a793529103101c4408a1a9beb101ca208a1a9bd7030ca024d9ba2a6562a6abca490d8e276a65dc5b926f10e263a18388993b17748324a838a4a584253ac41f0ee9299e4ed88f1149245644b54a618a4a29842e28a8294c3144419b8a3b8a3614945394a119bfe037c8c54a0da29e1ac2504c1d103a6075481c8e4b2625281638086f90bd124a61bd8365125127ee1b7836513f527560e981d51cbe0f1a4e4c3831b35270e38a93fa92fb4e2c4be49c18e2e24a2109c1d1039e084a4dac3cf06de384c8d4499fa366157a48fc91f136d25e61f08978933716dc4c0c5ad0ba125e60ea81cf2b3925d62d6916092c726e44ab89d11392273c4e183cf1aad252e2a092c0926f1c5c51849258ece1b5c2e9491f94621a6c51747ad88e642423d1ca170dfa2a7233bc9110dfa23aa1c4c40507ba464a176c1d1002e00840ea81772ba605ea160c5fb0be607440078017039e027c33b8213a02e3be481882192041069e4e793bd14e5057648680df13e504760e881d51bf103868bc85f88033003c00b801d023a0b043798a7503a204740ea82ed0696069c0708079042600644da8389283605743d6891f01fe1e8c3f689b513aa097450b88b514321d0c8c983dd0589247e109811d034e0bb400c80e100f226d48de83888f5b005c01080d525010e260ea896319f6258c0ea89d5124a09741fd80ff2bce1e82176c1a701c201e416086f3023a00640e78409080e0eec4b1892513aa571468341a785da15f40e78019023a0b041c480e10426069c176424f8e8638e20d3c01d001e034c29686010be612849dd81a7279a1aca0d3c01d001e034c29684a127760b7c0d387ad266e10248de824f05891eb62fd81d10c0a1c941a843899ece0ba47b542ed81c2003c96b80e1001e005c04e811d058207440ea834b05be175c200891d0dfa0f4449b8a4e81c3073c10981d1023a096416082150032005c18c80e11ece3da47b58edf0c360ba401581e50f961f5493088371ede47ac7bc40e18426047416086f30c0217cc0078017003a29d43d683890d6624740708a1714321a6c72d90791c4e4842070c1cf07121bcc07082c51302389a070c6fd0bf617cc30281d5039e101c15e8a4f06de393480c80e105da069c7df43898e860fa471383888f5b073c0e882590bf617cc339472f8e66411a160c2c1080238ba160c2c103a2)) (q (ReplayFast.packedGroup 6 0x9440f141f1805e41c410d81f500aa11c423c905d20d213bc1fa87cb0faa07c40fe42e7a52e09c62a59080848f399c2439077048e09b41398f791162136c2f5961d09a64a8c2314247805e41c410d8fcb006a07d443287cb0faa07f427781f189e2295a0c9c02f20e2399c123819308ca15040f18f0908e211e482e849109da41a20f1c4651cf9064e0179071032608840f14193809a18c412381ef03e2110c20d945520ee3e8c7bc92cd210200bc8388fcb0326078e78481df89424a720c9c60d210a064c8c08793110e19bc36d90690bba10720c9c18103060e6c19a8ff8810f18e431a903720fa01dc11d929080db48dc81b402f80da188c7e58e67093e00bc0438f090f9a4cc2043cfcb00da00bc8348f9f010e4ae499a86788237425483e408781f600a4028821504a6092c11f9045204e40dc20782e7010e1e442f391d51ff2079493e85e120ba11bc228402f893e3e7c24d944f1ef2411401783331e12103c0c98215049608fc81382e70235064e24d8f790c4615a444c92b90c9a41f482e9037043a18f208dd0371f3e014424d8f790a561e443c791d50faa077c0f281e304da178483b81fd09b2295a036c11b00de40dc03681928237046c0c9d027093e064a130c5c10a19064e125867a8237046c8f390368237399c0c984f520d101b61308f09043200ac0368ff90a9a152c7e590810306042c08d4193832641c41308f09043209c4129904509ae1194237905d243214042a6856d0aaa41f47e590bb1ff1135e0c9907104e2094c82282611e1200ac02a8219081e02343c791dd0947025c82e440f831215347e54271832641c424f819320e20984784821904e2188c7338ad7134603f47bc8047015a113401284d70a7a16a42e2921920ba025c3e5854d07eb152c7e59297210109c6311846f21564172130c06504aa128a0c9c64f1ef2011c056826120ee1b6c1388f0900ca064c2328c9e83270194023821b0c7218443378885110647543ea809720ba123404f809d04a241148fd9089032509c63278f79015a098483b86db008e086c31c861101aa39947338055005611e43ce93830c6641144428883110e0a4c8ea87d50f2621940f281ff011a09b4138826f059a0fd439687ff0fce1fa426b880910424e7c6f6840f20ba04f40a48071258e106c24492a31b3d193e06a8e651a523c2402a847901fa22243274d2980ca12846944d579f064212694c041193f027c1289045191b152c644c7372101064e7e581931ff1320e278905c98fb26ac83e4a678a023e7a4d5c4ef20d11eb6277907c8deb4c4482945278fa220cc98843078c6a1b6410a8473263222148dc860f0f5a4884016902704923c2217dc2150a4e1bd4840942526ae0c1c17d90452bae20661148f088deb18d430784290dea205c0e489ab206d149e976934121020c0439b9044887b12f436c863508e6183c21e867f105a20c4448888d10321b34352852707fa16b49bf477ba68a41f4822823d044a409c01f946f20ee1284253905320d212f439b908125da406c18382fb1f96575c01b826d0ef646d45334c7780d200fc11a4c73929203d47bc8bb999723f2a29dc53b0a1922be2d686fd115e46a254fc3750dfa4d2c12f4a9b87d21d7a549c44d09a3134491246478c8e514a31ec2990c7a49fc99348bd87e257a445e958c951f0dbc26743498b720d22407c3cb101d0c2e002830a94eb16d49d5437f800a0dfa222c03708891ece11487b294cf182c759485388e6214a530c35d2b491ba601e86e8849f093c63e43bd88022a6a122c4ab04890cce12a833282fb11b40be42db877a0b6a521c005200528de0028e729453001473a4a23800a39e2172c3d105c9286e1af9360852b0a6414a49e787ea3c624edc3f5151d0e9e1d3963892d700dc995495b87de510a4a7c3e1153d097e1e8825e8de317ec4ad46a987aa519a221c005212d00061118000846b001411a43c5800a3c3a087c3f7021d0b6e1e2894e82eb276c0ba914f059105d64ed896b1c120f74355844302ea06cc3a1946d13ce111c29691fd277603243548e110b3a286c29289db12d6111c29693bb0d52110c0ba858f0baa21ac8ad915723ea51249f0949d1e3e035435e870f191e55fc381860705b61bc250dcf1f1969279e4f3844293fb14842928ca693cf06042e5858c93b7110c4b585ab13b63e9c2ea886b10ee456c4148dff18ee279c1ff83e90e86520c6558fff13f712e415d94da93cf32641f885f926c6320a4edc5ab088615f478f8caa888716ac22189db195615fc5b849db8886276c5b98cb527d62a4c2928c9b18de0fc46ef95e893b757044b549b987d2463c35780d104ca4bb4a3444438b5626e45b885ab27d632644b583e9029e3234221953b1905275e1f494d1277d26e64dc951f11a2213c2ea852516ed26e69f589b8938b14944db49b995260b224dbc5d5133b21ac4bed1572a3d25ae2d6858f279225ac5fe897d196e0ffc4ce8b79025e4fac1328c9f18e60f3420a881f22ae4eaa4cec5ad12d62ff44be8f1f196d25f69e4896f8afa0904a36496b8b5a2b842d6896b193e16b49e483f312de1054af483cb18e652c4644496f8b5a0fcc40f882722ae213c9c58cb70baa15f42908ca892d70f6c4d884051c31133e26785d085c70b8c40849638e865a4247dc29311f522060e98e6b03aa0f6c1e3417f8bf6) (q (ReplayFast.packedGroup 6 0x4a748228e9b030a0b640a980250f6200fc8ea91fb204d00be0009071005e087c94e9044805f00bc813806d012b51bc83b406d805e409c036905d04923c9a036c02920a6000483886390c1e178c0179027007e0004838802920a61b6c83482490606028c82e806d237207a47bc828722ee07aa036c06310724baa017c00120e218e40149053043600bc82e80c5110a4c6403690770db61b5463e406d80da00bc82e806b01134b747e580891cfa4112044c00120e200a4829852723f501b60009071043600bc82e806b018a01b4840862700521f5c12890451f0e3fe4842856d033253cc96b87530b1a17d401d91c70d6101b60149053000241c47fe87371f96411412892dc806f00a48298fd3107100be014905300720004838821b0c1e00bc1289045006e20e441f91d50fbe07941af9260806f0004838806325d500be031802920a6000483892eb0072086c41c883f23aa1f7c432932704da3d8a003c68920f900060008f09095619ec01780018052414c0039045000211d4a2790688003001c8228001206e01540149053006e409c10c8253289e41a44a48f7900da41f404490ab20ba4a1c050829320ee0a341614089800240dc31f82190052414c30e802d039210a430f862120ee420446284bd0dae19fc4168831106a21e444687850d4a1be40f2406d800e41140009037006e409ca27906904a600a4829809520ee19ec4628493094620b201bc007208a189412690ab20ba001c822924d1f9609343128001206e0154014905329ba513c7bc906901fa485c83e923706a620e436b91b90cf641dc842934f084a4af48404007800240dc02a802920a600b410e8037000e1f743c9883d011a061c7fc927d01e900de01b90270052414c232846b20ba192ca294007800240dc10e80550052414c0168007105a20d43ca808d030e3fe493e84a2800f001c82e8037204e000481b821d00aa00a4829802d00f201b47cf80a909de41a45f7808b01123fe42f285e708823f2c25e824b28ba41da044c007012d01b6003905d006e409c014905309e241a412594dd1ef212fc0f4885520ee51747e54007806e409c0e78001206e087402a802920a600b4439932724c23fe4149831900da20fc3ca8007011a022c7e581810092043404489bd1a39022601b9027000240dc10e805500f22fbc05484a50c8d01b6000806c806f00dc0448791018b46e406240f5a46e4172062c0290de902a681b907d14ae42e2044c001206e01540149053006e03d47e5821d005a114c7fc927d20ba000481b8fd123f2153c8404037800240dc10e80550052414c016846508d611d482e90690c9649f42788ff924560c7484091f90f961f540fc84ef14ad000611f8000800f11ac6f34001a15a001c7e5802920a602a4784906908ea046c07c90450002409c062803723ce53747cf8f7900a212fc044896b0f21046e8f38bee81f302a478482431ff2014c014905308ea03140038fcb006e02243c891b9269e420407c8f792bea4c4481340f980524c3c82940c581523c240038fcb0312060c82282431ff102a60149053000e3f2c01b8a4300d2409ca16829302363de48f38f9f01520ccc83484bf01f24d1483e8193018a09cc83b943708ca125c26e905c832712fc30e87990f2e223c418961305a641dc2329436823701a40c991e70235064e254944c82373e7c834811b20ba125c9aa411b800e3f2c326811b09564a0c840411b8052414c233934f105a482c1418087a68a41f2003c007048a3c22003d0ad20d200a48298079005a11d40438ff900a6001c813924d06fe4bb4822806f2102061c5f7861901121e448dc8441097a12fc83b82391ef1001e0438ff9215a41a408d904523ce3e7c0038d56823700a48298475030e088c61e4087810e025e93e905c810f01cc1bf90270486411432694fd012e00a482990ad20d211d4016807903a2015c6398bef01163f4c3c8400781f600a48298475055e41f404384bd2b6a1b5c00340979cce088c8138049200258cc15582f922f9021e43f9076805f095478440298a9a00a4822802f191a41c2014c02f20e200a4026c637010e4172014c02f20e23f2c7338097206e08ec0f18f09032600a4813804d0c62427c18582351f4607bc82e806f00e63de413f84711f3e3fe432980f70306046a0c9c097206e08ec0f18f09005e41c4308822703fa4a4483e81df0326122424c905d20d2015c43341df805e41c411d81e31e12089c7e581df03e21ec20c9c097206e08ec0f18f0903fa4a4483e802f20e2089c0c98f7909be41dc36a8fcb098207c444241fd805e41c41138fcb00ee01cc82e8ff908e226843c881f1a3aa0b9a0f1c0410942067c849419384e2025c81b823b005e41c47e592970f961ebc0c981df03c63c220efc465047611c482e91b725a6498c9628ff883273f2c94b87d10f26025c81b81df1e1226848c090851ff2060421292ee812f00bc8388fcb0326409c10d81f103be3c2402a81fd008e3de42a59081252e1f2c3e887930cb64b648348f9f012e320a0fec193204e07c40ef8f0903fa3de41388055005e41c410d8fcb252e1f2c3e887930cb641a424c8247094507f60c99027005e41c410d81f103be3c2402a86111f96152c84092970f9647543ea888503fa19bc1499085084a540c83b86db20d217747be41f18326409c0f883f59e12) (ReplayFast.packedGroup 6 0x107c494890680a7014c02b88f108361084212806d11c2464c030c5fb0be607447458a23043619d4766405d83a2003c8c985a11d16288c0e08219032e380a02bc38907e624349b1805680a724341c4891100ba23c4030808907e6014c34d869900dd02260ea81cf29fd015e475891100ae43742d7806f8562238a030c1d3077200741d98017001e0e2402e83e514a623ac486891111c61a6c16285f30c021acc47881d52082014c1ac836d07e223b446a82d111b50176486838900ba108c20f806111d601b4470806f05762394043c6010bf6074436986c7232601de5148e97042e3a12037c90d122218042f986b311c61a6c0ec8a37232501b64868389122218042fd85f3057a0afc47286b311c61a6c657919280c3107c211890d0712244430085fb0be6074400781d3002e007403086b311c61a6c52e8a371d2a3a0c10b88e1057a32bc4724061883e108c48686010bf6003c0e98017003a0afc15d88e50da61b1c0308e9714b9018647288e103aa073c186890d0c0217ec36386d300c207dc10b821d11da3c54374811c80c3074400781d3002e00747428a5c80bb24341c489110c0217ec2f981d10c0a01741eb8427128e1004202840311da236c67588e50d8e068c86f8fb721ee07dc14a88e107aa0afc471405d921a0e2448886010be6017447082bf0d66238c34d85f30c0a1c3433b914680bb23ac48685fb0be6085433a866906e643c202bc91111d619dc1b78e0480a745ec475404d8b5a1a0a01fd399293900de1669212805f0f3c2d6926680531c543a6938a800f0d1419f83c6800300a4829800120e2001c232846908e611dc82e90691e1200bc03683030d6900be00090710052414c00384771e1211cc834846920ba00bc1819026805f00bc822800708ca00a4829800120e211cc834846920ba028423b8f09006e06640ce8ff91f9647ec3e587d5211201b481b4037805e411400384650052414c000907108e641a4234905d014211dc784806b00da40dc96a809d1f9600348fd87cb0faa42247fc856d09e24a02017c00120e200a4829800708ee0fd2003c02920a6000483880371e1200b402b9069009a41140038791237250ec7449303097641dc7bc9085051a1adc3a98c88800f01348228001005200dc0178057095a41a48298f09005a001c838860f0a521ecc7cf8ff900a6015481b81d10cb20ab4a7e803f046641f48138635060e1b6425f866f1ef2221465c91d523f63f2a029c001005e00a401b8057095a3c24026904520a641c43d98ff90ada00b400390690a523e7c046865b030206247bc82ed17710136000802f005200dc02b84ad20d2414c784802d000e41c4026805300ba221444391b90f2650ec7449303011612ec83b8f790a3a02245f7405d806e3c24000802f0052015c2568053009a41a4829800720e24c6436c907d1c8600040178029006e015c25690531e1200b4003808b0a022fba02bc02f091e00a482980371e120004838905d00ae4bac028ce3b107100fe0288a66806f001c0149053000241c4307803720ee00fc83486db097a1f6400090710c7218d40439036807f129c0174037a8de409c01f907d268a40dc01b802f092a03d201fc02920a651bc8138007000241c43078635122a0004838806f005d001e017800120e2001c83b803f20fa0184784805d00df1b64253906880c301bc81b8215000241c47338229044e4114054902680bb001c83b806f206e00bc10a800120e200a4829806900ee409c1129045092a129c0cf905d20d222a47bc82d300ba20b47cf920b055a4bac19c80611ff101de003809480df00040379070807f0004838803f206e01be110821b1e1251bc813403f842a00048388e6700de02a49a29027044e3c22003c215005e00a4829800120e2183c00390370442086c10f8f09204e411401f819f092a129c451905d20d23e7c36d84bd02fa017441c8f7923720a1c934844506023f2a003c02f0052414c0009071000e409c1138f09268a129c83e843d20d1001e017806f042a00a4829800120e2183c003929120fa18d436a867f18ee08d478480451ef207a4261882d106220cc9058891111a0cc4352826d05f6025a037c00120e241143bd8818800f085400090710052414c7338013001201bc03480771f3e3c2482e8229208a427c062828704fe3de4329800703d1031684f81eb03de0bdc2f585ed239a0834135832c815318ac144945503da002c00482ff05ee08448e685f504d60cb410540898052414c00090710cae010c9908fca805f00bc784802920a600048388e3b0111028600090710c6a1eb2044c02f1e120004838802920a620e44498089042a08a411082270cd219848229037204e025c733909921660a4c157828505fe41f49e786cd0cfe41da029c05500a640dc8db8ff881131e440149053005e3c24016908501120604046805500a6015c81b8ff91216417204bd23520b90136000804d20e1022644287910052414c00090710c1e022433786370c6a417404b907c81131e4400090711cce197c044905d012e41f436c90690bba4b0c2c640978052414c0178f09005a000483885011f3e14a44d54089907200a4829802f246a3c22017c02f206e08dc813823d00d20222036d355047a426436782ab25a60c6432c93051f3e498c2aa806903a200048388a010ada3f2c7fc810b00b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236394808c85ef10bc21582f685f3217c9c542f78e2a4e2c2dc885e85db10a4216851d05cf1a6442293d885a708dc42d855a85a3230442684cc8583170c2ef42b38d1a2a6a158c1f50cd201fc11742af885e10ac38f856085571a34a6442998b5e1a643414297846646c4466951e852b2e9440f4285885e10ac0a3855a850701fc1b8819084e70f5c9174271864a358a137c6f30e81092e2ea94112839091e07a8552848b47146ea424390d210d20bfc4b107d21aac70487430b5214ec0bf84b30a7a028409984b52ad61184012423b995631bc34e8cb4847316bc4fa4237885a10bc40942358a5e4a22119c5910b1e1c542ac42318dc222849f0422586ca0da41af8ba28437085c048418f8b8605b40e040598cd201fc1be93850dc2063c0828231045e1d0439f867f0d86016430d8ed884331e243f187a70cd201fca0e837d270a09cc11840118b9212c408e8111077e0ee40e080110359044608885a884270f6c6fb42118b5627d2106c3e9273907f629786ba83f34d8c6af41f7804a031c0d741f1904e213c40f915707e616d42d68925009907be051952c83db170429792f283d7018c4b99236801f003c70c41e9801e32e20f1c00f0a89077e0078e2083ab003c6f741d3801e385a0e8c00f1c2900460078010839f003c18841a7801e0daa013c00f004d067e007894e832f003c5354195801e2932092c00f024905b6007816c82b7003c0ad4193801e28fa0bfc00f143d05f600789ea82bb003ca924133801e277a08ec00f1379046e00789548217003c49940fd801e231a07cc00f0e0903d60078132818b003c49340a9801e1c0a050c00f0c0d0096007802480bf017c95740978796506204ac3fd22d1023638c80008117423c04590db04323d32045c22704363c82044d1f522ba452a02ec25d2b65015e1b9926480a703ec115403f8b6a007201bc3fd0b5a2a0a010c6fd22c1007e8ab915b0b7a00fc0dc401d8a4a582a00cc7170001005e38a8000801f0e2400e8a9d0bf617cc007801700320f3c1e983d51492285c4e782bf135e45dc04d8675042500661c4801d153a014c02b8a49003206b408c801f229e29cc2d7870926c6285a00fc38900a6007400f8a9100ae292400c82c50ede39ac8c9857b0041006630085f30c0a073c1f083e5142e1e8c38686b30032273c730902520ea28bc13783df07da00da02bc3db003a014c0e880572326246c72580891c9a017410b8a2f135e0afc00c4089884a39aa02ec31903a2392c2fd86051c9a0c7c3938e6680af007402986010bf617cc0e88605083610042028403125e28bc675898b02ba27cc0d18d071f263e5414b89e6803f0e2400e80530c0217cc0e8801f1492015c1ed914f0d6600644e78a2f0b6a282402e9193083e106c20290472af2262c18e927680bb0fe448d8de11cd6396c13784251c9a0c7c18d93d480af014c51d85f307121804358801d153a16b40e981cf07b628242da85d310da21c445d87a7034e0aec14889f30176040c1fe82991fe5007e1c4801d153a16b41f991610de625e43d1401d80ae0e2400e86010bf6007c4c891bd13ee1b4c363876f20fd007e02e80570712007452783f300a607440e981d5039e55244fb82b913620b040448a31080e596c40f8417082a007c1ab9557079228641a586e9061902262de81d103a60d84a43814f03f6207c54580d522b6455cb2d85c508ae586c9d482b31f16021e09e95d480bb015c1c4801d149e014c16289d1237a264428385bd0032207c8ab89372751007602b80530712007454b808700ba0b0c2018089237a2642044c5b503a2074cb2d801910d628c4a53814f14ee25bc545405d8712015c1ec82bb00b9021e1c48057057a0f6c02e401d80ae0e2430085fb0be6074400e83db00ba0af420182bb1362464c35994db0582169c48d8e4b0a66138410d882b1cb1017630085fb13ee1b4c363892f13a9015e1c480570ede0172037c6990b5e0fcc341405d8712015c02e83e511f605fca8c405d80ae0e24162805d0526003c0e98017003a01bc34d808702fe39ac52940878be61814386891d210501be2f986010d6641e2030c66720d901764b3805787b60e2430085fb0be6015c037808923261b4c120805d0d660b0c030895d2bc2255a030c5a70b42070c0e094d903a2005c0e7852d035a559c28284e1091a122c12c83870329017602b86010bf6022436982bf00ba266436389d480bb022402b91930b4201bc15f80610482169c30085fb0da60e240e8805d130e01dc043808b0d321b5c04686c713c502362d385a10a5a141427092b91d71021e30085f303a2073c358828d0a5a138c28292b9091a3c3202ec42500b901864ae8951010e1094030408987120222045ca371d06085c74a406f871201bc044c2bb00ae014c00c91930be6180415d86b3057a39ac72d84250d36247c7268367132d01be0d9805700a60e2430085fb0be61814675806f01be386c8c9406f8c0217cc0e881d3039e2204212806f13da16b429285b70ba6582c43889b30f4e0afc4cc8de300f2041c05d8a0d052101be30085fb0be61b4ca4b86b113c61a6472d919280db16842d382410a62142a02bc6050be6180420285fb080633ac4a3841f00a60e2402b82bf0d6601b44ae89570d8e1a6c8a2406d80da52ac4d9406d81be1b1c7db40578c0a17ec2018401128e) (ReplayFast.packedGroup 6 0x242405284290856106c17d8a990e863ffc25c80f508be0dfa20dc0a52b82190a207c0a5081e506c516854d085210ac824856b0031069e2e38429085632542029621015a07040d380470ada4122207c5c7014a103c1888a44881f103405293cd0ee215fc4a0840d0302530ca0d8f81072d0dae70795ed15350bfe09d8c7f1c1d0be62e38c95080a46ac9e681e903810bde9b18a0e85a310bc21681a30b6e19020e7c5c7062104a629f8169025106a62908d990baa2104437412f839e0bdc2eb81a905f604bc9f582d10b660bfc1b588dd2b420be447742ff8b660bec214842d05fe28e428d85cd23e221b44dd884b07ca4fd426342ff8b6610bc215898103a621ac436885911763114399921a85a34fac09781a905f602944848a6f014a291417f82d10d4647244e543df86de284a168c429085a0b4473442ff814a02ec06181b107ca272a17cc5b9085e10ac17c41a9922629e409780a5153216ac2d9851b085210b417f85cf10da212c26380c313a60f940d442ff814a2a642d585b30a3610a421680bb07bd0bee05285ad0b5e29ba17bc1cf05fe103c2d982f705f6068c216842f0b5a190217dd3eb05f6294217bc2f7132605f620c8779076605f217bc40f0b5a0bda207c0a527d60bec52241bd8816046c0de43ab84060b22196c7310dc50bfe2eb81cf839e02944a082f70b5624e42d6894d065a1d0c2aa82ff042624c2196c32d12310dae217842d034619020e9c42f085a17441d5886b074a166a0e7c36b0292051c0e981cf05f604f44b68a1d07eb102492143b58b5a267c8d44389871214321d5c42f085a133c1d58640839f0f6c0d68139023204f40a383db029216cc0e7935111ba25a49b19245235e259405d83f512ee0324012840f076a1752207c42f085621ac43788590f723114141870f12a60e1ca0543f5885210b42d5851b07bf17444d684c6839f073c038842908560dfe2a6904886d7074c1b5842b085e16cc2ad91b110de17442d6837f07be264c1a98a5087bf10ac21785b30ab646c443785d5076a16cc215842f0ab646c446683c907be292a1a2c71506890f7e54391bd13b90f261f48338876b2374292898c871314f408e437f83a616cc215842f0ab646c4437947d0ba10dae215842f0b66156c43087c92c350b4e07a81aa855f1dcc04c41d38b72029421581d3130a068c0a3829705a5074e052936314260abc51681d315320da61f483618812003a157c5b907f21c7c0a482af06ba0b3440641d3814a4d8c5098353148a2984516840906da0fcc0e9914f139616e4217842b292a207c42c83b50ab50d4e1ed8339880a003a0e9c0a514de074c484431da3124ef20e9c5c9014a4d8c5098311148a52e453089cb145a0f9420481d286230f6c20281d285ef0c441d582f685f30fe438f82f8860f13a497140a58af61614052831d14b64fac9b1893f141e0dd41988a8d0dfa0c1c4d48a85057e199c54f89c6860f10a421580850cda1204183874086631dac37d431d814a0cc418e93eb26c60ce4217842b0e2a0bdc2ac83ff10b224644b288ab06ea4f9a19cd1af0b0a10a419c876b2652137c82a4339865a264a198c1d1014b15ec052842f085628f42dc87150ab22164455833112da4d8c4ff833907d60fe41278a1d14a24db437e8931068b0dd439e4339814a15ec17b8a3c866315ec0528a3d065b16e4217842b0e2a15648d8831f919a527218ec57b0b7216f40e8897e8637199c39c4311885e10ac21685b90e2a2172185c0a30cf63c0a183c81d11650b4e217842b05a50296052830707e60bdc2bd8a68860f1614120840d0607170470f84b10ede4b8c9e6430181021ef20fec4b10b824d24079949703fa1b44a63857303bf09042d440e187ca453406381ad0196077a052c0a5060e15ec18082ff01c2102418140e185f60fcc1279363151a283c2d780e12351023618c808c860f160c18085c322e60c0e394800105f61c5c515430185f625fa0adc081085210ac083847d10821e92052c5870af60bfc0528a850b0a056c2bd8301085210ac0528a5b0a2a0dec333847b2a12211a180c5870af60bfe17d893e85db0104035809c85cf1a343798a9a850b20a41b28416814b16ec14280a529bd056e17682e70976056c2eb9423279a46ac1f487432c3a006c10694db03264b8425c8ffe82b70bb48d580bb05ce093c205840928464f342c280c7023e0bfc0ad89e111ce276449080810f16452a0add1ab018e093c2049423279a16140ad42ff8a2a147447b415b8d8e047c214842b05fe2894477892b0cce0204370847f103a229208fc11f02b50bfe9b186c706ca562c46788d30f1220a4370920f0cce0f2c50342ed85da0b9c18082ff0b1e1614531851508560c0c4e983e5229a031c8e49271035a491448980f5129a064c033808100ea3bfa181d1bd13f21a74a3f430185da0b9c424885122ae1fd418089d30d3a46f44fc8deb12250c061f2914d018e06b406581df03aa27e4204958b14650bfe2c28a630a2a10a421684c5098e1a7405d914d13a50bb62c28429085a1a642d783cf27b20bb4460884d098a145447b42e78b0a10a421689710a2a0bfc173899285ff16144b88515085210ac333847b103a199c28a88a511661574370868d0d3a1b1c54d895912be1bcc3a083790572254a173c3cf0b5e0b9a176c3cf0b5e0bb217dc3f305ed)) (q (ReplayFast.packedGroup 6 0x2b2c1908b4303aa02cc595824f0812102c58f8b01168a066c99183cb11a62c44414812d22962aca0cdc3f322aa4c8a059c5c3080a0f743b5819b016507565a380ab15960c845a181d116560e9457783e5229a06b406580c703aa10241c743a581562b2c1908b4303a22cac5a385c3237a2c048ef80e510422c7c45d8409277a070c0e09571167603a40b381a705a50e3e0728b1e87070deca0b432181562b2c1c1837f071e2bbc5958b4507e60c7c59d85ab0a325844190438f86fe2cac5a280ab15960fccaf4881f22ae2a1c1904213880a1d0c2e48213041a070a1c1cb4706fe563c595437f81560d4c565435590ee20a4b3d4321a37a2c02182c0d11f590b869b18b1081570ffc2de80ab16020b845a293e311a2234c4278829060a2d1c18f8b3b294e2d0c1908b2b082a0f2c5889177291a2aca190c76b23c90c7e357918f09620344132855109cd0c160558b01168a4f8c4698829119622ec17091df16560c1458883d327b22cec06891ae860b0b845a280ab16021b1cabd93e3119622ec469882923be2cac09e88cf0ff60ffc8a78b3b27b20e8c14e917703ea2acc6fe8145163d0b860558b0107fe2bbc1708b2b2bd2207c8ab93e316890b860558b0115de09741ff81a3168a4f8c36388cb119e55ec3fd813d053a07d41828b1f05c20514588917715650c165808aef080237f4588832905960bd61a58387058507c616a838319f503961e7935b22a657f2055c5bd07fe0394588830516560f2c20a881f104220948ad91570fda200c3f1961b28921d943b3813d01aa1c3c35e81f1168e0fa41b78717163e590c8cb820715b607d41168aef0156031455942f1857226e2116c1d9045a1cc417a9607279507c6480829316222cac0f88b4307fe0f2c20a881f104222ec5d282f1167507c605285bd07fe0f2c20a881f22ae1d9c3b2863b12ea01340f886f90e0222da182c0e5063e0c1415d83db16222bbc21282bd1af2467456d430587b62c4415d830515dd0c7e0728b11168e2d1415d8aef100a0af456d4305857a2b6c37f879a85f72c7c0ebc729003103962de83ff07c203945a1917715660bec5a3874328822c7c20382d506764acc1e38aef04b6099c1828b2b291a0dec1e6881f10425644b018d1f22ae1fb406a86bd027a1d9438791970412081c0cb80f9024a1a3418a81d72c450c163b5830485f745dc55985bd07fe050c59593a5079e258440f8821163e456c8ab88bb080e0b54b0d8765027a1c3c1aa820725564ecc0d38b3b27b22d120a1c13b26a503960a18b4701ca172c43140e5857645dc55980e528822c7c15e82d52401050e5a281431656072e0f893a482870aec577843f117222ec8ad82fb163e45dca998ab281cb0e3c1c080e5156502ae5a2874301550396a208b1e8157245c58082630b7a0fc40d1826d2b22022420b8b1f103e0cec203915b22ae2c441e3961b0ece0f2c16581430d7e204405580e50f3e072a17dc7c111965274b0d870f027a248a17bc457096214b4ab242e78176046470741c58b8e03f40e242d18a5a5322123c64903a7065433a416382c6074a049c09303a746ac0d3c0c9019a00920cac6210c3e2a6a0adc5c70a7206fc0e18cad01fa0efc973412f84ba0252008c0e90021029609780a502b616b40ca81a70afe074c168891883a715fc2d685c7283624ac0e983111261074e1fc85b5085e10ac216864126fe074c72983210ada38d20d3c1950b5a16d4217842d05a2091c32085ad0ba221c4421842908560b9c0d388dd1b3215f44b842e7885215347274247832a16d4ac785ad11e617444388843085210ac6cc82fa832b16b42da81948353250c2e841958ba221b445d91a905ed056e052812f032a056c54681a912fe0c7c5348903127e25fc2da8429085612c454285252a9217544f4886b10e205fc8ad915710861674b0d944923ea52749f08d99027a0354515870f0d7a296c8cb84b50a5a111ca648207221a1d4c12341a9825e056c0528a850b6a06a44359157264646f44f441a98c2a240a0adc195014a16d40ad837f05f206a448c82ff12ca0dd4ae0897705ce146c46e42e7a79a046417341a9ab820c7c49c88fd085210ac2be81a914a90dfe0ad81cf13260dfc4b78a7886ff029418fc5ab05a1056e0ca80a50b6a056c528894d12de29e42d5831e82b7065405293cd02b657041f985b5085210b41bf83a50b561734436884b098a1a342a78a9a874b24e42ea887705fe20a42fc8a0a86ff0fcc08c874306fe24e429c82ff14160db42fc881f1046455c3dc934d031a1c3c09e85c51ffe15e425c845f01e90dfe2d5851b11ae16d418fc37b03a50b9e2d58429085e10b42e6886b10da166c401884b074a0ebc26282e705e5056e8d58195126202944798a4b017614940ad82fb8afa28d20cac12f0afe175c54640a5825e0292087c10f10120c7a052c0a514fa06541bf83df12820dd417d43df832a02949f582ff07be29121bfc0a50c86242217dd363142508de40f93a4832b08dc0ca80a5055e24220cac0a5046e2914207898507fe16f43a183e905fe284c1e58d1f284e580c09e881f0d7a456c8ab944927523ffc06a870f096e17c43ba8194846f029411b93eb128108de9a980a5081e261408c82fb1212068c2de82370f825124216842f0b361edc0c88849014a10a420d80f701f6131c53742fb814a) (ReplayFast.packedGroup 6 0x3402026c0ab07da0f3c245804d1b9e317c69f83e50b5e037c8b08021082a1bcc6b4881f104a04ec955915b0f4e02ec0da80ff028a01fc5388cb505aa4c7a026c48b079e105441088bb27b20132245c3f107de30721f6c3ed0916373c2d7802126c635a2245c3ed079e105440f882122ae22ec9ec8d3507ca063cac58d8887db0fbc1f68d1b08570f940c7404d9a6a19ac62a4037805e00dc5e1842b09162f7c0e891af26a62d748a780bb01922e1c1ff85bd0d36013445c88c122ae1fc43b382790d7a0af40f6949716e601c40ec81251751013612f804c891700dc5ef80ab005e2f0c2158bd50a3a1a642d783db235e170415d8b8729b653641ea80b122c6460c35e86670a1614c45e6442b806e2f0c01780ab173207445ae80df0b7a2f7c363848b012a2f5412e842a893f1504286449b8cce1cfa24bcba518151256a6b91f51a35124e39480191b251246334822e820b148c082448b8d32147481686df07460e7c8b3448784ba1aa21c9c08107250aae04095aa820b02043339546806f0aac082802f006e12069a9858508ff090423ec5c109624b8a185c0810a46199c08387ab0dc500de01780370b0a0c2c0558dc301020af465a80a30cf63832185c0ab06160af4051867b194601fc3348f02861702ac0408667057a0c2a230c08108c100de0558585006d111604080df088900de8d780bb006e0efc040847d0a46145c6e7447d888a037c69f8d350d32118608387ab0ab91116a248f1b02010efe6e195491a590cde8c59448806f317c62a80371839041601782ab01560cdc6d88c430a5e0efc2c28d9f0a460ffc2de8ba50f4204121dfc68d0d3654bc67441059b3e02049b88b6902090cde01782ab066e11142c28db11b4e1a64055851d1b3e02043b78f4b226e0efc05144459b6214c46cf86670bba4d8c8398d55233e5a321dfc2b90d6d0d8e2ee9054866f36c462180ab2a92349a155d1bd005e074469380ab03a236c41558ce927e2369c3b78e1e855707448a7914d1b4e02ec01bc5af2ce500be0178037055e02aa017c037077e00bc5e181cb17bd01369b18ba8805f0efc22283cf015600bc23085110a4a146c2908dcf1b8617242588449009a34fc0799349096a0cdc0b686bd14e216d41b19602809b12c41f782ab0099118622283bf08a70f3c2d69418888b02ac1df8037005e11846d88445007f00fc67444459b6214942e485b5088a35541e9962d28c2369c346845101a2099425884e70482151a222c5b5017214949a480f30816114c2d685d310da22ec13183e50d3258b43a5839f0de63fcc35e82b700e6111409283c3000a0c52230c03701560efc221c5ad0885114e8a78da6877f02ac5f08037077e36ca228c0d12979111e34e80c312b51116a75833b02f5110e6938a651b6111060eb8d90887b46bc8ca842fa48a03240b681bc885b0dd4457442ba29e2e1a207c5250a36373a1efc3d32c5908e68de8d40806f0d4c017c0ab006e0abc1ef8037081e00bc055803704720f7c20785b50b5a2f0c1ff87731b62149400e96090ba656f47f98ce901aa21ac38786bd22b6586ca9982b9027a35dc64d919700fe081c78592710135106e05283d507fe16b42e98ff310d621b48ab88bb293a53943a886e50c76184c34a887a881f16d42d68c43079e0fcc2c943df806e36cc5f080ab077f377429283828643146c1c1423981560e941df823907be02aa11cd14f064237fc335915b0472369a1dfc5ad18860f3c1f9868328321a34288851b0a42315425894c9189900de05580370c850e3e2129018860b34f462e95491bb100de18285b7015600dc1c78be117be007415d8b86871f00dc15d80ab006e0c141ed85b7083616b41ff82bd071e149400e96092b7a174c7f9840f18de0354387886b0d7a109403f915b1e1654ccab7806719be01a48cb438f857a0f6c2db84031a0232d41ea83bf0a22146c2908dcf1b8646bc1c7915b22ae586ca99944927c2527409e8d9301aa1af438794cb0a1210a485991968853455ca4e870f22b6586c09e8351040e4ce416c81a6877f16b42e988710f4e0efa20dc3db0b6e377429283ff057a32dc27980d5077e1e843d3915b22ae21c4b0d953327c25274a53813d1b2a1af43878dd1232a12d49229197040e00921dfd5cd283908e64358238860b02ac01b8c610b6a0aec1df4037815616d401b83df229e0e94214830510d6456c8ab8d072c36106ca4e8d3f1a6a04f4387962d12460f4c688403798c2307401b8c5e864316b44cd886d11764d8c1904429973220bc5ef43058b5a16d411c85d30a2214942908dcf060a370a20ecc1d14ca317a20dcd072a66346a1c7c5ad0b6a21ac45c82110ba61d446e78511071d103e1ff85ad0b6a3404637852500fe56f42e98ff30e1e21ac438915b0fc6586ca99813d19be401c1a88cd503ea0f4c1b8822f0daa58021efc5b5074a16b41df83ff07be007469f80df28190f7e66295491a010efe605801d18bd0e966308d412a9237721c7c4470d1a4eea1bfc3ff0346341c06f825d26d21c3cadf4321a352344217dc717186d06be25a8024831f06bc0d68043015b10240c780ad24b507a69e681e923550b86063811e83c7463c25886af0b5247a4a8841d58712078a055c1d50b6a2d0c1708b4701562b2c127840905f50b860ea837f1656163c9d28821117646a417041d58156))) (q (q (ReplayFast.packedGroup 6 0x4f48ab8789293a157438787170d1a2edc54d868b0a4d01f6060807d18aa16f4a20837b291a07ec6c4881f104a03548ad91570fc6586c9f0949d027a1af438791972c860ac203ec0c107e6076c2c28c4d14b201f20edc37b082e20943d388430f121474333855d01020aac26184848183102c1274019832e118401080ab003234fc0eb84170182207cacf8c5e83af0dbc1bd8d6922ee2f7a060c24f0812124a00cc0c10156118401082e1049e102400c40c188c2065c01080ab07e6075caa489e500fa175c5cc407d8b7a14741bd948d2b22207c41280db01ae456c8ab87a70f12586c3b3949d074a04fc36186bf0e2212cc250807d0182041a0ebc1db03ae175c5ae41d783b63074363897b07e6523440f91570ec646ac05d81d683b70fa4127840923561ca405d800104721c5c51381d708322eda0ebc7130e221474a46881f104220948ab884b0f4e1e2499181070556076c1d285970b1e12cc26388332569065e01085d70a56310c01084610a520fa41ff8da71b6202ac0eb8ce90d3a16f428e93710d7a030c19b80d50b822f0c1858d9f0a6257c428540f987d20b540f8812501f2065ca708e0e83af36c405c85d707ce16f41ff82631b4e14743a18bc303ae101c15c83c719360b64334807f0462521435e80d5056e081ca1180248a5746f4294c0ab0042349c2948db11b4e310c06f851d0dd60cda294c02108c2093c20481d68a4f59540544505abd2105c1bd8b868a032d745088b9889eb032c01244ed8a4a275a170cc552a9234d2095d3cd02560b848d544d78cd24e14b2b873a892f1dd44eb41d587d21d0c0ea446191be00821d5c3ab2cb5078e061869d04f5033e06781e2874b198c34b86e283b71b0434886de81cb1c5c6c9403f8b7a0392010c02127d600fc6d981db1a06008423091771ad60f446ee80ab07e657a440f8821104a162c42587a70f12371429183a5237a31845d28dd10d3a030c37184c908ee041a1d2cddd1a820e9412e86c726da52246ca446180424fac01f81db1a0636cc6ed80ab1bba0fccaf48827109e1852223cdff22b621ac2db8e2c823f17bc954403f8042161c01f4013888e0f9406281ad0026047a0ebc1d71aed00fe230840d007d118605582af2b1e00fa223c3e51a09110e0d391ae8727146c34c88f883b74724010403f83b600fa160c5232b5100fe1608daf015636c41c9914f007d0e4e6d780ab1b6214946d391bd0d32310c2db94a7003a21c46748789270a0ae464d42c180424fac05584431b5d08e638b966c80331ca400c8d8883b74fac01041cd8b6e1e346ff41b58a4a3732082c12b01965882010c021039a36cc0178be1020a06d40ed8c6107e216f45b7881f2bd2105c6818377057232da0edd1bd0209073601080ab005e06d45f081051bba46f463085bd0a5e2dbc44d81db01aa525c35e82bd196e12c433486e10dba148c0e641db8b7a2dbc3d082bd196e01fcae680fe820b00846a080ab03b6318406f8105088e2f820edc1db036a00bc29782c083b7263c08241cd8d1a53246e24105804236cc0108105074a02aa082c02f00422f8405593db01aa37746a086c7020a16146e241b5804206d46d9823918c20fc40d18be101563744544802f08c216f40448d95080e125c68183cd018657a440f882522b6455c3d387e32892586c9f0949d0726035406d80d7027a04fc35e870f1b8a465cb21853103ea32dca65807f06ee08ac0ec81db1ad612841f082d5078e1c4412d81cd1021125e0108be1015616f40448d95080e098c15c8cb700fe0ddc20b881f104a596c3f181f509223772230cc611a82037c223c37b2b2108e601080ab005e2f846e881b51b6608e46ee8461088e340a230c3e5031e36546cd914a836b00840da8be1005e02ac1d28dd1235e02ec6ee851d0576340c35b869d20c614c42308dc4836b074401740378b0a1362010c021015600bc01b81b517aa125c5cc91bd16ba08de5d28236892f06d45ea866b09ae2d720dac1b516ba24f424b84df8b7a0fc414c85af079e1a0c8b084150d3e1a4c40f915727524f8431d86e509d9125e0da866b16b906d6a5c8b8707ca063c026c1d7176d008601780370156008402684df036a0fccaf4881f092e12c42e083f32bd220943d3881f0b0a09042d48541238e02ec1558ba51899125e5d28c5e836b4e9424b881e809b00dc010804d237a06d2276c6cd112a12d20dac3f3079e02ac20a88211176207c8ab915b09da10340da93d919f2315445e944927c2527409e80d50d7a1c3c279d643059113b61e784ed297236244b08c5489db337c4b08c0a8043453c01044e78e8a478a010c03709be00bc02680ab07e6098c1e78415103e20948ad91570fc600846e78c5512c24f841bd94491b121af406a840705720adc158c2b1195500861f983cf082a208445d85af27b2008462f94411ad229c419d84e38b0a090226fd1bd0099137614a841489b312c42e1824108fa04440d681ab034e03bc92e44d78a5e10343b782c0899b12c42e1811108fa55c40d381aa809b00bc026852f006e1034052c76f24e901660528058898b02945024023814a008a260c0a50efd12fe05286f6897b02943c144b5814a2052259c0a5102d12ae05292be895302942f444a3814a21e2250c0a50f01122e052877c87db035409e933a809b00dc206802f009a0b120dacdcf2972) (ReplayFast.packedGroup 6 0x171433d903d20c23c04114853909fe16a482b84fd08e2324c832420b8b8a19ec0a994a92ae20704a0d80a3041655544fe903d20c215bc39a8000833b11040a9867b084a09042aa84450146116c0cc819d1fea3f0c20793452b4d103e830903d205e103c44b445ba8da27ba222c67b084a0f6413685cb1dc20a1c146926d13fa41848318f01203e182ca7a92070fa220cc3b687d30ebe152c8254441857e054a214c72306a1107698585510ebd085e84d8217043e553a10bd021042e40c2207d061207a087c81743a58b5a16ac5ed438fa3764fa49c7820b27ee54c21bfcbeb14be2fea1aac5a72ace0902196c5ad0b5634ea190c5250a3634e2185c00507b209fc98942fb85f641ca182c51914bd0c0e35e957c826757ac099430198b2299460d42fd8a4a23e217dc46920bd0b8e2da95c2859f172c16742e18b960904a3682cf93de5662158c3f12a3503460688264849b0f940d640d181a212c43474225844a093212bcc2523523122112c22504ad09c60b9816b0049095e1bd836f174109361128bb106ea3522102c5250a3636aa0fdc5cb11bd054e1f281530b96065c2a781ac82a715fc2e5877102a6453c86283e504da0ac49b19245035a45340fd81bf0a9e15340b9908320aa3fec30c872f0e261cc41ce9073040a093412b9039205209c478542b1a18a507c58c958f164907ee6d48b3103f62c2a155d58f15a109f63918721247108ee71285d4845b3d0c42989cd21f9032e06380ca83f71bf41a740cb819603f20fbc03d1c1d076e27f857883af0f2cb4141bf818e13d20a9c15303ae4d8c8a785cb037e16b42d5857d11be0914ab98d6483af47240a99363229e172c0df85ab229a354c5e080bb06ea548c1ce857d057236746928521088906fe1ff83e5248a49c40fb85c508be4dfc13e870f027a4a620dac06b2d01054e0a991c926c606d48a783e5035a04640df81d7064230a20ebc37b07e60f2cab083010a3615f462541bf96b62d542d5835513e906d69b1914f188216ac4fa886f0f7221b445d8b57184a0dd48d48c49279a0464a9b857d187d065e3ba940682d3027496b8065037d046e2e3840b038607040b4811a82eb1c5c4ed415382a60f940aec0ef0215054e938815a818b2a1c2929544814f00649f580a70df60082053c2cf00424f3400c876b014e03145ee8cb319fe0df49b1934103b6359a062c0ab02a600849e68019235e02ec3b580a7032e0314201811902ea05742928c5f17be32d4adc81d70f6d05d60a98019004216d405593cd235e02ec3b580a7059e065c06281fb036a4d8c9a0817517522dcc5c3820186e6076e0ec838e82eb100c05d817503af109421441758f4221ac08385d300fe05d20dac0ab02a60b3c05381fb003200849e691af01761dac0cb80c5080604641ee874329b61754057886b10da21c41e3827322ae1fb440187a70f120b2c0838201036a2f7c5d48b7317aa1a7421b41b5a83a32d4642823b293a0dd41e8832d05e5065e39484410b6a000417d80e50a4a08b42ea40c58176065c182852518be2f7c69f8cb500fe0aaa053c019057a0064010876b059e46bc05d81530e8602ac18280a7019203142008387036a075c2928d0118be35a469f83d106fd075e18281db1422075c2ff903c83b7317c60e85d51f1a2a1a0dac3870802067c139820504d64c242fe85f50e490316394800105f608e407285251421029e0558153003200843b58305059e46bc05d942307ba1d0ca6d81db014e02bc200838704e603140ae85d5036a0ac4435886d1422456c8ab884b1a7e331469a81d72826586ca4e85ab0d3a265438987112032036c09f84c90d7e008a167c02123ca0b3c0108019229e46bc0a980ab0ed6057415d8197832e0c120edc1db08810b3e15f8018856314045ee42ab9bfe037cae2422d90d621c48ad91570f4e041c11693a3176d08b68fa807f191d065e05d8197045a03440fd8a1104962e62116c5d5036a21c450887a7283a2e62100cb8700fe31ba0fdcb5d18be302c5fb85d5043221c20edc5b502ba06d4a0a8dff092a2e620ebcb9906ea34420dacc550b5610720cbccb517ee552463c415d836a103c6ec415380420f2400c40f9880a4d4ca11807c818b500c17e8a9a80fb172485e815c8033118400c80210e860c0a01ac409049d006603e802108c200640608c5f032e02ac0eb84172b22207c06a915b22ae586ca4e93e1027a1c3c07286bd232e590c103803517be0314164403583ae030462f959101aa105c40f9157293a1c3c8ad961b027a4f8435e9643196a465c104820703ea1c4c38888230f7220943f180d701b6068c1f98a810b8204fc03f822f045619b43328dc3032214c401a850b094212e425b84b301f21a046b483cb05c501f601084610032065c055807d02a6175c5ea415387d203041f982930b8214740ed85310b162d7449e81a30b7a07ec5d483cb06de59ec8af8d1f2c06207c410882501aa036c06b813d0d7a1b0c35f91570fda200c3f18789293a0e9438787110e2e12cc25584b5176e1ed43eb964302a608045b982cf045a1f9440841fb8e8607ec40f915b22ae51249f0949d01aa1af438b957f0a1614245db84b9096e116c07c41fb8a0a105c19d8365176d076e9b181db0bae2f320edc51d01820fcc33385d716ba2ea42de823107960dbcb3d86bd22be347c40f882501aa)) (q (ReplayFast.packedGroup 6 0x455c7119553057621b445d886b22ae30840b18c22801f01240078519014e16ac71181b786a62b3a007c5ab0b6a012405385d110da22ec711800f21b216d42d585d110d6455c8de9553098d003e02480a70b5616d42e8886b22ae4d74711800f158646f40db400f8092029c2d58e2307b6100400785ab057612520b1c16327b106de5918a5f15f1058e1cf938a82770f448a8938a802f1ca400b40e7aaa62ffa024c049036e039c5e083f302a62ac45c283cd082a209c427861517b1040640f95e881db147c2ea40e781ce054c02484fd02a6172c0b183f32b1e116c5a0857d0489039e0db8049165208142ea886b22ae039c9d18d7481cf054c02481b71b562ca410285d510d621c43d38ce70432326443688bb087e36b417c813b2916035407380ed02010be61f4915b036e012409d8c4129b616dc2738267080e080cb2d4101965203d470780bb020215f40408d9c836f0c0c0248bd90b6a054c5588b850a4a00745ed82f916b60dac0db4303827646f40a9813b009216d41818c5918122b2400e852518b617541c6c26f057a2fd2181c3030b961754435850506d6156a181c57d13dd05c63798170859f0f341e58ae4809304ec8de8049059e0c0c5ab85ab02a62a845a8851b28f10c0e167804902a60f6c18184f516c50c0e167804902a62d44550851b09690b3e02482e50b9601240a985ab0b6e174c435850510da22ec1b586b70a8a14f4831408f981e1a8c6334049883a0c0c1c6851b059e21b445d81530b961dd402491ab28460834a0393bf20d6134c313808e86070e3428d88710f121e9c436884b0b56172c2b583030ad604ec0a988710f4e1f8c3c4886f0f721e1c167838d0a3615ce14982bd0a6515ae09d815310e21e9c167838d0a36303c9c68569857a2fea299c05917d10e3616788710f12054c2d5813b159e2af41c685190d3a12be9c282bd15750c0e061869d0996040c36f84af060509be437878710e21e249c2866906fa1a3413742cf90d60dac2e5876d059d14162a38534859f21ac2a382ce871b2b142da8abd07e61412024d0d90b6a146c024838c8a57101c917426f84de2a6a289d1f119da0f7c667441d8b6a16ac2e8438d989247c46024355873a411c21a837124c90c4628c91f086034d2c8d442e18b6a4dd43b0427f8a32146c582408f811e1ff20cecbfb271a303a05bc445094202da09dc19d027609fc57f82e1065a073c60d80a90afa021c84581b685c304ec13f8aff064234e40a98cc3033a16d400e8d3b05f20c04054852a84ff04ec0ce82e10b8a0c4413f80c518b109fe683915b10d609fa170cb3f150e2344427827f8afa27bc2ea4171a83e4fcc61a85a5185104ee0ce85ab0a6604ec28c851b02e209b42b485c51186213c13f8311159d09fe2db85d082e304ec28d85130a2216ac0a98ae315d60ff42e281531f2e5434170941f0d7a1c3c55e8ae706aa545cab3817104fd04ee299841d02760e3406184b71a8e1a746a385ab0b961754a09886d120a035442586bd099612bc3fe44b78b5612da1c6c13b083a14cc25a8b06827710740a98533033a332466586990baa21b443888bb0f124fcc9069385197a1bcc634838d0a7204ec2be82d6883b067429981530b5616d452f85d310d621b48ab88bb0ad207342b085c70ad616ac2e988710f4e030c20e456b8b961db468493f327463364538838129f115a65a693bd15e5131e2638b068ac3319c9de8c0e8ab71db48354551894a49b22a3c457010d15165c593bd17cd14fe371853d8d321a745c6445d8d321a74608436b810e02a63a18fff0972128422e845f01520daa29dd253266514ce0a9819d07ba13d2043d15722b6171497b961b010e5272295c5b50ba621ac8ad85c525ee56f4b0d80878b46021a294c69d0186236220ec10301aa56b20b1c3cd079e33f2025c04b083905660ac816283d719140f54243881a090a139c40104e502362aa808c891b054c05342ed891a0bb2293c407139109ae1f88d1e816f02dc13542e58a32146c55b42b38de60acc17244cf8b5a0f3c2674505879a164a170d40d1f2e035417045018d3239a21b5c0f506d513f61f484f5a356536c058844489cf2f048fa8d74898f2b8c25a8afe896f47c49de86a30b2e4d0a25ac5b523e1116e1bd956c88830d949d1838fa2a60e0e1e6920e82b7508c0ad41f38e2e2ec2024c04928f2114c0f9433f97822e4c9f88bc886170d945c840498b5a16ac02441f387062e32024c38317b501160f98049008a383a0fbc03b03ed0676162815382a60aec0ce42e18d7a545a13fc5a303b506760a993eb033a15f4170419d833a110425b84b508b6172c0a984410eda09fc2be867a84ff0e3ca0d841f084a1d0c1ec926d051209fc1858273067e423480d875e896f11040ce8153096a10942be867b0146555225ad14f15be2b5456c83058b560c12259c6c71bc912863a394c4892b2b3c52f8abe8927065433944859e9640440c18fe6833b15f40ce82e088c3191422a445b8afa028a214c40109cd103e06d80d709410d06af581be867f0e3c84c8341067e103a0cec15305760672104c209085111163a18ffe881f0e3c88d90bf2522494c97f419d8afa0672105c5ef0cf906760ce82410b9651b429a419d833a11040a98425083e082c846955d0cf609042e5876d081e27bc4fe86af231e49b4a8e901a881f) (q (ReplayFast.packedGroup 6 0x2d6c05784252a9241045cb82bd16e220141b38ba70a562ed204ad4ab170901de01180730d6e018403b80950a8a22e48ab81d116c2547c05cc57b17bd025603085af00e61adc34c91af07b60744a6d80bb2c3a396c058809501720f549de88b91182455c3f893c1154e2d4c28e951f0b824bdc83192c3004102e6552936f16f5025604a93bd11821e2434c80b9154214749c282bd169d02e69de88c10fe222e48ab83d501761a64a4e82bd084a3dfc13c90411e0a1cd411191831545025634c8aa50a3a418c298956317063c1404191c280ef533cae38b8a80e70f640398bd901e62d6c20293db2bee035405c8103172e1b1c15f842516e2045ca0d8bd50b721c5404a800104b6083c8ed834300ee0f1a08bcb71172e2ed49f49540820703cc8de8b5a817301cc0798b5b057e0aec5cb93db17b21b1c05c907f09ee41ac36d881b20e503ce5588bd9057655245cb407380c201cc55b85af235e07440638b6105762e7406f8d0726d21f043e3870f117623448d495530e2e2eb45ef8bbb033e05cc491407380c21a642d782bb00e646bc0e880bb15424dbc5a940b9a0f2013c83f40738576018434c85af235e02ec039851d26de02e44608789270a0afc5b340b9acee4d8c5c740738b7a2a9c3b483d300df4d8c554406197b62f9c03786b70a7a2ae428e81d116c655245cf90630a620af45e9867b00c101be5f3806f03a22d8a037cab92a920aec5cf403f86de2e3a011c303007e2f6c5e48be5004601bc5b1818f07ca5a52037cab90a3a0fcc2de9549173e01bc5c6853d018657a49b88337103e208441286bd01aa456c8ab87ed0f4e1e24b0d949d04f2041c29f813d0e1e089cb218b7880df2ae4aa48b9f080e0ae41318b792a1e207c41291572cb61f8c3c4949d27c207d49c286d50e2a0de4053822f0b02020c5e94023977a2f245ed802316c65a5455c851d01c22e7c3639543229a031c05d87a1103e226c0838103290e075c20b86e100f203545bc8baf06ae197499d81e7033e01cc12c402395722f6c28e8bbd07e616f40378b8d0a7a030c2839371066e207c41086c30d7e036c06b915b22ae1fb4425961b293a09e4264814b0e3a008a037d549173e2ef49d7881f290e0ae45bc403f860600fc5e28bc1155a16bc34c806f01722d5c0798b81237a0cfa079c0e1229a0e645c940b997822ec417c80b911361a642ae857d177d02e68ab81f3293901be5568bc100de2d5c204818f24b60f945c080f3067d01be55695491726101c0378b81277a232445c825b075501be556954917260ae45b6806f0a3a1a6444d938480df2ab4aa48b9304c6101c8ad965b2c36081c09e80b8807f0c0c0378bd7274a207c8ab8117176a00fc5ad91bd2b162e5a08bd3a5103e455c08b8b5b283646f45ea953f172d045e9d2881f22ae15eca8f8bd4817302e407ad27101ea045c012430397b22f1c5f38be3079e0c0c5388ab729722e2c1f2831116c203848a68b9d0a06207c8ab935d014e032c0ae933a86232f9c01f8bc6860725145f38ab729722e2c1f2818f16c219ac26f42f9829e2f0c5ef85af079e524c28041cb86422bfa0b8c70f074d01462da83f90e3e01442c8937e81cf05c40fd80e682e305c4202805901cd05c607382f9001e05c40078f1f0396185456441cb801e21ac8ab8a8718362b24292838c82e33c7c62c40e7801e05c42d68dd70606474c2d69363218a039c6b2417182e2003c02480210abe21ac8ab935d06060c445388d8f039635d2188c00f0abe21dc414886b22ae0c4454383391b5a34ec6d494ad01d61c3c65885271ac90ce6007855f10da22ec188843f0396067467343119b56563c6eb430386a605c6007804902e216b491e8dd71ba2269c8ad886b0baa14948624171801e0be47118c5918b605c40e58c4082e3388c007855f10da22ec0b842f98092029a028d35d029201420b8cc5b0e2a05c41a742e38292051c6184257869a0b640bb424587de17e2108d363184908161ba8b0a8277099c29540e786da23fa007c00f081a16ac024813b001e012405585ab01cd04ee28d80190e2a0b8a073c7151b51003e9b180e70092003c00c85b50b961dd437d82450a360844289820510d621b46dc8cef22ae1fb4061869d027509165748b2f06222cc2102cccf23e2356a073d363001e172c46f8049001e0064073821110d6455c9ae886d117616ac71185b504ae4e2c1cf819d1af658b46be419d87ca0d82073c5ab0092003c00c80e701f34d8c58540e78e2a388c5628a61085a2c641b48b3080fb0ea40f140598e86508c03e93cc801f003c3a180f9040a016402480a70b56388c108886b22ae21b43f6955301ce4e2c15e839f0752084443787870f7221c43c487e30f4e21b43f6851b033a078c29940e781ce3084294938a80b30814108886b22ae21bc3c387b910e21e243f187a70a3616ac02480a72aa601240538e23057e0aec610805906fd081602480a70b56388c0078205042601242d580a71c46003c10285b50ba221c43c48acf157a146434e84af092908163a19423279a0814202807c840b16d42d58acf0a3217344359157150e0aec55f40518e3e4e9a007c3db06720814007851b0092029c2d585b50ba221b445d8e230b961adc2b0845d0eda44dc29a84a5094e123c24c913f1eae44a488980511bd108161a98049014e16ac2da85d110d6) (ReplayFast.packedGroup 6 0x84c0a980a7051e090c5d6914f0e2a14943638ba70b560b82147caa90487453c07342138486084c1624243a6c6090c9b1802f04ce333c9398d5b1ab20a2634d86b8850b039c133c5c907b6465400895ac8487039c5d3800f15520e4c5d6421f8722087a11cc5490a1908be296903c84531c549bf421f8e16547414494f6829b1c54170400f9aca003c5d7412d8e5208e400040e58e2a0392017c12d043e00bc1f9814d2bd2089665e848d0e2a36a42d5831f1a1d053610f802f15ee103440f882722ae213c53a80190afa38ac686412d843e00bc06dd58f1a2900be10f802f025a08940a9840d0b96053407380db172e16ac6d4414d8d5e0532112c12d045208945bd4229881a0fccaf4881f22ae4e2c17f8018844b103417f8129a9320062017c21f005e12341f9871526fe52c4196402fa2ee08941f983cd005e04a42d6802129322e7a112d58f1995087e1129363043e08a409595a115ca11045844229844a4d8c10f840d1552039c113c31f058908969b1821f081a1a1c18f812b01ce2e9c28d941706d2089210fd363043e563c58b421fa6c61a1c24683e50832087c43b882923be105c1bd8bae843f16cc2af85d5130216ac288821f1ac9033e3a180ce844721ac8ab8a748443149428d8bd8805f172c20a8129104e00bc427855e826f155c82f4129809204dc09480490962047408982411ffd087e2588e2b1ac252f4a64845101761a344ad8cda843b1bf439e88ab115a216445d82a2841f0f4ca8241f383e6083c10f82291e41083e86d821d1e9907ce8768f290442431a0bbc07502ed05ae606816b1855079e325850883931ab43838a9a837f0e0416a93970cea50f432483bc833f0b54a744193834616f49eb417594361d920b9c669005105c68ab87f7102205c43b1416b83b22fe20a6c3e30679052e1f996652bd101161f493c3008904c638a93612aa5038e36380e32b15048612d96372611045e09081310049031e2df8743018e045a05cd1af07ba1d0ca6d80b10171045e3b585de820321d49c540fd86ca562c4698829119e1fec46688090e2e483c1d183a12b660fb419540f7aa3e1c5446687870635025628e809481e7562c1b2838e81c7233c3fd88cd101205d206dc7151731035e1db826729b501ce3e881e4807f341ca938486804700fc06b807300460aec5cd4023807e008c06b8ab517c655241e48b5e80e700fc06b8ab526c62eac5eb8be30a3a2e2434e80c307a2036c5ba80f316be038c061869d00e60d6a079d549057a2e6a06dd3852bf610da06bc03f1c162ad201fc023066200fa063c4eb0ac902e69a980618b824b8a01fc023007e01845e383f301720fcc0808b8a812b4de4039c58f26dd0186162806117022f040608b57155a030c28e833701b6035c06a83ff0d3a24b403980a72716232c46788d10fda212c3d387890f8e09e42648107270a1574b0d8039029a1302039c5bd07fe4dc435e8073177e14c4a8b40738aba0dac44d4061818201845c28b5b07e6141c40f9157271615ec5ea406181820fcc0308b510d3a57a440f882522ae1e249c5855d003216045ac406187e601cc08b806080e70fcc34e95e9103e20948ad91570f12586ca24938b27c252742ae813d01aa006435e870f0e2e13cc2c08bb280c359ec20b950f16fa0d945b281f116fd00fe01f8095058d00fe04a8023007e2e745e383e7156e47940308b61031e29c48a693cd284602340638bdf01fa049c0c9406187de0f9c68385bd01be1f1467193692b221fec1d183cb0e1e1c5438b835705362eb45ef8bbb03ea079c98491e106a20eec0b581730ea606fc148403f812a008c1f3803f17822e5c558954916b6063c0798bb4807f025401183e700e600fc5c986c7155a1474aa48b57031e07cc0009293193900fe1f3803f02961474030820f0d8e14741f9821507ce0d9407b819f0b02029ca9f85b90e2a233446788d303364de48d887fb0f1220a41d186970d221b14150829d01ba07240ff929f0fae156429b84aa81ef0d94363851d07e6199c370889b113a227c45391570fee212c4208829264654fc3b182a10a06165c2c787110e2603741d1829d039207fc3ee87df107a1154241847b01ee10ec26586910951083e20b881f22ae54fc081419f96b2063c5d9406187ce2d4c0c78b9100c24534a11808d0176031c00c87a901fa035499d414b954e2a840c78aab01e703ccac5403f833e55240a58357051e00fa0a5c3f30295067e553891706ae0dbc1478aa8812b0ae404a8b77178e0fcca87881f0173455c9c580b8812b0ae4011809517822dc41f9950f06f219a440f9157100e4e2c5ea820f033e2d6a107c263081654f49a48963176a04f41659372833f2f041f98ab116e2543c40f915727162f5404384570cf62f2c05180831e05025601183e70572098c149874301c201dc04a8aad16da2d5c28e8669033e0c6419d8ba306e640fc0ca867b287a19d4232853108b2430c0f590e6833f07cc5d8949d06ce233446787870f12135a04ac3e70e86098c1f980950297045c20b409586f2090c1b28094822f207c8ab938b020715ec00c40f3850a234a04ac52b16d501de1ce852b073501ce8f2802280af015c21a403f807e2e4a030c30b1725008e03080230ed9018601180991569008e011806100e61adc03b8bd9170a1a6c04a8ab1235e0f6c0e894db1cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae462388bb0f4e1ee436586c90e361a341ed874f04861c042628c5109461484040888b020e1a9c05d80bf017a06c403d8119097a05040c540eb8e8603140768c2101b612c419f831f02264d8c5b08c0f185a09741fe955306ea08a446581310b2a0aca06dc0ed0092031461083fd18be084c62c40c5818a013411140c58446072c29280ed04ee031406d8b5304b2036c29285d510ee20a40758c1710de1e1c5308c150e2a0dd4137849b17d608bc60c4277867e088a12cc2591845088e2da81cb01da088c53282772479088e07380db16a6306c2d5822327d6305a13bc0e70b960c1417e8b5b0d1a4fac3df422387e6180a0e5c0ed03964d8c56041cb81da2b3c55f830515920a6c076831101da16d45678abf2646234442788cb0fda0c1456483fd067e2a842af85d50b2a144428f84b1063e2b1c55e94c906ea0f4412e83290d1a09dc09840eda6c6072c0768223056a27c417a848d1a7e332416f8d47052214842be8d3085eb0cfc78f8b9c856b0ad402681ca856b2714076422f870e08ba111c1cb04460ad411181cb05bf1d0c16f422381da37fc3e388d107f64e2a089cfff014d03b60e580ed05360cfc78f8aa681db072c2db83fb04462c5499186c711a255ec3e3884f0376035417a80ab022603b458642f5828e0cfc55442238396088c14dc96f0155088e0e5822305360ce42d684b285372d34363957b028e0cfc55c422384460cf478f8ab68447053c1fd85b703464c8c36388cb119e234cabd87fb105204f40a3833d15560c7c552825d06524b9414e82cb155a07d420082f48397088c1b281cb00920a6c4db8d348537012414d80a686cb012406f84472a924da438a8dce844701240558223039626da111c22306990d3e5a6830516810d360738ab7060a2ac2111d3eb009202ac1ff834d0426088a1a6cb2f16520c1457d43478b5a0db49fc855e8027004c00f434381ce2f041ef8bc8867f453c00f42e385c6006219ec31f003d054e00f8b50809301240a9801e85bf51b405342598b5a09620ebc01f26c62ebc5be8aa9175a075c5aa414b8b5a269207bc3db05be0af46bc801f06422e345bc81d90296407c33d833301ed0ce61da8b4c84770ed4592407b80f6037411d432d810255d43338df309350cae2d989a517cd0c861da8be686372aa41da8ab886230ed4568430b86da0fbc267429b8b560a6a184cb97173a0f7c5cf4303a392007a08bc385022d06fe1eb81be83ab17240ea42f98b920e22110c22100450bde1d280228557036c68940e78302039a148c5bd0835076e2e281da83ab38240ea428989322a4a12cc5b31349075e2db801c803f4fac00f415792de14d20a5c66903b24fbc85b40f783b2407c81484250aa1024e32681d2803f15fc049801f02ad024e2bf80930296075c28d80f683af075c00f80930296030c28d84b70bae31220a5c0930b56007c0eb8ac50b6e174443591572a3e0a42049c09326c6075c00f85d7029507361a382b68297474c6208d531b5a16dc0d4401f85560a2400f83cb0b56096200fc5ab05120fc42db814b26c62b9428d81cd0ba6036c435887722ae20a4a878c6b274633341c58203003d0aae0a5809326c6334ca9d82908513052c0eb8093181216ac9b182f71801052e2bf814a84b30fc417c414b82960062111d53b161d024e4b780930446055e57481d7180a33b429280f7936e0062049c22326c6055c0498d591b720ed413f4093812603dc29289b704fd055e07b822302ae18542ea85210b12368a0abc09310d625f4155409381ee075c11185b526c6172c6128c470a4a007462480450eea4efca03868d0de64de460b85d510d621b443891570fda200c3c493a327be1b8c6188bf10cba199c1c58157040609640498c3e81ef075c11185cb165e2b141448775280e1bcc2bf801901ee16245934289a6c62c2c1e88b2f05122cc2111c1d704460c2418183f126c615fc00c830b082a25f440f430b8796271466c4303a6c60c0c600430984464d8c1818ae48557570400c422392de088c1f883cd1076088c4be80188447075c9b18223055625bc00c83090a4a54ec616430988a655cc617422383ae4d8c11184b1088a0bfa111c30904461494616422392de006411185d486132b04181c96f05ff54ec00c419b8796066a17cc5b7151d0bde1e585b507e62a3a0ebd3eb03ae0a462bf801883af15541484161a6ba454c0eb411785aa058409d811685cb0c2498342e180023fd42ab905685a33c7c026c96f014d005e00b804c856b25bc01042ad802e029a099c1330225081e08982b505ed06be1568207035d04ce2e284b102650a8e2e4928a802f155400b409b80d2026a150d01121d606147f3428f85aa0f5c8e68dfc84430b941108ab0850b084c5e041cd8a36073213fc96f0031089606980b11ffd036e1478285051e036c1478af7044a0a3c13f82859a164fac142427f805e0a3c6098507079a207c71491571a1e25bc53a8d10839709fc0e5429b933a157a147d177050b4d8c5c7802f18263c7c6889363171e25bc07342138b5608a2017c213005e0a148bb8d0b29525684096428584260a3c9b18285171d0a3e109802f26c6342a109c28f091a084c0a98291ab42005a147c28f04264d8c01793eb16150a3e14793eb04250a3e1099363005e333c12e817d1aa623242eb8d5a848712c41684213a6c6) (ReplayFast.packedGroup 6 0x300a04bc01300fb15fc053407b801e05aa037c00f2ab501660078b1316062d2c5368b2080a7003c04c4013a6c6004a028c00f055d004e2c3801280930fc43aa841480274fac00780131c162c4a009d3eb2a7601243a4877700250136061869d04f101262eb800f2a7636da017c35f1481007e0078e0a803b003c14f4013801e0264596400f80de00bc009800f26c6039c00f85b5003a16b400780e71c46013200ecc2d003a453c600402f8026003c9b180e7003e00bc6b88c2f0a4a10cc4b78d6a805f003c073804d001e4d8c00981fb009230b429285d504de03b45f6401f8026003c9b180e705a22b02009c00f01ce25bc009953b014d004e075800f01ce014c0098a7100a20132009c00f01ce25bc009800f01ce007c03d8053014e453c78f8c67001e0dd400980e7003e01ec6078319005e0a4c02c852118a2090ca5e868d01760af45fd807f03b210dc3f587ef0fe621643f0884f0456157c0f5823280b3004c02c856880a7014c00780e712de0ab2029c00f01ce25bc009800f01ce007c03d802f0a4a175443787870f7221c43c487e30f4e029c8a784330ae6014c10c82bd17f9014e009800f003e14942ea886b22ae21c43d387e310861e2443787b90f0e039c03d80a7229e10cc2b9886d0fda03b402980598baa21bc3dc800f04960b9c141405387a20dd438a938b065a215c39f83a917e61b549e294bc805f007c00780e7002600bc0e7807b055900be017801f001e039c009896f014e01245678abd06ea1c540298ac70a3e22fc24d405386ea039c12194bd057a1a3405d8abb086e19a46da87ee80933c7c007402f81b6003a00fc0eb001e039c026801f001e039c00981fb1b72149421985d5189221ac43791570f0e0dd438a885709361af48df8da4803f172c3ba86fb1661005e78f8ac4801f005c181800f0092007cac78be6803f0c0c9b183f3005e209c4278615003d003e00b80130092014c00f8303002e003c00980590a4a14845e88321040e008203dc3db0879016600f83030b6a005c024805907b64d8c00985cb0eda052c5c682bd1af21e6c5bc405997922f1c00e8b808093453c007c0170b6a0c0c9b182f70442174c43688bb001e025c02c400f802e0c0c17b85b50442174c43688bb10d6455c02480a726c6004c007832b00f60d0c0a580f6801f003c5d68163174d01ee00b8049014e0c0c11082f70b6a004c19582bb068501660078bad152a2e9a029d1bd03ad00beaf4802f0829005e1818017003e014c20693630b961dd402c84ed1759016600b80530e8612c4a9d811280a7005c1818049014e0fcc9b1953b045216ac5d34017860601ec03e8bc700a60c0c5dd80bf002e2d82029c30307d2004c0298b61235e508c217405386060c64009801f00b22e2c9b18bad0e860af45bb81d9017a14442908bd109621124099801f0a420c0c9b18bad06e60ffc0098293014e547c38a8229052e23349b481eb0fc2014a05ec9b70099005e0e7801680fb02f403e807a817f053c026407d92de01f205ec07b06064d8c00980bd017e46f45aa40bf8962007c2928743136e044a05ec01300f602f405f9353235e508c064816d024e06f205fc04d003e149418193630026016402283e9017e03b406281d9203e38244eb9245084a06bc10b83331bc503b615e8012818b26dc5a740bf936e054a05ec01f00f614942e5849680f70c0c9b1801300920884053807b237a26dc5aa407b8092029c181822107d21d0c00980bd080e01ec5ec8bc70e2a16ac0a682bb0d7a035c10681cd000102f6024807d8606005a03dc013237a007c02480a70606088403d89b70baa2d6c0a9886d0b5608a41e887ed00f901ee0098049014e0c0c4db82bb16ad01be8de801280b30aec178402f87962df200fc01f06064d8c18d80c4803f007c181806e803f02fc0538013003e46f49f58aa1156e26dca8f82210a3e232c18f8aaf0fda0af45528243297a2a8c34680bb086d007e05f80a7005e0cf400f402f817e029c01780ed2a762b145978b290a3226da017caad07e602f200fd53b1559004e00980e700f600bc13380bf0032298402c82c500f6039c13380bf0032007c017819d1a2e0d1c6904059802601ec0738267044d004e2da801f00f600bc0098b9d020a101413380590611041600f807b00262a9c292802f17260fcc1e5809708a610542d58b9f104e2e5c0ea884f0a5a38ac5ca401f803e039c03d826700f6007c073812b020a25bc00c85d50a220754292855f0b5a00bca9d8db88257007c073886b22ae25bcaa98018820b007c073807b04ce007c073807b12de00bc0538a61058a01ec4b780a7005e067411d85cb0c5d007e03d801f039e029c20283fd0026099c02c82f70451007e082804d003e01ec1da802e803f0414026810500f6007c017953b00262f240ea8bc70a5a2a1c5df812b11a1041603d8013005e012400c83fd2a760a1200fc01f06a601ea00fc07b003e004cac78aac803f01ec2e48131080a56b402c81c12ae203a455c8155004a041400f41318b6a01ec0178131067e2ab40cd8ab682630d34076834e8257213c71540ed8256007a075c5ad0b6a06a206dd14f01cd031605580bf92de012205ec0e704262ac203dc0ed0396031406d80eb18ce16b425d8c2107fa16d44c4833f12de4d8c5b08c5f185a157c1e9830b10da21c44378de526fe)) (q (ReplayFast.packedGroup 6 0x1d0c08b837303a904c605780b302560aec0d7814f04ce031400381410262108c09a87db100a0df40ea81170295055e8de8212826b053c099c367052104c6062840327a60072095c1310256108c00e412b8256031400382bb035e053c09881d503b242742018427035e053c0ec826727de187c33d86750afa19249a380a68263053c0958267018a001c1eb8133029604d414583130de6055c33495d90ea60ab409892b720ed055e0629616826b04cc09a814a82670aec00380c502560f5c0af813302ad057e1e187430e8e3a54b02830e82af031400383d706261bcc1458291029e099c33490a3237a16f4109413387ae04ac15d80c5000e100c09994ed061e09cc1658291055a0fe48de8213028a48fca4e413385ca09a43859605208104ae15d81af04ce001c34681cd0d3604ac0a04117822e0a2a098c291055a428c87785bd0e52057c109412b87ba1d740a782672a3a07549f782430cf5031621293630039001e15d8403000a001c212842128c6014c133812b279e18ac9ee83c500120a9c154875b018904ae3ac814126c606bc0a7880503a9001e003805305764d8c2118d78800f0aec9b19357279e001c0d782670d36050408fc3dd0ebd001e9b181d5029e0aec9ab8f91268240249e7800503e6542c152800721e63fbc1759146800f108c0b680070342052a062c403023e0b9c16d82b704e64aea059c28500a602cc141812b084a107c14280af02c60d4c8a7827902661474062874323564f34a80828105ca0ffc155837302e604c481e857d02ad03160598283229e1094057826f018a47240b1827726c60aac1b89041025b0a348a640b388461094057816304da4fac13b837d26c60aac6bc919a815f0af403680af055e0a12057c2bd00da0afc1a98279015e0a14375812d016615f4098412d825603ac2918667066e08c483080d50d7a079c24940af84f202bc059d3eb1e3e09da057d1ab2846134c3a1811280db0cc40308015057a0d4c611406180da005415a82bf057a02bc0598d3b0d6e1a741ed91af26a6536c72d80b100c102ce0d991af26a6170429784b12492469c15940af857a0b42036c015057e0af4665876b07ba02cc5ff9629197e51045bd85830259005615a82bd057e00548d7835307b601b42e087490bba07dc2589249234e02ba0fbcbff0b7a0ffc57181f729b6330c058851d2c4a4922036c7491c3e07dcb0a4015802a0ad415e85850e9215ec010806d15fa0b7c70f8d2a80db1d242bd80210d3601b4160855d1c3e2bfa036c7151136227c8ab87872716126c1f58d8a802b0af415a869b0e920afc00a91a700d902be2e085850a5e12c427284e10482252a036c57b0042476c53f4015857a107c2128423057e15ec1a9806d002a01c6a6c844300e207b2036c5c1292e01b48d7935329b64fac9b1961d016202bc92a850b0b52143c1e3853105ba498c2b8835085e315ec05542ef8bfa042421442e78bd657ca15ac2bd057e0ad4168857b1a8e2c1466480210e2a000416f8d390a5e07b4a4b80710caa118c3928489023e4eea16fc8c907520402168c3dd0ed658a42bd812c856b0af415f835326a6308415a876b1c3e3dea15ac6bd1992351c8d393e1119622ec9de8d390a5e12c4159c54d09c107de34d86991985074622e8c090d36316a047c08f18b1073657a9329049606bc34e82668327051c0a48c3a83130f0c002830c813707dc04d410f831205040ea93cd2356046405d810f050a099c15e814f03260aec0d7419387a20a441af82cd0cd207649dc82ef0d1a200c54d88ad0de60ab439d410f83aa043c0d7825d07a20d4c10981930521043e0ea829106a6084c8e4810f029506260c493eb0295043e156810e83130a440ea835d06a6084c0a283d3059a0fdc37e935302320bcc9c887cf100105b621280da81cf09dc097829681b7410478281891f8d0336204816d2485031609586990265008e0e680c5039a039c61680231ae2023401a8d4e804703345d681cd01ce30b40e88d5906f60f3c06d83c11ad1003e0078022855f003c32141f9801e07e2156c00f1b1900ce00780328547003c638429f801e561a14dc00f16bd0a5e0078b888523003c5904285801e2c0a141c00f198d09e60078c1e84ef003c5cd426f801e3512133c00f169109660078b2c8497003c59e423b801e3532119c00f1b0508be0078dc08457003c4c14229801e313a113c00f18ad088e0078c388443003c6154219801e318a109c00f159907ee0078da083af003c66b41d5801e2c4a0e7c00f175507360078d6c8397003c5ee41bd801e2f8a0d8c00f179d06be0078af08353003c670419d801e30320cdc00f16e905f60078cb282d7003c6434163801e31ea0aac00f17f1054e0078c90829f003c56e414d801e32920a5c00f156905060078b4a8267003c69b4131801e34f2095c00f1a85049e0078dd2823b003c6cb4111801e3192082c00f1b9103de0078dba81df003c59a40ed801e357a075c00f1a5d039e0668bad01b63c7c6b440db801e15ec6b640cd801e161c6b640c78026029a062c57b1ad102ce05995f7018e4f6a05fcf0b03063f3200dc0ef01d2047408582d307ca006a008c5c309620044120849f25c647f40d680cd05f24972008c17d09621124008933b24ba0a8c03a92e1035902f608894090766465408e40a18e8a1d1c05040999276) (ReplayFast.packedGroup 6 0x2ce4007851d271a01b465441358bae003c78f8130800f041400381fa8267586c09e944901aa0ffc9f0949d27161af43878131020a08bc054911a826315ec05340bd852a57a2008c5c1099a12c405e80108253343464082b919a1030e78f8cf2810f0fc4206801f012e003c1bd8417103e456ca41810280e7314c14c8c4a80e309041e7807116b2523441087ed117601cc603869b010e306420380c304be309a061c2d507c21a84955408791761a6c73485950fda0f3c1f7825d2782083c05d92ab184d01ce5ac948d104222ec54a8c4b10461ee40398c1929620fbc613812922f501ce5638b5905722fcc1bb807f04ca04640c8407187e20f3c20680191b8e1374007404d809a35cc11980710662361a038cd8500e201346b9835318662c6caa482bb1a3101c60268d7304660d4c61983db235e2c6c66e83d51b0a552468c824108061704038944901aa01cc6bf94db01ae4ddc05886bd1be101ce29784b1281204aa038c04d1ae608cc1208cdd07aa46bc05d835318660f6c9a987c10f8e1fb445d88d1116a4f649f0825b1afe1af48e78071292d01361198073009a0fc48ba81fd186501360268d8704660f3c20680870c2e104c40f9157271615ec6c040878b0604aa039c04d1b0e2c6c6bf8d8529723374119829907e245d40708c32809b0fcc0268417103e455c9c58d810af608ca026c04d19ba103430b8d4b06f2087c645404d881a0fcc972881f22ae4e2c6c0804d0afe185a026c23307e63614972881f22ae4e2c6c08b1b04da01cc619804d2b224f845d280d50d7a35fca2380c30a3a12e4a518f7080e709b4119840d01820b12026c2330a5e35fc28885bd14420fcc6c28b1b012e2ecc0438cdd2bd20f3434e80c3103e2084412915f22b6455c3f6880310961e9c3c4961b293a01340f184c9271a041c371813f0c220eb401c8183030e1cc4207841100e5021e1f98d851afe0a646c391ab0466025c5d982410b823c7ca468d81103e021c274845f068104ae39480010e2a4df208ed553023901960d581ad2ac6019492e41298a5e35ba044c5bd0111049e2dc811c824b016c3ea80e2823b014405540b5816a4b8a03ec03500a61dd408e81bd006a049c10c801301be4da438a807c823b047401a812704324d8c011812506ea3c7c05385390e86004c06f93691f2a1c3c0f481da824f00d41a9801e824b00d400f8035084a014a08ec76d00a600d2085c293002503b62f788e881c718fc978405d9b7e1a7467b4059836203b41b681fa80a3014422284b900b201740718139220a0712071d3cd00a1017602883e902b90166029805880a30d4c028805981e24d8c0ea880b0296017412c80e302820db42d791bd28360162071c3e901c605bc085815a81c70d4c12c936303aa0f2c405814b26920a14a0d8291005e207c122405d992a46f4a0d80d5050a0a4402e80e3035d017601a832700b9038e15f814f01c600d208bc3cd063903c64b7824a8193404c7a881831fd901ee03d822d10a624d2062cff71e0a060c7e3409b8052310a049c31505aa0e6a046c62d0ebd01ee116807b08ea119c79e407b9e6211bc87f406f80de36ac04b800f024e01ec09e95f718b2051c046407b80f63164093961b0f8e2344a8f808d8af6373a03dc06f06a636aa037c06f1b9e025ca4c800e80df15ec093403584ce01bc567807b169a023401a8b22811b099c2bd808d015501ee0498b2f0e92099c04d936300460dbc37e85870af602ac03d8b23072e1c6487d86e721f101ee133857b015601bc56793630046024c597836f0b8610240e0813d00f5026e04987490edd024e0db806f80de025c55b406f812602ac0a3806f01362d34059c37500f5026e04980ab00de0dd41ff95cf0ff1024e2bd826680df4d8c01140498366060420381f10406075c037804919a203549b4959101e21604387835704ae4ff2037c09300de16f41f8818101022b4c0f88ae5059e0db42fc96032b2209ac40f86bd01aa026a037d48d00de207c2918515035e2e94576406fa91a199c40f8825010e210c4e04049812601241f885470b02207c9b1806f0829012620385bd07e231b40f8820319a20f2c1b685f9009209ac40f82a9013704f48ab962f2c85024e206812880f716e438a821c80cf0fe407e403386f60f02009c117055e001e0598117015e00cc00393eb0335001e9f5800700f6031415d8373033e073a003c07b00a61d0c21180c5000e0aec0928013001e0a5c8d594230192019c0e793ef0cf6074c29692450de1019e0df80668027031400980a702ca08240e9951480f7031400382bb00f604741b3812480f7031400382bb00a64d8c03d837303ae08041b3823a80f7406403d81d92a5608ea03dd52b035100ce05980af018a001c15d81810066024c14f809b26c640640eb81a9064601ea092d3630546406204dc18101260a7c9b1901903b208eca20807ba37a01ea049c153288204aa019c0af0166049418c81810e86031400382bb0262024c0b583752356508c78f817d013640fc01982070449026e0ca867b255a119422b902b03d640ea049c09b1bc6024c936409ba79a026c3748217048e0d42098c12b06fa0d4c8d5807b076104ae1a98154824b031415d819e80cf04ec14582d5024a0a3c8e680671e19045e05780b3029e04ac098811706fa052a08bc12b018a001c0a7813307ba))) (q (q (ReplayFast.packedGroup 6 0x4d4c23f800680370054077807d06a604041144015803607ec003824109b230fc2588097177e3c7c0894007800e006c00a8da2800f005459b835318a2001c8d780bb003e33d415f82bb050e329c6988d0701be1f1419b87a70a2203fc93a8079084a19ec936401f800e00546de835318a22cdc8d79353008609b405c961d1b961adc351803f00da329c04f8f0500fe4fac5e84015802a001e00d81fb06a608a400380f6802b007c025804926c6005402796771619005645c804b002a0d4c56391570271012602580491671012e00a91af01760d4c024801f0096013402c800718a501661a980592cee4d8c0038c2680b314741a988c10f124e1415e800717e5013600f8049002a0f6c1a991af0176012c6df8c4b07fe16f42e0804f117201348ad91570a2206ec9f080d50d7a27ec285404fa6c64f1c6ae404d91821e249c282bd1941012e0258c4b2a9234aa025c095000e306200ac01500921dba00fc01f009300543b5801b1b3a2c9c0248d232a9230fc127840900e1012600d80c1000e30fa00fc01f00920d4c02586991666312caa482bb1a55012e1a98b3918a6552409a40498036367434c8da4802b1bec0248353235e005415d86b7003e41e200ac0bb002a4dac0258b3918a6048c6df404b8d8e41fc027927520f213dc34c8fa11666037c62540159a6634ac00a869905860a3483c404980361bec6d28d9d0d3241e409686b6803f017434c869b19e1006e00f804d0036012ca5c8049189612c412089c30225012600d804b297209040248059002236f200fc01f009233d2026c04b00b2006c335801f009a26fc9d284df103e2e94678404d80b2025c1f995e9103e456c5d281328097012401a401f803e006e00d80491b95007e8a78059081a47241f283cf0096007c007804d01464d8c5018c811aba0ddc03f8073184e16f467184de80e7063c1ca8efa809b08549b18059009a01c62bd812a809b012c00f826d00b210ac094866b184d012e206813f05fd007e00d83f300b22ce41e7801f23922abc2fc881f07ca012c563818f01c201340178afc80971034407810280370124206801b009636f403b8c508097006c0248c51012e2f4402c82952919006e3a180592356508c056804d02561c5c0008011284646ac02580cb00364cea025d4232356170c3a1820d01a64cec05885748093012c0af804b00b2025c024807318a6054c038804c80e70124025824100b217042978ba502aa034440f850719ed012602c8097009601248a7815d174a207c28394ad1705012e07e80f300920fcc04b800f295a0ddc03f881f104a456c8ab87e30096312c2de9549011256440dc949d27c234ac02680d5027a1c3c35e919703ea1242025c04901fa025c00794ad104a1e243d3807f042a028c07983f3010e1474039810707d202ec33d8e0f0cd24e1402584c31e6103f60798b33000e2b1a079c04900b2103410a82c701c20b22024c3f300b2012456b80f31942021c14c8bf319520fa4060818f18ea03f402640f3809201640798bf303fa103416340f3809201642068ba5103e141c9d28c6d137232a2024c13b07e601640a6914f01e6025c0ae954902b633045c18ba50112207c02685f9009105760af914f02ba301a0afc4d900b105761f995e9103e455c02c82410b8212c40bf8c192a7e044a079d14f01e62bac563815b87e602f402c40f387d20164060914f031e2bf457580f3009905361208059029a056c0088ac682b7053459c8155846e01620a6c3f300b205540a68c532a9234cc5d282b9103e57a467b4155829a054c0268059012e01c64b7807082a74e9440f9157081a4d7413f414da37a453c343413f8af6016209dc059012e003c2069499020503ae04b800e8187387c00740118a5e004202cc1f900b254ec061405983f210340779363012e06c41f985f9103e455c8ad80590452341cb0d944927c25274a9980eb027a035435e870f009a590c0a680a300fe0e7477d40c380a208ba00fd3631619001e03b801f000e12ec9f5800f0af6030a09ac2bb1a65030e78f80ab01860aec1df4077803e12ec03b804d2882161c0074077803e001c082881f00ee04d4b3d8b272a92368a09ac105103e04d45758b0d164e543ca9a8ad6826b037c9b48715020501de00f8007020a207c03b8d2319820ac4a878d0d2a6a31d203bc01f000e041440f824100ee04d46a8833b19c904d6120950f025207c419d8c6c80ef007c082881f00ee59ec5934077803e001c082881f2cf6339400f8105048212ec04b800f103e59ec13182b9192e0f941b9807703dd04168ab951f0205007e077801f01de01f4080d5490025001e2de80070f82208408081f901de59eca6b801303f5040600387c1104212ec1ff8101026a0412080c1010261001e1ff826d097622ec9de800722b6207c082813b03f259ec0fd93eb036207e41ba83e90e8612ec9e691ab29b6046405887f9022504ee00387c711a204e6a8f8130820b09b408283ff26c63584b3d8da507b646bc9a993eb29b6046400780b106ea1fe46e285bf0a72077a003c007027222ec9de8dca8273001c25d807d026b175c099c00f134e04c2003c8bb277a04cc4678789000e04d407788bb277a04cc4678789000e04d425d8b390bae003c78f82f0826b1a7428e86de800f04cc469882925ca233c3d384bb0d8e001c09a8da527d6) (ReplayFast.packedGroup 6 0x34481440e99dca048479140d581a2024481c40d18fae47548fc9082812318fc02d90891f1d01ee338805f00aa094c31286230c3e1884304821521f2428487290f30072095411f8f2b2192023487484f109de3ec406890f680bf015402e85c10bbe015602a81950edd0156211861f0c4219c403d875f00be1dbc02a80af057a1b1c29d906480bf17743b6811f0ee9015602a807d04a601ec2ee903c80ab01ec312862100aa01f42ee80f1203d015611f825500fa19c4129807b0c4a188c30f86210c12085401194810ede0af406a853b0416177480f80e900aa079493e87cb000202443ea805f106e3bc2078c2e920cd039e088904a8123430c86a873321ad0156312807b04a6188c3108671042a01543eb91d504aa039a02ac25300f6188c338821504aa024402a81288123045c78e405581223cec88f8055106e18fc0ff80f121120c64095900c8123018c439926101220c64078872b0ade3bc4046900a825715bc39540e7a03e03a407391f90253438c873808d1e4903ee07d83628247048c7ad4127a1a202347914123a22e023489541219e563d647ad8f391e2e016c01c8a14823b066421892d68237018c2304117a196023486741138ace4c72088cf01011a415a084c6fd060101ee338807b0212043e03780b90069042e77e8095209104160588f04814b0ffc014407b820a1d2433880b70212029408580210c3e17ac2f787250e2a41dc15f807a821715ec00a40a5816e144400a87490149042628886230c3e4eea082c671009602dc28886230c3e188408280152b5e4eec5a041058ce202dc00a8671009602dc28886230c3e04149dd861f0c422d04a408b0f2a7604c2082d3bb1651007627f801c8127024c1ce410182023cac8758095010a43a495c90f082073bf40548f0282033cac87280b121d503fe058904c81cf039c8908f47011a442207ecf0b20aa03ee046905e81df3d5c894808d222503a680f94f500723cba073c0e72202025479a40e7816203ba071c09f1e0103760718f0081b34474a79900e81ab0e041eb82d5272e19ec8d0823f0779033e82a906b010e417a05ed05520e602a48354073817a01cc826808720b101ce054808f2091014e03f873e805f06741158013005e01f4029825d2b9a1a3434d869d083e108c21280cf0222089c9b1875f04421bcc1e886c7279a0464039812f2646037406c88cb0fda200c06a8275075e06940ee82f309160dd41af87b10536054406381591c69035699188cf0ff61b1c0ce936304420f441fe874304ba0a4c52393d70596088c1e382ef021204842fa95c10e4901ce9e6875f0e8616c411c402f80a6109420f95cd002601f40ce825d26c608841e8827b0fd61b1c1ad802f0b3201ca067d5cd1eea01f434d91ab022101ce0398222817b415c825808920c100960288025234a005414d8101002100960078051039612c400880bd0e8616e407d8405237a172413b81c32ae2461c36380d501d2009406780e681f7072c2dc813d05360ffca89951e817b01441578014802303f407d876f00fa1d0c07e8bc707e6003c18f8011171602f45b040fd80a201f207dc0c300f903d605180f481ef070409e80b281eb19ec06b40f380d608d2078d10b224602347a440e3a0c2001c82540d781ae038a077cf3f010e3d1a071cefd1e06022477f40e18dde1c9206bc0d7209a023482c40d7813e001c82440d1838e18fc02d867f0fae1f7c25f8f848197041440f4081810201fc5fd40c181da4cba003c477000d020e04180068173145c00340b78a46001a058c475000d02a62398006813f11c4003409588de001a047c46d000d02362358006811311a4003408788ce001a042c479000d0206336800680ff199c003407b8d1a073202dc05b01c50186030801280ef0ee40c4407387fa05c2038c18106a901b6781906101f63e6a02ec05300290166040800680a31204007404f83a2023a026c37b0409012e28a800680934c2c046844c808b001c17d9054807f1c54055401f810a001a00ec4ad00f6001a00ad363003e00540a0801d0b5e453c125401d803e00540a0803f03aa1bf4938801d04b254a445c9157023a0fcc9c582850236006201fc01d04b20754109914f136a16bc1254015803e0f9400e825903aa025c0a5836d07961d0c00a8213101e509c0d6882302321ee401f8049052100fe1b681450319005600e81d5007e0a440cb82ad024e1bcc00a403f803a09640ea809702960db4a0d80ab07e6065c37985b90e2a4f4200fc01d04b2075404b814b06da0f2c00f803f015629ec0ab403f80a2007412c81d5012e052c1b683cb07e6007c01f8413103e455c8ad804507d21d0c0d78213293a4f844b094492c361c3c35e829101aa04f4b21896f029e035c0ec8eef203100fe0a0801d04b20fcc0d781d5012e052c1b6811701e1007e0d7801d04b2075404b814b06da0a141c1881f22ae01f499193e3024e084a00ec07d003a1f6c0ea93eb02960dd4087876d003e00fc024c1c924e2029c0898539015212842e284b904e215e413e80f4807f0d4c10983ff02e60afc0a7401f86a6084c1ff85bd003a1db43ed81d527d6052c1ba81a3021e100418c83db035e0f4408582850d8e4f8c12e8a47119a233c16591b10f0e1fec1e3829d016e02ac0a3871502e60d2424d929e80371504a59401587f205d2003c0150036)) (q (ReplayFast.packedGroup 6 0x577406a403b82ee05e416c93e4800b025c028806d00760014000803f00b2020c38a8b72800b00ec002809700da028c02880ed0182035c32a80a125b61c9437685530086011e06e808501fd010e04c800500da025c051830701ad00ee03680970146001477e867b1e0602a406e801f80fa3c2a002c06d000a09042a0803b0172007a01dc00500da090405c854d0a8200960d5824d0b52011cae8401f8a9a464422580d2800b001402e400d9e06023c77f4005815e0184268806d012e028c002854b018e0144012801f001a18a435886850119007e0518f0b003e0164ad8804300c500162a6854b012e01b4030800523ae00ec1ce839b1f320b548bf4005800a018405784d08077025c02a8057208d001604b806d000a0e7402b80a30201001601d854d0a82025c002839b00ee03c2002c03b0a9a15042a582d5010e0c547d2800506760b1a043c3b901e101d604380f500ea02547a84087a262449404f8f4a807715342a5809700da475c01d839d07c2024a03ac08f01e900ee04b806d0146015402b8100804f042c04380b11dfd0036013800d1e0a02548314027804e416a006c0270076003403e913f013e44a2006c00d004e01f4077405b8122003a006c09700c21534057862305120034004809101d6031406d808d00a205ec218833509d649ba01dc07d1ead009e01380370872016c0458dfb00ea02bc01d84e925c6043203ac07501f604440c080f28117001c836405b804e016c0828f4480b7009c0589062807702449dd402781b2009c01d809100f64eea01dc0d90076009e7628ea50c46009a01dd04f013248948eb80d909f613e402892630076022c2a5854d21623ed489d90db227a3fa402d8107a2e24a5a06cc0d91e66041c2b681090a9a043606280ea8213041c2b18dfb01e1041e6fd865d00f6498c7908dfb23ae1534789808b1dd2152c2a0809909fe3d542d48ee3252e13e43e581251ea503660428107021a007c08792630212475c2a6854b0a8204447f2818301b1044604c84e903bd0366042844f1d76434c80f913501b213fc94b86511f661f2c89987d5065d043e086856d0a9a0312086c08501d604260488ebb00f5041e042910700fa444a07dc09101d503de7e380c500da3fdc0c2929d208100c622780a3042a095411e824904a23f547f18fd71fb203dc322854b00824b5c7f595dd1f72186c17490890fae47548fc81e1006209b47b280d50f8503de07b808f01523f6a07bcfdf010e3f72069c24d03564b0406940f5a24e02147a0408d815e15040ef40898112449c88180071e8102260468089013e3ce2046cf51011a4442064c3f3005101e603c8485010a032205ac1ab016a0b4a079c11509e2476494040378c9600aa017c037005d015602a802e8187030c01740f184c200ba032c065005d02b6056802e81d3160401740e583fa00ba06fc1ed005d035611a802e81a34ed401740cb9c3e00ba063d5af005d02ee8e3802e8173176c01740af8bb200ba04cc5c1005d0246297802e8103177c017407d8bba00ba03dc02f0b82127a038c07100f63d240548f4e80f7001c058912e80e3443c79b8085221501b62c2802e80c3138c017405da4ea00ba028c57b005d012e028804b0a9e5402025d3cd00a100b6016804b00c5014615c914f05764724007876f00e1010e34c8ae0805719ec015867280774864004933e8017002c004803b05a500be02e807d0ee9007603d801306a600bc8d79353017604649f580510122031c010801d028e02e40c580610f76028c3d38eeb020e04340bb80d100590076048802f27d6014400980c726a646bc021807b07b60d4c00e82bf00da58a404080cb0bba3c02040c24108fa00b2036c0af057e00840bc806d010205240c98099016e32ea040c7291dea3bcc2ee80e5016e3bc2036c2bf0086032a00ed35300f60d4c051867b010209047a885dd0a9a150c00e806c81a3028c33d8f0301ea3bfc26d808f1e01032e3e195dd01e60272063c57b005d02e606f95c5297d02462c2802e80f701ec017407d80261db203dc07b27d6014203dc58500b100be157801380260f6c6fc875a80271dac2fb950100250056063802480270d4c03e801500265524017404b8096043a037c67b00564682033c3750211018e0319363161d018e00a80631592019c0378b2880cf4fac007837500c62b2400a935302320ffc3fc82f080c7018c1a98b2880c700542e1840d26c62c3c048801900f6003c9b68b1d06b20b34033963500c62bfa03dd363161e02e4204807b163902e605c8b41049e005205cc40d012200649b18b0f002a170c05c800f00f62c7420480f681731034048801926c62c3c00a936d02c22c72048d363161e506c58e807b1016003a033c01500ce00d203dc01514c20bc2037c0cb2cf5018e09e949080bf19ec015933280ab16142a685410a960b5a01cc729007e0002016c0b7017201ba015c07b00be015412986250c461884338821504aa08fc0168f39222e4334853802b23f21f2c3ea920b106e446401c910309e213bc2bb8091222900e62f585ef24c24a9c08d402d8c421894311802d024e048c06a8f171e8200e48fc806301a1035607d805c81a31f2c3ea920b0436498408d8f5d06321554395402d8c42189431184f109de03a4016907f09e2188431285eb01aa034481c40d59f5e474406a40d180b6) (q (ReplayFast.packedGroup 5 0x24c78f8ac0800b00140288018800b00140048b310002025c007803507d24d8c585804d14c22c641b08025005201b403f4009800a000404b800f00c616bc04980f8800b000404b800f006a01b4028807f01560dec064400180da0264000840d048200140488051000e127c0158026800f022c006400580da02640488001081a090407280f1093e006ca8180ba800301b44b780cb00fa025c01880050ede1d0c0558715001200041fa803b00de15dc039400580da02444b780ab0e2a00141c382410072001c00082410105001e20092630696001c1a84039807200ec01e802b006e531c32a8070807b022c039403b8132112c2a084d5008500e6002838708024fac01d8083000100c64b780388057025c030402587fe0fcc562402181324d8c6128d49081255c41fa926f02ce069c05a4017813215042a680248013005c55640078caa0382001c031000e060494d8181005600840018007001200f40da8044801300247fd403181f60082015c59f000d008604b80c3000e000c7fd80cf017a01ac18b92d50013411c0c28fcc8007025c00380a304a20024068854d000e010404e80692bba0bb401f800900563fec001854b0042011c1508149009e3f840478030809f061487490f9013e4322023d5dd014100fe00391d70082025c176803e8057085404b80a28013001c24e80411ff6025c2a580af01460bb42a6875700aa0244028800f267e008400680f7028e0afc0274007812e001c0158007012e016c0049073006e03f2004c007001202bc120865d060e0222015c54d00b6002605f8ffa800f002432e80751e1619741208007010a4434015809700ad00ae04b8113093d00267fd80091ea200ac326864b0c923c8c7a080870aae0c940028215121d00ae004802b1ea100268358047001202c482a4009812a025c7fd854d0012022c04b81130101002699f800f001203440c192191fc1011e058809700ee011c02bc00f0a9a01e2023c0b100ee090403d402583564b04012400d812e011c0398019001a047402095dd007e00b422682e10bde4be42844047848201cc057807d0032011c08e804100ae0a24076800080e701cc03e80448143035400740218032031c010409f820e4982049c6fd23524d641a2408da7d62ebc1a98c2f1e3e01446b54047808e3c2a041c0df10fa03c2023d073013e417a013c027006e011a032c065007a23d4aee932c801b00340414027804e039a045c05f01bd021e8969139012a3d72006c00d012a021482c404781ba011c0814083a0ae038c83040779e720214888406180d6558c05d405d84aa028a02bc1371ff5015602081688087033405692fc807f) (ReplayFast.packedGroup 4 0x1b40008003012e002400840038002025c013800e80030004002806d005a007c001818100ca001a002c02f000700140058c4700060034036805100fe4d8c612837501360ff40098c16801b00140058c4100da00140058c4700a201fc9b18019184a0dd404d871507520e7c1fe8053182e22b402587ed00363012001c0050016311c6248003188216bc0368014800700143b7800b18920604036824100a2000c00c800d027a02cc18c8020802b01fc033821080170054036800a802b4d8c01183cb00660144053400b804a007c0c0800900ba001e785807d1e0100160028006801301fc839807d0051001e0048007012e003c0748091004e00a2003c009036601b400a802500fe025c007809120c200dc0034009800a025c0084005800200140748f1f014d001600f8181000a002c004809d2bba000c035876f01aa0fa4024807300fa0072002c241002e0012014c07f004a4182013c0370115007601b805f0a11000600e8000804b02dc000401f80b2000200dc1e30001004e04c817e801b05e41718ffa8013025c0059204800b007c013400180da0014009803500fe0144055800500024fac0078353028600240468ad106ea0292004c001000a01441a9814301564fac00780630b5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32941 : (runProg 6 (evenMask 217) (s32941,get4 s32941 0) p32941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7311,(R u1 Z3 1)⟩,⟨Z962,Z4428,Z962,Z962⟩,⟨(R u93 Z1580 93),Z5209,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6024,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z159,Z3774,(R (R Z7486 u16 16) u80 80),Z159⟩,⟨(R u88 Z1124 88),(R Z4677 u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1842 u44 44),Z5342,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2694 49),Z6428,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4025 u72 72),Z7738,(R Z375 u16 16)⟩,⟨Z1347,(R Z4820 u72 72),Z1347,Z1347⟩,⟨(R u103 Z2022 103),(R Z5495 u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2964,(R (R Z6785 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨Z1440,Z4955,Z1440,Z1440⟩,⟨(R u108 Z2273 108),Z5666,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3325,Z6949,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R (R Z7405 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z999,Z4473,Z999,Z999⟩,⟨(R u88 Z1643 88),(R Z5231 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2550 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z191,Z3829,(R Z7521 u64 64),Z191⟩,⟨(R Z1172 u24 24),(R Z4734 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1859 108),Z5373,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2752,Z6540,Z2752,Z2752⟩⟩,⟨⟨Z488,Z4067,Z7773,Z488⟩,⟨Z1370,(R Z4844 u72 72),Z1370,Z1370⟩,⟨Z2048,Z5530,Z2048,Z2048⟩,⟨Z3041,Z6813,Z3041,Z3041⟩⟩,⟨⟨(R Z612 u80 80),Z4272,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),Z4979,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z5712,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3392,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R Z7439 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1023,Z4533,Z1023,Z1023⟩,⟨Z1735,Z5259,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z6264,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z260,Z3877,(R Z7566 u64 64),Z260⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4771 u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1940,Z5421,Z1940,Z1940⟩,⟨Z2791,Z6624,Z2791,Z2791⟩⟩,⟨⟨Z516,Z4103,(R Z7839 u64 64),Z516⟩,⟨Z1401,(R Z4874 u72 72),Z1401,Z1401⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5575,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6855 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4332,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5003,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5774,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3462,(R (R Z7192 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R (R Z7462 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1065,Z4582,Z1065,Z1065⟩,⟨(R u103 Z1810 103),Z5301,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2637 60),(R (R Z6337 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z314,(R Z3986 u72 72),(R Z7632 u64 64),Z314⟩,⟨Z1309,(R Z4797 u72 72),Z1309,Z1309⟩,⟨(R Z1971 u110 110),Z5449,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z546,Z4200,Z546,Z546⟩,⟨Z1418,(R Z4933 u120 120),Z1418,Z1418⟩,⟨Z2215,Z5615,Z2215,Z2215⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6902 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z905,Z4383,Z905,Z905⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5045,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2490 49),(R (R Z5894 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3510,(R Z7264 u64 64),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7323,(R u65 Z19 65)⟩,⟨Z980,Z4434,Z980,Z980⟩,⟨(R u93 Z1591 93),Z5213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z6052,Z2522,Z2522⟩⟩,⟨⟨Z163,Z3800,Z7491,Z163⟩,⟨(R u88 Z1134 88),Z4685,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1846 108),Z5350,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2719 113),Z6444,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,(R Z4031 u72 72),Z7745,Z406⟩,⟨Z1352,(R Z4826 u72 72),Z1352,Z1352⟩,⟨(R u103 Z2026 103),(R Z5504 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2990,(R (R Z6791 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z579,(R Z4237 u120 120),Z579,Z579⟩,⟨Z1445,Z4961,Z1445,Z1445⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5674,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3335,Z6957,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z1009,Z4490,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5238,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6200,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,Z7533,(R u1 Z195 1)⟩,⟨(R u88 Z1178 88),(R Z4738 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1863,Z5380,Z1863,Z1863⟩,⟨Z2768,Z6564,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z495 106),Z4074,(R Z7790 u64 64),(R u106 Z495 106)⟩,⟨Z1382,(R Z4850 u72 72),Z1382,Z1382⟩,⟨(R Z2052 u39 39),Z5537,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6834,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4291,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1474 29),Z4985,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5720,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3397,Z7086,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R (R Z7444 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u88 Z1027 88),(R Z4538 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1751,Z5266,Z1751,Z1751⟩,⟨(R u113 Z2603 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3881,(R Z7587 u64 64),(R u78 Z282 78)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z4775 u72 72),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1947,(R Z5427 u120 120),Z1947,Z1947⟩,⟨(R u63 Z2802 63),Z6664,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z522,(R Z4108 u120 120),(R Z7851 u64 64),Z522⟩,⟨Z1406,(R (R Z4894 u72 72) u120 120),Z1406,Z1406⟩,⟨(R u106 Z2172 106),Z5587,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3158,Z6861,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z5010,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5781,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3467,(R (R Z7199 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R (R Z7466 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5313,Z1821,Z1821⟩,⟨(R u60 Z2646 60),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u103 Z341 103),(R Z3996 u72 72),(R Z7704 u64 64),(R u103 Z341 103)⟩,⟨Z1322,(R Z4802 u72 72),Z1322,Z1322⟩,⟨(R u103 Z2004 103),Z5458,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2927 113),Z6759,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,Z4207,Z551,Z551⟩,⟨(R u60 Z1423 60),Z4939,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2222 108),(R Z5639 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6933 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z922,Z4399,Z922,Z922⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5193,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2505 49),Z5968,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3525,Z7278,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7376 u64 64),(R u65 Z23 65)⟩,⟨Z986,Z4450,Z986,Z986⟩,⟨(R (R Z1628 u24 24) u64 64),Z5220,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6080,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z167,Z3818,Z7497,Z167⟩,⟨Z1146,(R Z4694 u120 120),Z1146,Z1146⟩,⟨Z1851,Z5358,Z1851,Z1851⟩,⟨Z2737,Z6504,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z441 65),(R Z4042 u72 72),(R Z7758 u64 64),(R u65 Z441 65)⟩,⟨Z1356,(R Z4832 u72 72),Z1356,Z1356⟩,⟨Z2030,Z5515,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6800,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4246,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1453,Z4967,Z1453,Z1453⟩,⟨(R u45 Z2298 45),Z5693,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,(R (R Z7068 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R (R Z7417 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z1015 u24 24),Z4506,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5247,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6224,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,Z7552,(R u65 Z227 65)⟩,⟨(R u88 Z1182 88),(R Z4742 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5388,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2781 u120 120),Z6588,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z499,Z4079,(R Z7807 u64 64),Z499⟩,⟨Z1390,(R Z4857 u72 72),Z1390,Z1390⟩,⟨(R u103 Z2061 103),(R Z5547 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3054 60),Z6842,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4306,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4991,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,(R Z5739 u120 120),Z2382,Z2382⟩,⟨Z3424,(R Z7127 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R (R Z7450 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u88 Z1032 88),Z4547,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1788 u39 39),(R Z5273 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3885,(R Z7604 u64 64),(R u78 Z293 78)⟩,⟨(R u29 Z1261 29),(R Z4782 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1951,Z5433,Z1951,Z1951⟩,⟨(R u103 Z2832 103),Z6680,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z533,Z4190,Z533,Z533⟩,⟨Z1410,Z4922,Z1410,Z1410⟩,⟨(R u106 Z2182 106),Z5598,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6873 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5017 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5805,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3495,Z7205,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R (R Z7477 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1113,Z4604,Z1113,Z1113⟩,⟨Z1828,Z5322,Z1828,Z1828⟩,⟨Z2670,Z6380,Z2670,Z2670⟩⟩,⟨⟨(R u103 Z345 103),(R Z4006 u72 72),(R Z7722 u64 64),(R u103 Z345 103)⟩,⟨Z1329,(R Z4808 u72 72),Z1329,Z1329⟩,⟨(R u103 Z2010 103),Z5464,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2942,Z6771,Z2942,Z2942⟩⟩,⟨⟨Z557,Z4215,Z557,Z557⟩,⟨Z1427,Z4943,Z1427,Z1427⟩,⟨Z2229,(R Z5648 u120 120),Z2229,Z2229⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6938 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z933,(R Z4405 u120 120),Z933,Z933⟩,⟨(R u29 Z1556 29),Z5197,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z5988,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,(R (R Z7293 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7400 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z992,Z4462,Z992,Z992⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5225,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6100 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z187,Z3825,Z7513,Z187⟩,⟨Z1167,Z4703,Z1167,Z1167⟩,⟨(R u108 Z1855 108),Z5364,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2748,Z6524,Z2748,Z2748⟩⟩,⟨⟨Z459,Z4055,(R Z7768 u64 64),Z459⟩,⟨Z1360,(R Z4838 u72 72),Z1360,Z1360⟩,⟨Z2044,Z5522,Z2044,Z2044⟩,⟨(R u60 Z3009 60),Z6807,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u108 Z600 108),Z4258,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1463 u124 124),Z4973,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2305 45),Z5700,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3378,(R (R Z7074 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z1019,Z4519,Z1019,Z1019⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6244,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3873,Z7559,(R Z244 u77 77)⟩,⟨(R u88 Z1228 88),(R Z4749 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5408 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2785,Z6608,Z2785,Z2785⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4087,(R Z7817 u64 64),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1394,(R Z4866 u72 72),Z1394,Z1394⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5555 u120 120),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6847 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4326,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z4997,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5748 u120 120),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3434,Z7182,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R (R Z7455 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1039,Z4565,Z1039,Z1039⟩,⟨(R u103 Z1797 103),(R Z5281 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z303,(R Z3976 u72 72),(R Z7611 u64 64),Z303⟩,⟨(R u93 Z1292 93),(R Z4790 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,(R Z5439 u120 120),Z1962,Z1962⟩,⟨Z2846,Z6704,Z2846,Z2846⟩⟩,⟨⟨Z542,Z4195,Z542,Z542⟩,⟨Z1414,Z4927,Z1414,Z1414⟩,⟨(R Z2210 u44 44),(R Z5604 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3206,(R Z6880 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z894,Z4375,Z894,Z894⟩,⟨(R u93 Z1528 93),(R Z5025 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2466 108),(R Z5853 u120 120),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3501,Z7242,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R (R (R Z7482 u16 16) u64 64) u80 80),Z141⟩,⟨(R Z1118 u24 24),Z4615,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,Z5334,Z1837,Z1837⟩,⟨(R Z2678 u124 124),(R Z6400 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z357,(R Z4012 u72 72),(R Z7731 u64 64),Z357⟩,⟨Z1341,(R Z4814 u72 72),Z1341,Z1341⟩,⟨(R u103 Z2015 103),Z5475,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2953,(R (R Z6780 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z561,Z4220,Z561,Z561⟩,⟨(R u60 Z1431 60),Z4950,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2241,Z5658,Z2241,Z2241⟩,⟨Z3317,(R (R Z6944 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z957,Z4415,Z957,Z957⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5203,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3538,(R (R Z7305 u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7314,(R u1 Z4 1)⟩,⟨Z967,Z4429,Z967,Z967⟩,⟨(R u93 Z1581 93),Z5210,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R Z6028 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z160,Z3793,(R (R (R Z7487 u16 16) u64 64) u80 80),Z160⟩,⟨(R u88 Z1125 88),(R Z4678 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1843 u44 44),Z5343,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2708 113),Z6432,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4027 u72 72),(R Z7740 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1348,(R Z4821 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2023 103),Z5497,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u106 Z2978 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z567,Z4233,Z567,Z567⟩,⟨Z1441,Z4956,Z1441,Z1441⟩,⟨(R u108 Z2275 108),Z5667,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3327,Z6950,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7406 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1003,Z4474,Z1003,Z1003⟩,⟨(R u88 Z1647 88),Z5233,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2551 113),Z6180,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3830,Z7522,(R Z192 u72 72)⟩,⟨(R Z1173 u24 24),(R Z4735 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1860,Z5376,Z1860,Z1860⟩,⟨Z2754,Z6548,Z2754,Z2754⟩⟩,⟨⟨(R u106 Z489 106),Z4068,Z7774,(R u106 Z489 106)⟩,⟨Z1375,(R (R Z4845 u72 72) u120 120),Z1375,Z1375⟩,⟨Z2049,Z5532,Z2049,Z2049⟩,⟨Z3045,(R Z6817 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4274,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z4980,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z5713 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,Z7082,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R Z7441 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1024,Z4534,Z1024,Z1024⟩,⟨(R Z1736 u42 42),Z5262,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2590 49),Z6272,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3878,Z7580,Z263⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z4772 u72 72),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u63 Z2792 63),(R Z6628 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z517,Z4104,(R Z7842 u64 64),Z517⟩,⟨Z1402,(R Z4889 u72 72),Z1402,Z1402⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5577 u120 120),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6857,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4334,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1495 93),Z5006,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z5775 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,(R (R Z7194 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R Z7463 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4583,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,(R Z5303 u120 120),Z1815,Z1815⟩,⟨(R u60 Z2639 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z322 u39 39),(R Z3990 u72 72),Z7689,(R Z322 u39 39)⟩,⟨Z1315,(R Z4799 u72 72),Z1315,Z1315⟩,⟨(R Z1972 u110 110),(R Z5450 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6743,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z547,Z4202,Z547,Z547⟩,⟨Z1419,Z4935,Z1419,Z1419⟩,⟨(R u108 Z2217 108),Z5620,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6903,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z906,Z4386,Z906,Z906⟩,⟨(R u93 Z1533 93),(R Z5047 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z5956,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3512,Z7266,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7354,(R u65 Z20 65)⟩,⟨Z983,Z4435,Z983,Z983⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6060,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z164,Z3810,Z7492,Z164⟩,⟨(R u88 Z1135 88),Z4686,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1847,Z5353,Z1847,Z1847⟩,⟨Z2731,(R Z6448 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),(R Z4032 u72 72),Z7746,(R u1 Z408 1)⟩,⟨Z1353,(R Z4827 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2027 103),Z5510,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u106 Z2991 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4238 u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1447,(R Z4962 u120 120),Z1447,Z1447⟩,⟨(R u108 Z2286 108),Z5675,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3337,(R Z6991 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R Z7412 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z1010 u24 24),Z4491,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6204,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3858,Z7535,(R u1 Z206 1)⟩,⟨(R u88 Z1179 88),(R Z4739 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z1864 108),Z5384,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2777,Z6572,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z496 78),Z4075,(R Z7795 u64 64),(R u78 Z496 78)⟩,⟨Z1383,(R Z4853 u72 72),Z1383,Z1383⟩,⟨(R Z2053 u39 39),Z5542,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3049 u124 124),(R Z6838 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4292,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1475 29),Z4986,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z5721 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,Z7089,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R (R Z7445 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u88 Z1028 88),(R Z4539 u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u106 Z1756 106),Z5268,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2604 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3882,Z7589,(R u78 Z290 78)⟩,⟨Z1254,(R Z4778 u72 72),Z1254,Z1254⟩,⟨Z1948,Z5429,Z1948,Z1948⟩,⟨(R u63 Z2805 63),Z6668,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z524,Z4114,Z524,Z524⟩,⟨Z1407,(R Z4896 u72 72),Z1407,Z1407⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5588,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6862 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4351,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),Z5012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z5784 u120 120),Z2435,Z2435⟩,⟨Z3488,(R (R Z7200 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1091,Z4600,Z1091,Z1091⟩,⟨Z1822,Z5314,Z1822,Z1822⟩,⟨Z2647,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z342 103),(R Z3998 u72 72),(R Z7711 u64 64),(R u103 Z342 103)⟩,⟨Z1323,(R Z4803 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2007 103),Z5459,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2928 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z554,Z4210,Z554,Z554⟩,⟨Z1424,Z4940,Z1424,Z1424⟩,⟨(R u108 Z2223 108),Z5641,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3306,(R (R Z6935 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z930,Z4400,Z930,Z930⟩,⟨Z1553,Z5194,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,Z7280,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7387 u64 64),(R u65 Z24 65)⟩,⟨Z988,Z4451,Z988,Z988⟩,⟨(R (R Z1629 u16 16) u64 64),Z5222,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6084,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3820,Z7498,Z176⟩,⟨Z1148,(R Z4695 u120 120),Z1148,Z1148⟩,⟨(R u108 Z1852 108),(R Z5359 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2742,Z6512,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z446 65),(R Z4043 u72 72),(R Z7762 u64 64),(R u65 Z446 65)⟩,⟨Z1357,(R Z4833 u72 72),Z1357,Z1357⟩,⟨Z2041,Z5516,Z2041,Z2041⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6801,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z593,Z4247,Z593,Z593⟩,⟨Z1456,Z4968,Z1456,Z1456⟩,⟨(R u45 Z2299 45),(R Z5694 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,(R (R Z7069 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R (R Z7418 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u88 Z1016 88),Z4507,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5248,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6228,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3863,Z7553,(R u65 Z232 65)⟩,⟨(R u88 Z1183 88),(R Z4745 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1905 109),Z5403,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),Z6592,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u106 Z500 106),Z4080,Z7808,(R u106 Z500 106)⟩,⟨Z1391,(R Z4859 u72 72),Z1391,Z1391⟩,⟨Z2067,Z5549,Z2067,Z2067⟩,⟨(R u60 Z3056 60),Z6843,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z724,Z4314,Z724,Z724⟩,⟨(R u93 Z1484 93),Z4992,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z5741,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,Z7147,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R (R Z7451 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u88 Z1033 88),Z4548,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1789,Z5275,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3886,Z7607,(R Z296 u72 72)⟩,⟨Z1278,(R Z4784 u72 72),Z1278,Z1278⟩,⟨Z1954,Z5434,Z1954,Z1954⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6688 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z536,Z4191,Z536,Z536⟩,⟨Z1411,Z4923,Z1411,Z1411⟩,⟨(R (R u106 Z2187 106) u110 110),Z5599,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3195,Z6874,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4363,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5019,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5807 u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3496,Z7206,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1114,(R Z4606 u120 120),Z1114,Z1114⟩,⟨Z1830,Z5325,Z1830,Z1830⟩,⟨(R (R Z2675 u120 120) u124 124),Z6384,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4007 u72 72),(R Z7726 u64 64),(R u103 Z346 103)⟩,⟨Z1330,(R (R Z4809 u72 72) u120 120),Z1330,Z1330⟩,⟨(R u103 Z2011 103),Z5467,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2946,Z6777,Z2946,Z2946⟩⟩,⟨⟨Z558,Z4216,Z558,Z558⟩,⟨(R u60 Z1428 60),Z4946,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2230,Z5653,Z2230,Z2230⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z6940 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z934,(R Z4406 u120 120),Z934,Z934⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5198,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2510 113),Z5992,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3533,(R (R Z7298 u16 16) u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7401 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z993,Z4470,Z993,Z993⟩,⟨(R u88 Z1637 88),Z5226,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2531 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3826,Z7516,(R Z188 u72 72)⟩,⟨(R Z1169 u24 24),Z4704,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1856,Z5367,Z1856,Z1856⟩,⟨Z2749,Z6528,Z2749,Z2749⟩⟩,⟨⟨(R Z483 u42 42),Z4056,Z7770,(R Z483 u42 42)⟩,⟨Z1362,(R Z4839 u72 72),Z1362,Z1362⟩,⟨Z2045,Z5526,Z2045,Z2045⟩,⟨(R u63 Z3011 63),Z6809,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4262,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1464 u124 124),Z4974,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5703 u120 120),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3382,(R (R Z7076 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R (R Z7435 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u88 Z1020 88),Z4530,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1724,(R Z5254 u120 120),Z1724,Z1724⟩,⟨(R u49 Z2586 49),Z6252,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3874,(R Z7560 u64 64),Z247⟩,⟨(R u88 Z1229 88),(R Z4768 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1924,Z5410,Z1924,Z1924⟩,⟨(R Z2786 u120 120),Z6612,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4088,Z7833,(R u106 (R u78 Z504 78) 106)⟩,⟨Z1395,(R Z4870 u72 72),Z1395,Z1395⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5557,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6848,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4327,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R Z4998 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z5756,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3436,(R (R Z7188 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R (R Z7456 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1042,Z4567,Z1042,Z1042⟩,⟨(R u103 Z1798 103),Z5283,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2626,(R (R Z6332 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z305,(R Z3982 u72 72),Z7618,Z305⟩,⟨(R u93 Z1293 93),(R Z4793 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5441,Z1963,Z1963⟩,⟨Z2852,(R Z6708 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z543,Z4196,Z543,Z543⟩,⟨Z1415,Z4928,Z1415,Z1415⟩,⟨(R Z2211 u44 44),Z5606,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3207 u110 110),(R Z6882 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z895,Z4378,Z895,Z895⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5027,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u108 Z2467 108),Z5855,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3503,Z7248,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z146,Z3767,(R (R Z7483 u16 16) u80 80),Z146⟩,⟨(R Z1119 u24 24),Z4616,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1839 u44 44),Z5335,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6408,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z360,(R Z4014 u72 72),(R Z7732 u64 64),Z360⟩,⟨Z1342,(R Z4815 u72 72),Z1342,Z1342⟩,⟨(R u103 Z2016 103),Z5476,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2957 60),(R (R Z6782 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z562,Z4229,Z562,Z562⟩,⟨(R u60 Z1432 60),Z4952,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5659 u120 120),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3318,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z958,Z4422,Z958,Z958⟩,⟨(R u29 Z1567 29),(R Z5204 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6012,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7316,(R u1 Z5 1)⟩,⟨Z970,Z4430,Z970,Z970⟩,⟨(R u93 Z1582 93),Z5211,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z6036,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z161,Z3794,(R (R (R Z7488 u16 16) u64 64) u80 80),Z161⟩,⟨(R u88 Z1132 88),(R Z4679 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1844 u44 44),Z5346,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4028 u72 72),Z7742,(R (R Z378 u16 16) u24 24)⟩,⟨Z1349,(R (R Z4822 u72 72) u120 120),Z1349,Z1349⟩,⟨(R u103 Z2024 103),(R Z5499 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2979,(R (R Z6788 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z568,Z4235,Z568,Z568⟩,⟨Z1442,Z4957,Z1442,Z1442⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5668 u120 120),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3328,Z6953,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7408 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1004,Z4475,Z1004,Z1004⟩,⟨(R u88 Z1650 88),Z5236,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2552 113),Z6184,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3831,Z7529,(R Z193 u72 72)⟩,⟨(R u88 Z1175 88),(R Z4736 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1861 108),Z5377,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2755,Z6552,Z2755,Z2755⟩⟩,⟨⟨(R u78 Z491 78),Z4070,(R Z7775 u64 64),(R u78 Z491 78)⟩,⟨Z1380,(R Z4847 u72 72),Z1380,Z1380⟩,⟨Z2050,Z5533,Z2050,Z2050⟩,⟨(R (R Z3046 u124 124) u127 127),Z6831,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4277,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),Z4981,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z5715,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3394,Z7084,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R (R Z7442 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1025,Z4535,Z1025,Z1025⟩,⟨(R Z1737 u42 42),Z5263,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2591 49),Z6284,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z3879,Z7582,Z270⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4773 u72 72),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1945,Z5425,Z1945,Z1945⟩,⟨Z2794,Z6656,Z2794,Z2794⟩⟩,⟨⟨Z518,(R Z4105 u120 120),(R Z7845 u64 64),Z518⟩,⟨Z1403,(R (R Z4890 u72 72) u120 120),Z1403,Z1403⟩,⟨(R u106 Z2170 106),Z5579,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6858,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z776 u77 77),Z4346,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1497 93),Z5007,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5777,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3464,(R (R Z7196 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R Z7464 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4584,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨(R u60 Z2643 60),(R (R Z6341 u16 16) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3994 u72 72),(R Z7696 u64 64),(R Z323 u39 39)⟩,⟨Z1316,(R Z4800 u72 72),Z1316,Z1316⟩,⟨(R Z1974 u110 110),Z5454,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u49 Z2895 49),(R Z6747 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z548,Z4203,Z548,Z548⟩,⟨(R u60 Z1420 60),Z4937,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2219 108),Z5623,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6911,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z907,Z4397,Z907,Z907⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5049,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2494 49),Z5960,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3521,Z7267,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7362,(R u65 Z21 65)⟩,⟨Z984,Z4446,Z984,Z984⟩,⟨Z1606,Z5217,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z165,Z3813,Z7495,Z165⟩,⟨(R u88 Z1137 88),Z4687,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1848,Z5354,Z1848,Z1848⟩,⟨Z2734,Z6496,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4034 u72 72) u120 120),(R Z7747 u64 64),(R u65 Z434 65)⟩,⟨Z1354,(R Z4828 u72 72),Z1354,Z1354⟩,⟨(R u103 Z2028 103),Z5511,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2994 u124 124),Z6793,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4239 u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1450,Z4964,Z1450,Z1450⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z5676 u120 120),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3339,(R (R Z7053 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R Z7414 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),Z4495,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5243 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6212,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,Z7536,(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),(R Z4740 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1867,Z5385,Z1867,Z1867⟩,⟨Z2778,Z6580,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z497 78),Z4077,(R Z7796 u64 64),(R u78 Z497 78)⟩,⟨Z1388,(R Z4854 u72 72),Z1388,Z1388⟩,⟨(R u103 Z2057 103),Z5545,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6839,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4296,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1477 29),(R Z4987 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z5723,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z7092,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R (R Z7447 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1030,(R Z4540 u120 120),Z1030,Z1030⟩,⟨Z1761,Z5271,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3883,(R Z7596 u64 64),(R u78 Z291 78)⟩,⟨(R u29 Z1255 29),(R Z4779 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,Z5431,Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R Z6672 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z525,Z4115,Z525,Z525⟩,⟨Z1408,(R (R Z4899 u72 72) u120 120),Z1408,Z1408⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5593,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6869,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4352,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),Z5015,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5802,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3489,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R (R Z7474 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1095,Z4602,Z1095,Z1095⟩,⟨Z1824,Z5317,Z1824,Z1824⟩,⟨(R u60 Z2648 60),Z6352,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z343,(R Z4002 u72 72),Z7718,Z343⟩,⟨Z1327,(R Z4804 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2008 103),(R Z5460 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2933 113),Z6766,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,Z4211,Z555,Z555⟩,⟨Z1425,Z4941,Z1425,Z1425⟩,⟨(R u108 Z2224 108),(R Z5643 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6936 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z931,Z4402,Z931,Z931⟩,⟨(R u29 Z1554 29),Z5195,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z5976,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R Z7282 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7397 u64 64),(R u65 Z25 65)⟩,⟨Z989,Z4452,Z989,Z989⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5223,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z6092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3821,Z7499,Z177⟩,⟨Z1160,(R Z4696 u120 120),Z1160,Z1160⟩,⟨(R u108 Z1853 108),Z5361,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2743,Z6516,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),(R Z7765 u64 64),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z4834 u72 72) u120 120),Z1358,Z1358⟩,⟨Z2042,Z5519,Z2042,Z2042⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6802,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z594,Z4248,Z594,Z594⟩,⟨Z1460,Z4969,Z1460,Z1460⟩,⟨(R u45 Z2301 45),Z5696,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R (R Z7071 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7420 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1017,Z4515,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5249,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6233 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7555,(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),(R Z4746 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1906 109),(R Z5404 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),Z6596,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u106 Z501 106),Z4084,Z7809,(R u106 Z501 106)⟩,⟨Z1392,(R Z4863 u72 72),Z1392,Z1392⟩,⟨(R (R Z2082 u72 72) u120 120),Z5553,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3061 60),Z6845,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4318,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z4993,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5743 u120 120),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R u88 Z1034 88),Z4555,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1791 u39 39),Z5279,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R Z3974 u72 72),Z7609,Z300⟩,⟨(R u93 Z1281 93),(R Z4785 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,Z5437,Z1956,Z1956⟩,⟨Z2841,Z6692,Z2841,Z2841⟩⟩,⟨⟨Z539,Z4192,Z539,Z539⟩,⟨Z1412,Z4924,Z1412,Z1412⟩,⟨Z2189,Z5602,Z2189,Z2189⟩,⟨Z3202,Z6875,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4370,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5023,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5809,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3498,Z7209,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R (R Z7480 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),(R Z4608 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,Z5330,Z1831,Z1831⟩,⟨(R (R Z2676 u120 120) u124 124),Z6388,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4008 u72 72),Z7728,(R Z347 u72 72)⟩,⟨Z1333,(R Z4811 u72 72),Z1333,Z1333⟩,⟨(R u103 Z2012 103),(R Z5469 u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u60 Z2947 60),(R Z6778 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z559,Z4218,Z559,Z559⟩,⟨(R u60 Z1429 60),Z4947,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2231,Z5654,Z2231,Z2231⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z6941 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z936,(R Z4408 u120 120),Z936,Z936⟩,⟨(R u29 Z1564 29),Z5199,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z5996,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3534,(R (R Z7299 u16 16) u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7402 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z997,Z4471,Z997,Z997⟩,⟨Z1639,Z5229,Z1639,Z1639⟩,⟨(R u49 Z2532 49),Z6148,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3827,Z7517,(R Z189 u72 72)⟩,⟨(R Z1170 u24 24),(R Z4714 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1857,Z5368,Z1857,Z1857⟩,⟨Z2750,(R Z6532 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4058,Z7771,(R (R Z484 u14 14) u42 42)⟩,⟨Z1368,(R Z4840 u72 72),Z1368,Z1368⟩,⟨Z2046,Z5527,Z2046,Z2046⟩,⟨(R u63 Z3012 63),Z6810,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4266,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1465 u124 124),(R Z4975 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2318 109),Z5708,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R (R Z7079 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R Z7436 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),Z4531,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1733 u42 42),Z5256,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2587 49),Z6256,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z250,Z3875,Z7562,Z250⟩,⟨(R u88 Z1232 88),(R Z4769 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1936,Z5418,Z1936,Z1936⟩,⟨Z2787,Z6616,Z2787,Z2787⟩⟩,⟨⟨Z512,Z4097,Z7834,Z512⟩,⟨Z1396,(R Z4871 u72 72),Z1396,Z1396⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5572,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6850,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4328,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5000,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5757 u120 120),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3437,(R (R Z7189 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R (R Z7459 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R Z4574 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),Z5298,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R (R Z6333 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z306,(R Z3983 u72 72),(R Z7622 u64 64),Z306⟩,⟨Z1304,(R Z4794 u72 72),Z1304,Z1304⟩,⟨Z1966,Z5444,Z1966,Z1966⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6712 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z544,Z4198,Z544,Z544⟩,⟨Z1416,Z4931,Z1416,Z1416⟩,⟨(R Z2212 u44 44),Z5608,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3208 u110 110),(R Z6883 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z900,Z4379,Z900,Z900⟩,⟨(R u93 Z1530 93),Z5042,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2478 108),(R Z5858 u120 120),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3505,Z7251,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3769,(R (R Z7484 u16 16) u80 80),Z152⟩,⟨(R Z1121 u24 24),Z4675,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1840 u44 44),Z5340,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6412,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z366,(R Z4015 u72 72),Z7733,Z366⟩,⟨Z1343,(R Z4816 u72 72),Z1343,Z1343⟩,⟨(R u103 Z2019 103),Z5479,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2959 60),(R (R Z6783 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z563,Z4230,Z563,Z563⟩,⟨(R u60 Z1433 60),Z4953,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5661,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3319,Z6946,Z3319,Z3319⟩⟩,⟨⟨Z959,Z4426,Z959,Z959⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5206,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),Z6016,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3542,Z7307,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7318,(R u1 Z18 1)⟩,⟨Z979,Z4431,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5212,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z162,Z3799,Z7490,Z162⟩,⟨(R u88 Z1133 88),(R Z4680 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1845,Z5347,Z1845,Z1845⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4030 u72 72),Z7743,(R (R Z379 u16 16) u24 24)⟩,⟨Z1351,(R Z4824 u72 72),Z1351,Z1351⟩,⟨(R u103 Z2025 103),Z5501,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u106 Z2989 106),(R (R Z6790 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z573,Z4236,Z573,Z573⟩,⟨Z1444,Z4960,Z1444,Z1444⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5670,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3333,Z6955,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R (R Z7409 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1005,Z4489,Z1005,Z1005⟩,⟨(R Z1655 u80 80),Z5237,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),Z6192,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3832,(R Z7530 u64 64),Z194⟩,⟨(R u88 Z1177 88),(R Z4737 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z1862 108),(R Z5378 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2757,Z6560,Z2757,Z2757⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4072,(R Z7786 u64 64),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1381,(R Z4849 u72 72),Z1381,Z1381⟩,⟨(R Z2051 u39 39),Z5536,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6833,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4280,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1473 29),Z4982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z5719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,Z7085,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3660,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R u88 Z1026 88),Z4536,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u106 Z1749 106),(R Z5264 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2602 113),Z6288,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3880,Z7583,(R u78 Z281 78)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z4774 u72 72),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1946,Z5426,Z1946,Z1946⟩,⟨(R u63 Z2796 63),Z6660,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z519,(R Z4106 u120 120),(R Z7847 u64 64),Z519⟩,⟨Z1404,(R Z4892 u72 72),Z1404,Z1404⟩,⟨(R u106 Z2171 106),(R Z5582 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6860,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4347,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5008 u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2421 109),(R Z5779 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,(R (R Z7197 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R (R Z7465 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4598,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,(R Z5308 u120 120),Z1819,Z1819⟩,⟨(R u60 Z2645 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z340,(R Z3995 u72 72),Z7697,Z340⟩,⟨Z1321,(R Z4801 u72 72),Z1321,Z1321⟩,⟨(R Z1975 u110 110),Z5455,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2921 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z550,Z4206,Z550,Z550⟩,⟨(R u60 Z1422 60),Z4938,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2220 108),Z5638,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6932 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z920,Z4398,Z920,Z920⟩,⟨(R u93 Z1535 93),(R Z5052 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z5964,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3524,(R Z7271 u64 64),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7372,(R u65 Z22 65)⟩,⟨Z985,Z4447,Z985,Z985⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5218 u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2525 49),Z6072,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z166,Z3816,Z7496,Z166⟩,⟨Z1140,(R Z4693 u120 120),Z1140,Z1140⟩,⟨(R u108 Z1849 108),Z5357,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2736,Z6500,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4036 u72 72) u120 120),Z7757,(R u65 Z440 65)⟩,⟨Z1355,(R Z4829 u72 72),Z1355,Z1355⟩,⟨(R u103 Z2029 103),Z5512,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2999,Z6795,Z2999,Z2999⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4240 u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1451,Z4966,Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z5678,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,(R Z7067 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R (R Z7415 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z1014 u24 24),(R Z4498 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5245,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6216,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,Z7537,(R u65 Z226 65)⟩,⟨(R u88 Z1181 88),(R Z4741 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1871,(R Z5386 u120 120),Z1871,Z1871⟩,⟨Z2780,Z6584,Z2780,Z2780⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4078,Z7806,(R u106 (R u78 Z498 78) 106)⟩,⟨Z1389,(R (R Z4855 u72 72) u120 120),Z1389,Z1389⟩,⟨(R u103 Z2058 103),Z5546,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3051 u127 127),Z6840,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R Z4298 u120 120),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1478 29),Z4989,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2337 45),Z5738,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,(R Z7094 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R (R Z7448 u16 16) u80 80),Z88⟩,⟨Z1031,Z4546,Z1031,Z1031⟩,⟨Z1765,Z5272,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3884,Z7597,Z292⟩,⟨(R u29 Z1260 29),(R (R Z4780 u72 72) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1950,Z5432,Z1950,Z1950⟩,⟨(R u103 Z2829 103),Z6676,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,⟨Z1409,Z4921,Z1409,Z1409⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5594 u120 120),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6872,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4354 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5016,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5803 u120 120),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3493,Z7204,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R (R Z7476 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1102,Z4603,Z1102,Z1102⟩,⟨Z1825,Z5321,Z1825,Z1825⟩,⟨Z2651,Z6360,Z2651,Z2651⟩⟩,⟨⟨(R u103 Z344 103),(R Z4003 u72 72),Z7721,(R u103 Z344 103)⟩,⟨Z1328,(R Z4807 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2009 103),Z5462,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2934 113),Z6770,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z556,Z4214,Z556,Z556⟩,⟨(R u60 Z1426 60),Z4942,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2225 108),Z5645,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6937 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z932,Z4404,Z932,Z932⟩,⟨(R u29 Z1555 29),Z5196,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z5980,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3530,(R Z7286 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R (R Z7398 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z991,(R Z4454 u120 120),Z991,Z991⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5224,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z6096,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z183,Z3823,Z7512,Z183⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨Z1854,Z5363,Z1854,Z1854⟩,⟨Z2746,Z6520,Z2746,Z2746⟩⟩,⟨⟨(R Z455 u77 77),Z4054,(R Z7767 u64 64),(R Z455 u77 77)⟩,⟨Z1359,(R Z4836 u72 72),Z1359,Z1359⟩,⟨Z2043,Z5521,Z2043,Z2043⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6805 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z599,Z4254,Z599,Z599⟩,⟨(R Z1462 u124 124),Z4970,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2303 45),(R Z5698 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,(R (R Z7073 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R (R Z7421 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1018,Z4518,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5252,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7556 u64 64),(R u65 Z239 65)⟩,⟨Z1200,(R (R Z4747 u72 72) u120 120),Z1200,Z1200⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5406,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2784 u120 120),(R Z6600 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u78 Z502 78),Z4086,(R Z7811 u64 64),(R u78 Z502 78)⟩,⟨Z1393,(R (R Z4864 u72 72) u120 120),Z1393,Z1393⟩,⟨(R u45 Z2095 45),Z5554,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z3067 60),Z6846,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4322,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z4996,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z5745,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3432,(R Z7169 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R (R Z7453 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1035,Z4556,Z1035,Z1035⟩,⟨(R u103 Z1796 103),Z5280,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,(R Z3975 u72 72),Z7610,Z302⟩,⟨(R u93 Z1286 93),(R Z4789 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5438,Z1957,Z1957⟩,⟨Z2843,Z6696,Z2843,Z2843⟩⟩,⟨⟨Z541,Z4194,Z541,Z541⟩,⟨Z1413,Z4926,Z1413,Z1413⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨(R Z3205 u110 110),(R Z6877 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z883,Z4374,Z883,Z883⟩,⟨(R u93 Z1527 93),Z5024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5812 u120 120),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3500,Z7221,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R (R Z7481 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),Z4614,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1834,Z5331,Z1834,Z1834⟩,⟨(R Z2677 u120 120),Z6392,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,(R Z4011 u72 72),(R Z7729 u64 64),Z354⟩,⟨Z1335,(R Z4813 u72 72),Z1335,Z1335⟩,⟨(R u103 Z2013 103),Z5471,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z2950 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z560,Z4219,Z560,Z560⟩,⟨Z1430,(R Z4948 u120 120),Z1430,Z1430⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6943 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z941,Z4414,Z941,Z941⟩,⟨(R u29 Z1565 29),Z5202,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6000,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3536,(R (R Z7302 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7403 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z998,Z4472,Z998,Z998⟩,⟨(R u88 Z1641 88),Z5230,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2549 113),Z6152,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3828,Z7520,(R Z190 u72 72)⟩,⟨(R Z1171 u24 24),(R Z4716 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1858 108),Z5371,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2751,Z6536,Z2751,Z2751⟩⟩,⟨⟨(R u78 Z486 78),Z4062,Z7772,(R u78 Z486 78)⟩,⟨Z1369,(R Z4843 u72 72),Z1369,Z1369⟩,⟨Z2047,(R Z5528 u120 120),Z2047,Z2047⟩,⟨(R u63 Z3018 63),Z6812,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4270,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1468 29),Z4977,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z5711,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3388,(R (R Z7080 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R (R Z7438 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u88 Z1022 88),Z4532,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1734 u42 42),Z5258,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2588 49),Z6260,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z259,Z3876,Z7564,Z259⟩,⟨(R u88 Z1238 88),(R Z4770 u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1937,Z5419,Z1937,Z1937⟩,⟨(R u63 Z2789 63),Z6620,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z513,Z4099,(R Z7836 u64 64),Z513⟩,⟨Z1400,(R (R Z4872 u72 72) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2122 109),(R Z5573 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6853,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4329,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),Z5002,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z5759,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,(R (R Z7191 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),(R Z4576 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1809 103),(R Z5299 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2633 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z308,(R Z3984 u72 72),(R Z7629 u64 64),Z308⟩,⟨Z1307,(R (R Z4795 u72 72) u120 120),Z1307,Z1307⟩,⟨Z1969,Z5448,Z1969,Z1969⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6716 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z545,Z4199,Z545,Z545⟩,⟨(R u60 Z1417 60),Z4932,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2214 u44 44),Z5612,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3209 u110 110),(R (R Z6886 u16 16) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z904,Z4380,Z904,Z904⟩,⟨(R u93 Z1531 93),(R Z5043 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z5864 u120 120),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3506,Z7259,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3773,(R (R (R Z7485 u16 16) u64 64) u80 80),Z158⟩,⟨(R u88 Z1122 88),Z4676,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1841,Z5341,Z1841,Z1841⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4016 u72 72),Z7735,(R (R Z374 u16 16) u24 24)⟩,⟨Z1344,(R Z4817 u72 72),Z1344,Z1344⟩,⟨(R u103 Z2021 103),Z5494,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2961 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z564,Z4231,Z564,Z564⟩,⟨Z1434,Z4954,Z1434,Z1434⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5663,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3320,Z6948,Z3320,Z3320⟩⟩,⟨⟨Z960,Z4427,Z960,Z960⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5208,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3560,Z7309,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32941 ok32941)
