import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s30332 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440973) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 131953475846196) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 1107970730551590934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 8560117993903508357140) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187370117) (lf 10940022812) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719405) (lf 774704903452196892) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285601153036) (lf 140749300785200) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946225) (lf 9076843009546522525732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838921751) (lf 1144000075715338268) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 8855355988668131672116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 140753058881640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 8560172056890246201400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 237593) (lf 117660831105108) (lf 237593) (lf 237593)) (node (lf 2056347) (lf 747682759690207244) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 8560181037701221892104) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 1153055660595642472) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 139650862661696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 1130531060825522212) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 8560081966206000955414) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797112474035109892) (lf 13423370312) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1080969475564880044) (lf 8855301932278463594524) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1826959) (lf 1130538758749208632) (lf 1826959) (lf 1826959)) (node (lf 141303419363505) (lf 8707691956389057855526) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910037) (lf 864786796906020910) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 1144019866924777536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 140754334695542) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693418338057388088) (lf 1153051259327840312) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 738675560569667598) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 8707502790911056789516) (lf 15101321433) (lf 15101321433)) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 123159664394326) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1130511269750145062) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 7527172396562072010796) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 140750642962500) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1153052357631524902) (lf 16577880275) (lf 16577880275))) (node (node (lf 84122774184073) (lf 1144014371850010678) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 698139315229851656) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (node (lf 14093884494345342271550) (lf 1153049061109858372) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120685952352403462) (lf 117658213859356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 792718756500865044) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 8781695091172493295628) (lf 1892515) (lf 1892515)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 97318524510375) (lf 8264961083723387158552) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906121) (lf 828759098861748272) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 7231952429390097743908) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 1144021517937393688) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 7379517383576880857140) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1130533263338471512) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 8560262124484747264048) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 918844280247222339) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 1130522262853320712) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 7231916385199915925512) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 8707908156658962727000) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 3825524745) (lf 100067235512366) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231151792) (lf 140747891441684) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 8560262105793049591822) (lf 15906709733) (lf 15906709733)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 112162400469046) (lf 15772016811) (lf 15772016811)) (node (lf 1026930679425286276) (lf 747687708499165220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 8560262109091584475156) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803497552822404) (lf 13087637548) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583703087) (lf 6715425576528734748700) (lf 7583703087) (lf 7583703087)) (node (lf 13758980237) (lf 891813891691561016) (lf 13758980237) (lf 13758980237)) (node (lf 13577312605488510992432) (lf 9076897052742051069988) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 100615582834823) (lf 819749701120606252) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 1144013269855010868) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1099008061853302892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913369) (lf 8560181064089500958776) (lf 7986913369) (lf 7986913369))) (node (node (lf 794649) (lf 139646433132611) (lf 794649) (lf 794649)) (node (lf 4362575917) (lf 891797947766325260) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 8707836055084459556872) (lf 794719) (lf 794719)) (node (lf 3162383) (lf 9076897092324469669996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 123158724870216) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 1130534359360454692) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 1153029266813255702) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049477) (lf 1335380) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 918820091528314908) (lf 3691421747) (lf 3691421747)) (node (lf 1679561) (lf 972885282054144068) (lf 1679561) (lf 1679561)) (node (lf 132507057856689) (lf 7305793449980110340134) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 878307492533633076) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 963880277192114248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 8559928836122088685576) (lf 5973286937) (lf 5973286937)) (node (lf 2056427) (lf 7969885260326791331908) (lf 2056427) (lf 2056427))) (node (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 882790748645785614) (lf 4362592303) (lf 4362592303)) (node (lf 17248821465) (lf 7969732107153134878732) (lf 17248821465) (lf 17248821465)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 139653010145376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906183) (lf 1130522264866586662) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315497005) (lf 8560036937906308562980) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 963864884029325356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 1044943975603830854) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 8560118009296671146032) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507017) (lf 918841539252813888) (lf 119307280507017) (lf 119307280507017)) (node (lf 466969) (lf 1130493675550572552) (lf 466969) (lf 466969)) (node (lf 1558297154291384394) (lf 8707601867903835865096) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304358887647) (lf 1153055658179723332) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 819750800901554310) (lf 95669054717996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592313) (lf 891797948303196180) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 6125057700878335901710) (lf 1990851) (lf 1990851)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 864774696976515096) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 891809493645049904) (lf 1679563) (lf 1679563)) (node (lf 132507192090799) (lf 8707691955289546227748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 864780749122306076) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 8264961099116549947444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1130537661385048152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 8707908134668730171440) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093878285) (lf 963880277192015939) (lf 4093878285) (lf 4093878285)) (node (lf 1548459) (lf 1130533257969762312) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 9002803816279254106120) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 9003074076237361938520) (lf 3219847) (lf 3219847))) (node (node (lf 3288637449) (lf 11677630510) (lf 3288637449) (lf 3288637449)) (node (lf 581699) (lf 1130494776001740822) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9076897040647423164430) (lf 16443613413) (lf 16443613413)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736542807803314182) (lf 828752501791981604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1153051256911921172) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 12215148598) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 7084369465202851627036) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 1044936279022436408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 8560081975002093977638) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 918841537910636588) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 8855337975369133785142) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 140754334613612) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986683961) (lf 9002983986652628320312) (lf 7986683961) (lf 7986683961))) (node (node (lf 303139) (lf 1080987063388209219) (lf 303139) (lf 303139)) (node (lf 499765) (lf 1062934733606715404) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 9076842994153359736840) (lf 15101321431) (lf 15101321431)) (lf 3195157))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 117661435084876) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 1130538757407031332) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582792) (lf 9002983967960930648086) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 774704907278172292) (lf 14362894422) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 1974473) (lf 1062957274601717828) (lf 1974473) (lf 1974473)) (node (lf 17248952553) (lf 8781623047872106397734) (lf 17248952553) (lf 17248952553))) (node (node (lf 3825410069) (lf 963877534721294388) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 1080976068271833164) (lf 3825655861) (lf 3825655861)) (node (lf 119311441666201) (lf 7969660047360073564168) (lf 119311441666201) (lf 119311441666201)) (node (lf 208914994659388) (lf 8560262135479863541828) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 125906229436549) (lf 94568469331996) (lf 125906229436549) (lf 125906229436549)) (node (lf 516151) (lf 1062934733740933134) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 7969786150348663422988) (lf 1892581) (lf 1892581)) (lf 3375405))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 7084252369413516525592) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 1130533259983028262) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 1153012775078117412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 864780748853870616) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 8855446056262632734764) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 1130534361642156102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564565) (lf 1153022671488221232) (lf 7852564565) (lf 7852564565))) (node (node (lf 119309428007061) (lf 963875884313002048) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 1130500272620437512) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 6494001586253917896712) (lf 2056413) (lf 2056413)) (node (lf 141304358904033) (lf 1153040265150922822) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322024707295297670) (lf 109962706092076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744825) (lf 1044920335634071572) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1153012773601722382) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 7896107267041817853976) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 1044931880975925296) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 8560172045895129923620) (lf 16175194287) (lf 16175194287))) (node (node (lf 702645114753925252) (lf 85767544659996) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772698647) (lf 8265006135112823734324) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1062977065811017832) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 9076861030542101807152) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990878240020267148) (lf 112155823800387) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 1130537656016338952) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 8707691939896383438856) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 9076897081329353392216) (lf 3416479) (lf 3416479))) (node (node (lf 7046733833) (lf 139649654702126) (lf 7046733833) (lf 7046733833)) (node (lf 1630403) (lf 891797948437413910) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 7231862348601457147924) (lf 16443547813) (lf 16443547813)) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 12885590080) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 1130512369127571492) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 8560036930209727168534) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607919) (lf 7527136358968959959068) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827015) (lf 1071957876786708536) (lf 1827015) (lf 1827015)) (node (lf 141303419363561) (lf 7231952430489609371686) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026202252887867526) (lf 1080971124496269356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 900825484228100160) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401625) (lf 1130538762373087342) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 9076843020541638803512) (lf 7047159865) (lf 7047159865))) (node (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 140747891376140) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1153051256106614792) (lf 17114587351) (lf 17114587351)) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 14362001492) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101460469257547055112) (lf 1130500274633703462) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726091) (lf 9076843001849941131286) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707908) (lf 16107462768) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 8855247897879028072492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16175079625) (lf 1098986071620747332) (lf 16175079625) (lf 16175079625)) (node (lf 1990771) (lf 9076843010646034153510) (lf 1990771) (lf 1990771))) (node (node (lf 3825410057) (lf 900819991971561526) (lf 3825410057) (lf 3825410057)) (node (lf 4362543159) (lf 698134917183275016) (lf 4362543159) (lf 4362543159)) (node (lf 119311374549144) (lf 8559964864919107715080) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884563640414) (lf 8707908145663846449220) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1026919682161262724) (lf 105563585773596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1040447) (lf 698140415546802196) (lf 1040447) (lf 1040447)) (node (lf 1876131) (lf 8560172032700990390284) (lf 1876131) (lf 1876131)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 8855139800492854706200) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 1130537658029604902) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 8707655926492527198244) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46732801187861) (lf 963853888912908312) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 7896026214343152943150) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400518164) (lf 140754334302278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706416615604) (lf 1153029268558086192) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 972878684850667668) (lf 1008913531800387648) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532881048) (lf 1130511267736879112) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 8707610875103090622472) (lf 1826971) (lf 1826971)) (node (lf 141304291786976) (lf 1153049061244076102) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 7046750245) (lf 123156845821996) (lf 7046750245) (lf 7046750245)) (node (lf 141300197728433) (lf 1130534358286712852) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 7969876223440722624526) (lf 7315693637) (lf 7315693637)) (lf 3440961))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651726) (lf 9372026936926361485336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 1098975076504469552) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 8560262117887677497380) (lf 17114718383) (lf 17114718383))) (node (node (lf 810733705035423876) (lf 1008895937198424092) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65424633258007) (lf 8265042163909842763828) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 1099005862830047336) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 1153055656837546032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 188431) (lf 1080976073842098252) (lf 188431) (lf 188431)) (node (lf 1466523) (lf 140754333794312) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 9076861061328427384936) (lf 3547567) (lf 3547567))) (node (node (lf 7046897673) (lf 112162266251316) (lf 7046897673) (lf 7046897673)) (node (lf 46734412161093) (lf 1130531059885998102) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1153018271562596372) (lf 7449944167) (lf 7449944167)) (lf 3424585))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878649893058) (lf 1130538756467507222) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927719) (lf 8707691946493453205524) (lf 7449927719) (lf 7449927719))) (node (node (lf 83572078723204) (lf 10469531676) (lf 83572078723204) (lf 83572078723204)) (node (lf 35737416622125) (lf 7895981168451274506268) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 140754334122032) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913457) (lf 1153049058962374692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546404981246148614) (lf 783720904101576748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 9371864822732938641460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 140754334580840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050110474928310) (lf 9002893914660080746552) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 532509) (lf 123151745450051) (lf 532509) (lf 532509)) (node (lf 9224227824150015983770) (lf 792718755963994124) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123160135041180) (lf 8707754990291166740488) (lf 123160135041180) (lf 123160135041180)) (node (lf 3326217) (lf 1153056760107286632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 112163608428616) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 1062939682415673380) (lf 48933166964805) (lf 48933166964805)) (node (lf 925801) (lf 9076590800270807924758) (lf 925801) (lf 925801))) (node (node (lf 9887797121270128132100) (lf 13691543628) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131954281685166) (lf 9371810766343270563868) (lf 131954281685166) (lf 131954281685166)) (node (lf 1958031) (lf 140754334187576) (lf 1958031) (lf 1958031)) (node (lf 16175194289) (lf 9002839861568947552294) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 1144009973803499566) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 9372026958916594040896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 6051171642093026263048) (lf 5973385241) (lf 5973385241)) (node (lf 1693417238545760312) (lf 9076897063737167347768) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3557138469) (lf 109961363914776) (lf 3557138469) (lf 3557138469)) (node (lf 12684992669) (lf 747682759824424974) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 8707538819708075819020) (lf 17248821471) (lf 17248821471)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 131955757547606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270279) (lf 891803996086911014) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 6789149506826970382372) (lf 7584194637) (lf 7584194637))) (node (node (lf 95667109314694) (lf 17047249022) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987297813) (lf 918828887621337132) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 140754334285892) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 9076897053841562697766) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 1144014369366499382) (lf 101715094462613) (lf 101715094462613)) (node (lf 466997) (lf 698140414741495816) (lf 466997) (lf 466997)) (node (lf 778323) (lf 6789140484234552836104) (lf 778323) (lf 778323)) (node (lf 141304358953199) (lf 9003074065242245660740) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059360903) (lf 123155772080156) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 828747553519894548) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 9003056020057410568204) (lf 1990891) (lf 1990891)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221931) (lf 9371765728147973521432) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262138234951729288) (lf 1130504673351368752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574827) (lf 7305739405685070168100) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516071190675) (lf 774708756574732316) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7527091336166825705524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1071975468972752984) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800691) (lf 8707836077074692112432) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 1414164371881738282) (lf 1044920334828765192) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1663131) (lf 7969786148149640167432) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 9003056061838852423768) (lf 3162371) (lf 3162371))) (node (node (lf 7046897703) (lf 105564793733166) (lf 7046897703) (lf 7046897703)) (node (lf 1153027620231119024) (lf 140754333892628) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 8707908115977032499214) (lf 16443580645) (lf 16443580645)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 12214501430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026932878448541828) (lf 1130494776941264932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 8707836061681529323540) (lf 16577798375) (lf 16577798375))) (node (node (lf 109961364447366) (lf 11678277678) (lf 109961364447366) (lf 109961364447366)) (node (lf 62126769446959) (lf 7379508363183486566428) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480325) (lf 1130512370469748792) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171696) (lf 1153055656032239652) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118207768879239) (lf 864785697394393132) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 9371954894725486215220) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1130537662727225452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913337) (lf 9002902921859335503928) (lf 7986913337) (lf 7986913337))) (node (node (lf 794689) (lf 139651063988308) (lf 794689) (lf 794689)) (node (lf 532541) (lf 1130512367516958732) (lf 532541) (lf 532541)) (node (lf 8523604055) (lf 1153040260990173192) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 1153055660864077932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 131954818023496) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964745) (lf 1098968479434702884) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582820) (lf 8560181045397803286550) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112710479093893) (lf 688195) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187603) (lf 1144000075715477532) (lf 3557187603) (lf 3557187603)) (node (lf 1843405) (lf 1130522266879852612) (lf 1843405) (lf 1843405)) (node (lf 17248952557) (lf 7969885243834116915238) (lf 17248952557) (lf 17248952557))) (node (node (lf 31337759301641) (lf 98966985932852) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 1080973869248577608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 8707502788712033533960) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852630077) (lf 8560181070686570725444) (lf 7852630077) (lf 7852630077))) (node (node (lf 88255274414894044026257412) (lf 123155503644696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532543) (lf 972862741193359374) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 8560027917512914272268) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 139654083887216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 1044926383417786406) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 8707610890496253411364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 783715955561054232) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 1008900880974118956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1130531063107223622) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679253) (lf 8707691961886615994416) (lf 7852679253) (lf 7852679253))) (node (node (lf 119309428007063) (lf 105564055699520) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719541) (lf 747682759421771784) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 8781388844198808289288) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 8560262136579375169606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981531652258) (lf 98967589650476) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362575921) (lf 1130512368053829652) (lf 4362575921) (lf 4362575921)) (node (lf 1990819) (lf 6493992582353198022670) (lf 1990819) (lf 1990819)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 7896071238244798824472) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772262603) (lf 1130512369932877872) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058031) (lf 9002839860469435924516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190661) (lf 878307490923020316) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 7379562419573154644020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 1130538760896692312) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 9003056039848619868208) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020038557708) (lf 1080973869248479299) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1548443) (lf 1071941932593037320) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 1153018270757289992) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 9076861052532334362712) (lf 3260675) (lf 3260675))) (node (node (lf 7046832165) (lf 117659421818926) (lf 7046832165) (lf 7046832165)) (node (lf 614467) (lf 792718756635082774) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 7969669061156398088212) (lf 15906676933) (lf 15906676933)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 139650191573046) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 1130504672546062372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 8560027923010472411158) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 7583834161) (lf 7379517370382741323804) (lf 7583834161) (lf 7583834161)) (node (lf 1663175) (lf 1130531062167699512) (lf 1663175) (lf 1663175)) (node (lf 141303419363565) (lf 9002803832771928522790) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 819738705199775878) (lf 963864884028997667) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669479) (lf 8265105215404137693238) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1099009161364930670) (lf 5973401685) (lf 5973401685)) (node (lf 7852597337) (lf 9076770962947600744504) (lf 7852597337) (lf 7852597337))) (node (node (lf 319523) (lf 1144037459110920259) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 1071941932861472780) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1153049057083326472) (lf 1843423) (lf 1843423)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 123158993305676) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 140748495478820) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033566408) (lf 9076770944255903072278) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 918820095354028164) (lf 15033720928) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308936883) (lf 810742496564248620) (lf 16308936883) (lf 16308936883)) (node (lf 1974497) (lf 1130533261996294212) (lf 1974497) (lf 1974497)) (node (lf 141303419314353) (lf 9076770953051996094502) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972893717) (lf 1144013272338382900) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813337) (lf 8855446073854818779212) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622395033) (lf 8707529810309797806088) (lf 123709622395033) (lf 123709622395033)) (node (lf 208914457788476) (lf 8707836088069808390212) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 810742502000967812) (lf 95667980976156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341879) (lf 1071941932995690510) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 9002803818478277361676) (lf 1925349) (lf 1925349)) (lf 3457325))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 7379400274593406222360) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 1071947981182058534) (lf 13490495625) (lf 13490495625)) (node (lf 132507057627309) (lf 6789194542823244169252) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 7379508373079091216430) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 1130537660177088582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 7305793455477668479024) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007049) (lf 963875879145463872) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897460) (lf 828747552714588168) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 6789149491433807593480) (lf 1810587) (lf 1810587)) (node (lf 141304358904001) (lf 8707908146763358076998) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3288653861) (lf 112161729380396) (lf 3288653861) (lf 3288653861)) (node (lf 141300197744817) (lf 1130531059751780372) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 8560081961807954444302) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 7010555477762724118670) (lf 963853888913047576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 1130531061630828592) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718443) (lf 7969885242734605287460) (lf 17114718443) (lf 17114718443))) (node (node (lf 810733705035423890) (lf 107212853379100) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424767508519) (lf 9371810779537410097204) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 1130533264412213352) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310323415) (lf 1153051258790969392) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990895282651873428) (lf 112163272949836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 1107970729612066824) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 9002839845076273135624) (lf 761941) (lf 761941)) (node (lf 3449251) (lf 1153055659521900632) (lf 3449251) (lf 3449251))) (node (node (lf 3825606665) (lf 100067638165556) (lf 3825606665) (lf 3825606665)) (node (lf 1663171) (lf 972862741730230294) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 7969732111551181389844) (lf 15369543845) (lf 15369543845)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 117660629778496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 972867689868099620) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 9076545764274534137878) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 13422362659) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 864776895999770652) (lf 132504104607917) (lf 132504104607917)) (node (lf 1958087) (lf 1130534360702631992) (lf 1958087) (lf 1958087)) (node (lf 16175194345) (lf 7305739406784581795878) (lf 16175194345) (lf 16175194345))) (node (node (lf 963870386017198214) (lf 1144008874291871788) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 918839882737614912) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1130538762775740532) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862825560) (lf 1153049060304551992) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 140754333827084) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 9076897037348888281096) (lf 2089183) (lf 2089183)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 15033172052) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532535098123517960) (lf 828753601303609382) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726059) (lf 1153049058022850582) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 7527136367765052981292) (lf 1482805) (lf 1482805)) (node (lf 131956429390024) (lf 1130537660042870852) (lf 131956429390024) (lf 131956429390024)) (node (lf 7986913395) (lf 1153049059096592422) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972893705) (lf 900827140072210486) (lf 5972893705) (lf 5972893705)) (node (lf 466999) (lf 1130480481410842632) (lf 466999) (lf 466999)) (node (lf 123159866572952) (lf 8707538817509052563464) (lf 123159866572952) (lf 123159866572952)) (node (lf 1720444884563640382) (lf 8781695121958818873412) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8412526040113556504708) (lf 109961632350236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 738675560972320788) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 8560181039900245147660) (lf 1925351) (lf 1925351)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 9371648634557661675544) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638143177) (lf 1130538757541249062) (lf 15638143177) (lf 15638143177)) (node (lf 8855504637150434525356) (lf 9002803831672416895012) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83418980732527781374738436) (lf 1008913529116033048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 900815588623450158) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1044953871208480856) (lf 1761367) (lf 1761367)) (node (lf 16443654324) (lf 7969885249331675054128) (lf 16443654324) (lf 16443654324))) (node (node (lf 972878684850667656) (lf 1080969474624847936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499763) (lf 891797947497889800) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 9002758780282980319240) (lf 1728715) (lf 1728715)) (node (lf 141304291786944) (lf 9076861042636729712710) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 3825606695) (lf 131952938975276) (lf 3825606695) (lf 3825606695)) (node (lf 141300197695665) (lf 1130537656821645332) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 8560172033800502018062) (lf 7315693605) (lf 7315693605)) (lf 3522881))) (node (node (node (lf 4899151881) (lf 10200834072) (lf 4899151881) (lf 4899151881)) (node (lf 8781505959783715618958) (lf 6641602571436743295004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285601153092) (lf 1130537658700693552) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9372026984762366017710) (lf 8707836070477622345764) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 1008892084880957468) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 8855337974269622157364) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1130537662458789992) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280365782) (lf 1153056756349190192) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 778255) (lf 1144026463994478659) (lf 778255) (lf 778255)) (node (lf 2056371) (lf 698139315498287116) (lf 2056371) (lf 2056371)) (node (lf 761885) (lf 8707745983091911983112) (lf 761885) (lf 761885)) (node (lf 3383707) (lf 1153051262549065832) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 12080283700) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 1062934734277804054) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 7231952420594004721684) (lf 7047274567) (lf 7047274567)) (lf 3457353))))) (node (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 15772000427) (lf 105565330604086) (lf 15772000427) (lf 15772000427)) (node (lf 918844288368394372) (lf 140747891458070) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798663) (lf 8560172037099036901396) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803497552822404) (lf 13087506460) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62125695688749) (lf 8264916049926136627228) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285601103884) (lf 882806692436803640) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722695729) (lf 9003074047650059616292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615582834835) (lf 878297596391964716) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 1008905279020630068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1071986464089030764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 9076680890955053170744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 794653) (lf 123158389325908) (lf 794653) (lf 794653)) (node (lf 1548349) (lf 828747552983023628) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1153030365385375752) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 9076870070726705397868) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 13422461000) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 1130533259848810532) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1153018271696814102) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049483) (lf 13690830915) (lf 95118293049483) (lf 95118293049483)) (node (lf 131954281685164) (lf 900805693018800156) (lf 131954281685164) (lf 131954281685164)) (node (lf 16040648847) (lf 891820488761327684) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 9076626837863919976486) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945346069) (lf 819754099167117364) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 918844280784126024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 6124958618387998687240) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 1153055657374416952) (lf 2089211) (lf 2089211))) (node (node (lf 3557072901) (lf 112160387203096) (lf 3557072901) (lf 3557072901)) (node (lf 1564735) (lf 792718756098211854) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 6789140486433576091660) (lf 15101305049) (lf 15101305049)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 1130512369261789222) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 7305658340891777351716) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 702645109250031640) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 7896125292435443646508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089988771729391762) (lf 972886381565771846) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 1153055656166457382) (lf 16309182643) (lf 16309182643))) (node (node (lf 119307280507029) (lf 900827140743299136) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 1130485978969063432) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 7969732104954111623176) (lf 778315) (lf 778315)) (node (lf 141304358953183) (lf 9076861041537218084932) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 1130504671472320532) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 9076861010750892507148) (lf 1925315) (lf 1925315)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155303) (lf 7379562404179991855128) (lf 105015240155303) (lf 105015240155303)) (node (lf 7181279307) (lf 882802294390292528) (lf 7181279307) (lf 7181279307)) (node (lf 69826572574767) (lf 7969822192339821985828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626131) (lf 774704902311346204) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 819754093865517108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1130534362850115672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 9076770958549554233392) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 109956800512067) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 1130531058946473992) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 8560081958509419560968) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 9076843038133824847960) (lf 3187075) (lf 3187075))) (node (node (lf 7046750217) (lf 109962840309806) (lf 7046750217) (lf 7046750217)) (node (lf 1153027620096901296) (lf 738675561106538518) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 9076861011850404134926) (lf 15638241477) (lf 15638241477)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 792723704772952100) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 9003056024455457079316) (lf 15638257863) (lf 15638257863))) (node (node (lf 109961364447364) (lf 13087653934) (lf 109961364447364) (lf 109961364447364)) (node (lf 4362477613) (lf 810733700471226396) (lf 4362477613) (lf 4362477613)) (node (lf 13758931085) (lf 972878684984377400) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662138928) (lf 6789194543922755797030) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 118209782161559) (lf 918828887084204067) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1108015261108060268) (lf 1777753) (lf 1777753)) (node (lf 7986815065) (lf 8560262128882793775160) (lf 7986815065) (lf 7986815065))) (node (node (lf 6510092313) (lf 1080981565829988419) (lf 6510092313) (lf 6510092313)) (node (lf 4094074925) (lf 1044920335097200652) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 8707908112678497615880) (lf 778327) (lf 778327)) (node (lf 3244303) (lf 1153056760375722092) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 139651399532616) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 1130537657895387172) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 1153030366324899862) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835717) (lf 1597524) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717953587) (lf 6641611587432091074604) (lf 7717953587) (lf 7717953587)) (node (lf 1974477) (lf 1044942876092203076) (lf 1974477) (lf 1974477)) (node (lf 141303419347121) (lf 8560181054193896308774) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 48929945346057) (lf 107214463991860) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 8855446071655795523656) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 5534689829625983565832) (lf 123709622509769) (lf 123709622509769)) (node (lf 208914994790492) (lf 8707755023276515573828) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 99517413499013) (lf 131951596797976) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 1044920335231418382) (lf 8523358271) (lf 8523358271)) (node (lf 843811) (lf 9002749775282748817420) (lf 843811) (lf 843811)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 6346382606463792283672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 1130531060959739942) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 9002758795676143108132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 878300893584719896) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 1080958476085788716) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1062958374113345606) (lf 64327135043605) (lf 64327135043605)) (node (lf 958549) (lf 9002839867066505691184) (lf 958549) (lf 958549))) (node (node (lf 101715094446217) (lf 105558753960000) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 1130494775062216712) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 9002749773083725561864) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 8707836089169320017990) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035923583015338118) (lf 100067101294636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806208975238779568176) (lf 972862741596012564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 6494001589552452780046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 972874286937866288) (lf 1925323) (lf 1925323)) (node (lf 17114734831) (lf 9076626836764408348708) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339626117) (lf 900805692213452828) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 7527136372163099492404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 140751985139800) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260727) (lf 9076843016143592292400) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 121506572181645) (lf 1080973874818842696) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 1130534357481406472) (lf 2056381) (lf 2056381)) (node (lf 794717) (lf 7969822176946659196936) (lf 794717) (lf 794717)) (node (lf 3326211) (lf 1153051261475323992) (lf 3326211) (lf 3326211))) (node (node (lf 3825508361) (lf 123156980039726) (lf 3825508361) (lf 3825508361)) (node (lf 680003) (lf 828747553654112278) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8707538824106122330132) (lf 15906676901) (lf 15906676901)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 109964048269376) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504384708614) (lf 882795697320525860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 9076536757075279380502) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783085) (lf 819740899725983772) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958091) (lf 1062950677531951160) (lf 1958091) (lf 1958091)) (node (lf 16175194349) (lf 9076590809066900946982) (lf 16175194349) (lf 16175194349))) (node (node (lf 963853893275631750) (lf 1008900880973979692) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669463) (lf 8855401025763917086774) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 1130537662861443182) (lf 6510288983) (lf 6510288983)) (node (lf 7852597305) (lf 8707908139066776682552) (lf 7852597305) (lf 7852597305))) (node (node (lf 352291) (lf 1144046255204073539) (lf 352291) (lf 352291)) (node (lf 499757) (lf 1098963530625744908) (lf 499757) (lf 499757)) (node (lf 17114603743) (lf 9003074032256896827400) (lf 17114603743) (lf 17114603743)) (lf 3162391))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 131955086458956) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745161) (lf 140754334023716) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 1153040261929697302) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 15033172035) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 7896017206044386557996) (lf 12282388627) (lf 12282388627)) (node (lf 15101173961) (lf 1071964473856475204) (lf 15101173961) (lf 15101173961)) (node (lf 16175145137) (lf 8707908129171172032550) (lf 16175145137) (lf 16175145137))) (node (node (lf 48929945329673) (lf 1144021519816441908) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 1144046255204073556) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 1153002877594271752) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711431637323710524) (lf 9002983993249698086980) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1026919682631049378) (lf 98966515908636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 516143) (lf 1130534357884059662) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 8560117989505461846028) (lf 1990885) (lf 1990885)) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 702645110390882328) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 1130534359494672422) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307497500845) (lf 7969786163542802956324) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190542357) (lf 83568521404440) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 810743596075876398) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974708232082422267924) (lf 1130538759688732742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852433461) (lf 7969876242132420296752) (lf 7852433461) (lf 7852433461))) (node (node (lf 828746454143238280) (lf 1008911880586788928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717040857240) (lf 1130504670667014152) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 7969741112153366380552) (lf 1827027) (lf 1827027)) (node (lf 141304358772929) (lf 9003056051943247773766) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825524773) (lf 11543412780) (lf 3825524773) (lf 3825524773)) (node (lf 106115557171377) (lf 1062934734143586324) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 1153018271159943182) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651750) (lf 1143997876692221976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 1062946279485440048) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 8560181053094384680996) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 963856087935901724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508503) (lf 7527172400960118521908) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 1071984265065775208) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323383) (lf 9076870037741356564528) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 990895282651873420) (lf 963882476215304259) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 1130538755527983112) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1153056759033544792) (lf 3482023) (lf 3482023))) (node (node (lf 7046897713) (lf 105565196386356) (lf 7046897713) (lf 7046897713)) (node (lf 1728707) (lf 1130522263792844822) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 8560027921910960783380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 123158187999296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 1130522264732368932) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 1153012774138593302) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 13423108168) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 7896071240443822080028) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1630351) (lf 1098979474550980664) (lf 1630351) (lf 1630351)) (node (lf 132507192074417) (lf 7969822193439333613606) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870385950048390) (lf 810743601377476654) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 963875879145603136) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 140753864188020) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825528) (lf 9003074058645175894072) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 698139315632504846) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1153055654153191432) (lf 1843297) (lf 1843297)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 16107044948) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512069) (lf 1130504672680280102) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 9076861016248450646038) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997189164187654) (lf 16107724912) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339638464533) (lf 8265006130714777223212) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1107993270875504708) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 9076861025044543668262) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155865) (lf 963870386754863158) (lf 5973155865) (lf 5973155865)) (node (lf 3825655833) (lf 698136016694919176) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 1153003977105915912) (lf 778333) (lf 778333)) (node (lf 1720444884563509310) (lf 9003056050843736145988) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1368103) (lf 112160655638556) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 747682760227078164) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 8560262104693537964044) (lf 1990887) (lf 1990887)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 7084324427007554584600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564270217) (lf 140748629696550) (lf 14564270217) (lf 14564270217)) (node (lf 1080994218401956012) (lf 9076590807967389319204) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 83418980840614172431630340) (lf 1144003925751349272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 8265042160611307880494) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1130531064315183192) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 8560181059691454447664) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 972878684850651272) (lf 1144019869408149568) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499755) (lf 1130512367248523272) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1153012773199069192) (lf 2056403) (lf 2056403)) (node (lf 141304291655872) (lf 1153051260267364422) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 3288653833) (lf 139649520484396) (lf 3288653833) (lf 3288653833)) (node (lf 869299194305118384) (lf 1107970730417373204) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 7969885230639977381902) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 9740205143286557491204) (lf 10939990040) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 7084324429206577840156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249052438445024641036) (lf 1107982275759226928) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974385) (lf 8707908128071660404772) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 1008913529384468508) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 9371846808334429126708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 1108013062084804712) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280365750) (lf 7305793459875714990136) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 4228046863) (lf 117653516222499) (lf 4228046863) (lf 4228046863)) (node (lf 1400987) (lf 698140415009931276) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1153029265873731592) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 1153052362060709992) (lf 3178761) (lf 3178761))) (node (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 1071941933532561430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 7305739396888977145876) (lf 7047274535) (lf 7047274535)) (lf 3375437))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 109963377180726) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 140754333909014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 8560181044298291658772) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 11544059948) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477615) (lf 8855211860285916020764) (lf 4362477615) (lf 4362477615)) (node (lf 13758980293) (lf 1130511270958104632) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662171752) (lf 9076861023945032040484) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118207768879251) (lf 810742501865848876) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 1080962874132299828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1130534364192292972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913385) (lf 7969885253729721565240) (lf 7986913385) (lf 7986913385))) (node (node (lf 532505) (lf 131948912214083) (lf 532505) (lf 532505)) (node (lf 4362575925) (lf 882790748511567884) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 8560262102494514708488) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 1153052362329145452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 117661166649416) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 1071946881670430756) (lf 40136939708425) (lf 40136939708425)) (node (lf 860233) (lf 9076626829067826954262) (lf 860233) (lf 860233))) (node (node (lf 112710479093899) (lf 13691805772) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 8855337961075482624028) (lf 1466419) (lf 1466419)) (node (lf 1071978770662473870) (lf 1130512371275055172) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177961) (lf 1153022670817132582) (lf 16175177961) (lf 16175177961))) (node (node (lf 1677910025) (lf 864790095440904244) (lf 1677910025) (lf 1677910025)) (node (lf 9076626847213796245654) (lf 8855355999663247949896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 6493893499862860808200) (lf 6510288921) (lf 6510288921)) (node (lf 2056435) (lf 1153056756886061112) (lf 2056435) (lf 2056435))) (node (node (lf 6778429477) (lf 10201235480) (lf 6778429477) (lf 6778429477)) (node (lf 4362592311) (lf 828747553117241358) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 7231862344203410636812) (lf 17248821469) (lf 17248821469)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 131956428636256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512009) (lf 972868789379727398) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 7969741127546529169444) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 878287699444989976) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8265060173910305767468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 1130522267014070342) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 7969822198936891752496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462601) (lf 918839888039215168) (lf 101715094462601) (lf 101715094462601)) (node (lf 532537) (lf 738675560167014408) (lf 532537) (lf 532537)) (node (lf 680011) (lf 8560027915313891016712) (lf 680011) (lf 680011)) (node (lf 141304358953151) (lf 1153051260133146692) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005338427527) (lf 139648446742556) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 882790749048438804) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1153051256375050252) (lf 1925283) (lf 1925283)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 7527136356769936703512) (lf 97318524477583) (lf 97318524477583)) (node (lf 5167996939) (lf 1130511270421233712) (lf 5167996939) (lf 5167996939)) (node (lf 13503521126143666995246) (lf 8560118002699601379364) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657349) (lf 810733699330375708) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7896026217641687826484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 1098997066737025112) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800663) (lf 1153040263674527792) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946329101) (lf 963880282359513160) (lf 1946329101) (lf 1946329101)) (node (lf 1548467) (lf 1062934733338279944) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 8707655911099364409352) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1153049062452035672) (lf 3195139) (lf 3195139))) (node (node (lf 3825606693) (lf 112161863598126) (lf 3825606693) (lf 3825606693)) (node (lf 565315) (lf 747682760361295894) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1153052356020912142) (lf 15638241445) (lf 15638241445)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027664485213765386246) (lf 1130500274499485732) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 9076861015148939018260) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 12080930868) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 9371756723147742019612) (lf 7583703085) (lf 7583703085)) (node (lf 15906480269) (lf 1130522266074546232) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792527921200) (lf 7969786164642314584102) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 118209782145171) (lf 918828892922937388) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 8265042165009354391606) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1130538762238869612) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986815033) (lf 8707836081472738623544) (lf 7986815033) (lf 7986815033))) (node (node (lf 1297089473536032792) (lf 1144031961552699459) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4094074909) (lf 1130531059214909452) (lf 4094074909) (lf 4094074909)) (node (lf 1040479) (lf 9003056017858387312648) (lf 1040479) (lf 1040479)) (node (lf 3178773) (lf 1153056760912593012) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 13690896460) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 1107975678689460260) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 8560262110191096102934) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 1130531062973005892) (lf 1843401) (lf 1843401)) (node (lf 16175177905) (lf 8560262118987189125158) (lf 16175177905) (lf 16175177905))) (node (node (lf 1677893641) (lf 963869282075697204) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558581) (lf 9371954905720602493000) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509721) (lf 6789068426640514777096) (lf 123709622509721) (lf 123709622509721)) (node (lf 208914994790460) (lf 1153030369411907652) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 1130531059349127182) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 6789194529629104635916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 6641530511643681980440) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 1062940781927301158) (lf 14564270277) (lf 14564270277)) (node (lf 130307900154029) (lf 9076545771971115532324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 819744752580083736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1144008871808499756) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1130533262130511942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958517) (lf 9076626843361478115376) (lf 958517) (lf 958517))) (node (node (lf 119307280490633) (lf 107215269298240) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 792718755695558664) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 1153011673687425032) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 9002983994349209714758) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981061849222) (lf 105564659515436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 1130522263658627092) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 8560036925811680657422) (lf 1876069) (lf 1876069)) (lf 3473723))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 9371810764144247308312) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 1130522265537675312) (lf 1663115) (lf 1663115)) (node (lf 140203907735727) (lf 1153022670682914852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6641530511650192507012) (lf 918820090991370268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 864790090139303988) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 140754334449752) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975031351) (lf 1153049059767681072) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 846763051944411276) (lf 1144024264971190339) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 1098963530357309448) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 8560117987306438590472) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 9076870059731589120088) (lf 3350935) (lf 3350935))) (node (node (lf 7046897701) (lf 131953073193006) (lf 7046897701) (lf 7046897701)) (node (lf 1614019) (lf 882790749182656534) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1153003977911222292) (lf 16443547845) (lf 16443547845)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 112163071557696) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430052551) (lf 891802896575283236) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 6494001593950499291158) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 7379562406379015110684) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663119) (lf 1130533261190987832) (lf 1663119) (lf 1663119)) (node (lf 132507192107185) (lf 1153018272770555942) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386017198226) (lf 1080958479508570156) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 100617327796375) (lf 9372026953419035902006) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 1108016360619688046) (lf 5973401673) (lf 5973401673)) (node (lf 7852466233) (lf 9003056044246666379320) (lf 7852466233) (lf 7852466233))) (node (node (lf 417827) (lf 85772107743256) (lf 417827) (lf 417827)) (node (lf 499741) (lf 1107970729880502284) (lf 499741) (lf 499741)) (node (lf 1827031) (lf 9076861008551869251592) (lf 1827031) (lf 1827031)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 139651667968076) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098123534404) (lf 792724804284579878) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040960235) (lf 8707908120375079010326) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707914) (lf 15033983072) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308953267) (lf 8264952087519248678956) (lf 16308953267) (lf 16308953267)) (node (lf 16175079629) (lf 1130534361507938372) (lf 16175079629) (lf 16175079629)) (node (lf 17248952497) (lf 9003056034351061729318) (lf 17248952497) (lf 17248952497))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 9372026971011221946454) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 7969669054559328321544) (lf 123159866687640) (lf 123159866687640)) (node (lf 2089087) (lf 1153040265016705092) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 100066027552796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523341871) (lf 1098963530759962638) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 8707691942095406694412) (lf 1876163) (lf 1876163)) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 8264843990133075312664) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 1098969578946330662) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152652) (lf 8560081973902582349860) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46732801155093) (lf 107212584943640) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 7379517380278345973806) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 140750777180230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443654372) (lf 8560172052492199690288) (lf 16443654372) (lf 16443654372))) (node (node (lf 972861642219094152) (lf 1008911876090257472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565532897432) (lf 882790748243132424) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056415) (lf 8560036922513145774088) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 9076843028238220197958) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 2617548809) (lf 117659287601196) (lf 2617548809) (lf 2617548809)) (node (lf 141300197728441) (lf 1071941933398343700) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 7305793436785970806798) (lf 7852630117) (lf 7852630117)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 8781442908838841073806) (lf 8265105198911463276568) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 1071953478740197424) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 9002902910864219226148) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 963856087936163868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633258023) (lf 900818887158333492) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 1130534363923857512) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 1153052358302613552) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414155484147122316) (lf 1008918473160097859) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 140747891343368) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 7969876220142187741192) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 9003074085033454960744) (lf 3514795) (lf 3514795))) (node (node (lf 7046832137) (lf 109963242962996) (lf 7046832137) (lf 7046832137)) (node (lf 1613893) (lf 1044920335768289302) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8707655917696434176020) (lf 1892455) (lf 1892455)) (lf 3408201)))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 90673421184014633310388236) (lf 131954281152576) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 1044925283906158628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 860263) (lf 6789194535126662774806) (lf 860263) (lf 860263))) (node (node (lf 9887652997285959254020) (lf 13422362691) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131953275027628) (lf 8265006121918684200988) (lf 131953275027628) (lf 131953275027628)) (node (lf 1958111) (lf 1130537659237564472) (lf 1958111) (lf 1958111)) (node (lf 17248952559) (lf 8560118003799113007142) (lf 17248952559) (lf 17248952559))) (node (node (lf 1253401) (lf 819750800632234030) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 1080969471202066496) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 140754334679156) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 9076861034940148318264) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 698140415144149006) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 8559928838321111941132) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 17046683732) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 882796796832153638) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1153056754604359702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 17046986878) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 9371810775139363586092) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 1130538759554515012) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 9076870032243798425638) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846089) (lf 1008906383028650038) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 1130481580922486792) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939)) (node (lf 1720444884026638398) (lf 9076843027138708570180) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3691372583) (lf 10469670940) (lf 3691372583) (lf 3691372583)) (node (lf 17114341567) (lf 1130494775867523092) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 8707836057283482812428) (lf 1892547) (lf 1892547)) (lf 3522869))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122137102) (lf 7895981166252251250712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012041) (lf 140754334040102) (lf 15638012041) (lf 15638012041)) (node (lf 1080994217999302828) (lf 1153018272636338212) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 83418980840616371656237060) (lf 1143997876692082712) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 9371846805035894243374) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106488855) (lf 1062968269717995608) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443539636) (lf 1153030368069730352) (lf 16443539636) (lf 16443539636))) (node (node (lf 1286299) (lf 1144021520621748288) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 972862740790706184) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 6789194527430081380360) (lf 1728667) (lf 1728667)) (node (lf 1157564758318907584) (lf 9076897071433748742214) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 7046832167) (lf 98967723868206) (lf 7046832167) (lf 7046832167)) (node (lf 1153027620231151800) (lf 1130538756333289492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 8560181040999756775438) (lf 6778560549) (lf 6778560549)) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 7527046286976412385308) (lf 1450033) (lf 1450033)) (node (lf 12249124496039062568972) (lf 1130538758212337712) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856946281) (lf 9003056033251550101540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838675991) (lf 1080949679992627228) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855654) (lf 918833285667848244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1130538761970434152) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 7969876246530466807864) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1288081174635397134) (lf 117653516222531) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 2056363) (lf 738675560435449868) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 7969885227341442498568) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 9076897090125446414440) (lf 3211529) (lf 3211529))) (node (node (lf 7181017131) (lf 123157382692916) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115941660810297348) (lf 1130537656955863062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 7969822183543728963604) (lf 7986864231) (lf 7986864231)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p30332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4356305862aa16f178c3df46698c561734104866904f11f863f0885d00c642da856c4592159434e01b84c9018a0ffc08187df0f2b216c3ca50d1862a0462867c55b0a01433627c8315022d432e1278666a19318d432550878c1a0fc42249086a18f099c80a50c58b7e170401250c38c02199a860c601082142fe2de86d6a17b0f6c3ad50bb80b2428285cc6a90c550c7618c831d070520c642e88310b5d4126824807ca16f1fb479150b58bc218aa859c6370cb542c618981cea1470fbc85150af8d4a18aa849d0930cad42b62f2862ea09341243f050ab805e1422854c5e30db9428e02590a2a14f183c80d50a58336073a851c455081142861f4860509ba104a84fc15301153e8e00480191f45427611c82290705426e7f887eca1331bfc380861107c9425e2e1867aa12b1964849c5c30dad14261f385dd098e0ffa283c5070aaa1422848c4c907fd42361f38061084a138c194908d0205410e2f79042a11f0fbc7d1508d8f2e1fc2194c60509c6104a193c32706de0ca2845c03b20dd21362f1862e8f1b21343c650898b9216f4843c4f7083d2106006800902251e5e420879685db118404542e985da0d9c17450858b2e105c2804fef80ee3fba7fcc3c51ff1046e22885e50c51045e08d8015022d1b7e0cc804503651b6e36f85b50db5197e00d80a71f51197632f85b30cb9420e22e85aaa103219c3d9c84b0f6506ee2f981baa0ff18dc33d507d87820c8283dc5cb004941e60638114a0ef16c483ac5b30cf541ce06380f4a0e30244061506f812202d2381c7250eb91bfe37f85bd0e0512161de84848fa30d8c3ee87d0a0db0c04835c8730f8b21543e24a638dd61b9c53150698c221d0c37e506787de17bc20550658dfa1bec18f8502a0c70c54281417582be05d2830c3bd0cf5417e04880b2a0bb058c0af80b2840706741018024a0b7265c0c289aaa0b32dbc3848b5ea0af0ef41ee4f71802e1732791c60708230fa4208440387de100a789cf230e2a1c4c7894f239e461c647b8505587d2018c2095053855e0e0a828c70b0e123c32827c19b0c2a1732278c0cd09e21312826c61500d20732825c6cf0d9a27ea824c85d0efd1fae3f5885b0ef921b6436886f100d411e267904590ca202e42a880aa0870fbc22b80410811410650f8183138940fe2e687270d82159281ec6090c551afe35f86d68f4f06443d381aaa0770ea41e6485390ca1c7c3b9c77310a540e614481bf1d2140de2b6872c87fb0f9c1fe4a9790b61faa529ca97030e294a81ac183134140ce60f81d3189540c64d48101133d40be5dc8b4302422d025dcc12f024e2ee2816c3910e5d02e63048628812f080404b80c2816f02dc00580b8a0571c942cc86f70e9515061ca86490e650f962ca83e4890b080414a827888ff11fc2a08484a05315a428d859e9f3f15dc3218f9e87cb1c943aa80f9877e1d32079c0f3001a03e21f1c199007e17c416c81b8811b0f941b283e281170234004808aa04f019c0454769809610123b3c0070ed21d9a812c095091202d2811cf9910493f5614a8fd4a0430f143a7501f8bca100a80ec5e70c59406e0cd901a8f530fc43d4501b8622073a80cc325055e03da80bc6b5088a18c280ac19b0c1e0732809c09704da030a808c2b70705403e1f884450c1a107a759ceb31d5e1c4475c4eb38e321c3c759500d855e0c8a3a7c7250e9d20f61f7883c976b0fbc0cc804d004920f620584a908111e4642e879089f7216c41e44998926126427d856497672ed45d98564a01717cc02684068fcf208c3f350098d6a0a8a803c6bd0e011ea627b8443083d1dbe3b787a88133058c04c426584ca09841c15005893a126c13c50038aa20e0a800c619039d07460cd81d09fff031c08947998afe1e627fec5c30db13fee10082789fd3057c7f44ff98e4a166c33c874c9fef066c30d81d09feb1f8c3c3c84d0f0d3f9e0af8fe69fe71f943c9c8410f251efe35e86d68ef31de43df4ff190ba1f827f7c61b039d204643788109fdb3e6c4134817905a205a7f5c77310291f1e40b882d0f8d3fa62c08fe7873a05d23d3c7e710461e9a7f2c39b1f9520663f0885d10313e4e2c08f929fbf1b3c1c887308d173f7c3454fe38f7a21544324fe190da21bc3dc4861840209d2319c5b10df918c631885b10c651dc643086450ee22114347468d8d1a3f7e436886f10853f767dc864510ce212634587758eea21227dcc3931f713f6e7cc885e9fb321c47ebcf9b1f913f561cd83dc9f930e3c7e44fd386a23e527e8c37704f93f3e05581749f9b06740cf83829f9708041244fb39f6628aa3bdc77b0f820c027e4c57b0d9e1cc27e3cfaf07991eee43187ba9f8b0fcc1fa85649f87228444e80249f83144c25f84d29f7f12fc2744fbd815a06b41254f9d9f3a1a3a7ddc64504413ee62bd86450e653ede1578fb584020e7c1c14fb3852227427d8c3410d9e0f343978faf9f361f5a7d6c3a11f5703a40b94fa982ea05c41d080f49f4f0aa41804fa58af61cc27d1c5ef081120be43c83cd0fb71de43ed47658eca20bc2d747b790961eda7d0c3c5077a1d6a3dac86f0f693e7e34587331f3b21147cdc86310c11e76437879c8f3f21dc416879e9f3321bc4364f9786ce0c8a7cac39907b91f56436886f0fa93e4e0af80af0f330e8c0ba47778eee1e620b9c15f02e53e4631f837d0ac9) (ReplayFast.packedGroup 6 0x37948bac08b029245ce0bc8e3c9f5300dc1f380c51f5203728b8c069010545be01e915b1c7a45b603391698282020a8adc0db10bb05e46f240db80ca036c7a287918082114c04340db80ca45b421091711e3e217475e9173010605340a981471c1e3dac71e87910fda45a43f2879301b637148ad8f79089a3d6c30390fea2d345c478f806522e6020c0a68e0f02a63dac3ee916f1ef11e468b88f1f00ca45cc04181471c7a054c7b5814d1c1e45b42108ff10f2245a406d8dc4a2e7217475e916d0842009c01f803d1d0e383c2ef81d91ef211842268f6b1eb613243f083fe90bb45c478f916d08420194863824d04ce3de430d81c90baa3d6c17783111c7a2174041800b0185217603083e7029a054c7078f6b09be21728b8d16d00ca343c68691711d0e00fc8b78f7903c63af412682670b6207240db81b9055e08cc1138383077612c4151516f88be45b206fc0df0fc945b6032808b010e009c01f803d00763a1c7078dc50bbe45b48b78f1f22e307bc0ea8f79218e3af28b7c153204e3dac71e84c901b63fcc1ff516d80ca021c01f8e87011645b47bc90c71d7a075478f81531ed64576211915ca2db07bc2178f1f02a63daa06fc79302ce037a8b5c04108b2021a8b4c03709920fec1ff84710bbe422c11a8e86a2cf111c043516584ce030a8adc091007601948ad80831d0e08d436f80b50162458e07483a122c316040b9515b80ca07648ad515f891a10128aec49d1eb5456e75e826720e145667b581d903c6455e7438f1f07c61c4c7c451558ec21d641e8874e84e309c430a81d09f9f09c47e750ff80c243fa31dc34f07b908c6118863b229d435e02e90c104aa435a8a9c2af05c5454630c81cca29f024c1054ff58bb2023c01a821701463fd41fe514d8c1217848a5c6910c5545262c09136a28f145428e8a38a28b178c81e51438d3a40f28a0c60b216944fe1e183828d430f6c35082a2a27b149c28a89a8a27717741ff51398c1618ba89bc39d02e544d601b8508a26700ec043513180d2021a897ca110202290a832d0651cce390c0ef8e52a137426c209512d80d24142895c1710b021012894c6b30c61449e0358862a24b179486d4c19982e30642b240078f2e001a88cc067022929c628a852714e143d6309841e8113051c04450d38bd6101a864c757011942e62bf8170a0cb41940f181f51c81419672b81db1c9141461348fcf8c2a07327ddc1e31cf13ea63c9800694af29b40c18a569f231784314486f8c36107a431c60d083d217609290d290b71864832485582be3ea206dc13301b5212e3948f90906b0e547dd48338076020a416c60921e920ae34090c89047178485c432987d20ca2410c70720a1207e2c08fce835706440d543fb87ce0fea200c3e7080107060c981c088270fa4209441587d210523eec42f22311f263ee87c88f371f743cd4805905a20aa3e9c82d10091db63e9876c8f071f4c3c147f390461fca401c84b10051fee42587fa8ff321543fc47bd90aa1ef23e6c8630f991ffe43187fe8f9f21bc3e747c190de1f023c2c85d0f091d8e42d87628b5f20d42d7481d906616ba2a4c81f0a91206e41085488f9f206c2a447cd903a15221b1c7cd06c51dae3e78362800f1dac00347638ec6001a3b6c76d000d42562f49094a1830174860508980ea4222176c15305d942ee21590ba837706640dd504d83364132278c3f509e13c8e0318f228ed30fbc3b44fd5877a3f5207cc72501f1407e1f7901ea03701cc80d47a980ea1ea280ec60f2039404e03790128f33057c3cc40cf82c2033a363c7270d8d082e0ce820a8e971c943a5474d8e4a1d320e6c19b0399072e0cd81ca82df057c0b7417182be05c20bbc15f02ed06e60cc81b8836b06640da41b7833206da0e4c19b039110161f7840488170fbc205463f8e5218fa20fc3f1083d0ae60cf82b8898b0fd426241b3833206ca7d2c3971f49101e1f78406863f01cc18f50218b36408287cc61721f1429e03990a6a18f01bc863502b878640aa7fbc0771fed402e1f7900aa2470ddc1b88322a243271c37489b6a23f00942df81cca04f051c813511d85a60e0a126c0690336099c0e64247848e0da41265091885e424288dc08f0179446601b9090a22f18dc32b511585b61b6a7dbc3c11f6d444e03490b08f5f1f4c3d7500186120e0a050c16701410c7e0cd831f200144463b387eca21f156c285510d849e02f2885c31100e63ffa884c19b062618640e541cf8336073c0e6830904c9197e2c0865ea163066c858480990c62022848c3e70baa424287fc3e921fd441e26683ff87ce0ffa882c5e90f7d440e2fd8410a1fb066c87e5101817e009287fc4df08253fbe0cd83131fdd20562728549102a215440f50fd86223fba858c6192161408633c9020a1f703140928102a1cb0534872508780ea421a87cc3f100ea13fc20f4003800602f287bc421109943d634e862ca1e711a42b250f1817a1e2642d8788a193085c2ec8479219143360a590cca1471794851440987de011c20450ef884218ba3e5c86f0f960d8a876c3bf0ea60f8206ec0c5024a132401b80dca1d70e7c17550e9a1ae4302207c07d0f061f4c3fa83e9081d439e0a790e5807a0212871c5bb0cad43860cd8feea1bf050404450dd8d3240f206dc035018a13240b380daa1b70fbc20450d98822435e05e878d0fdd)) (q (ReplayFast.packedGroup 6 0x11ac31f46038c1a18b2135c2af064908e62f281cf88aa18ba02fc2ef06a500c67c280071b2e343c68680310012017c7bc918b04d637140228e8703ae07a40f68ebd1de23c7c30781cf07aa08e435a82a484d7017c7bc80270012001c6cb826b1de207740f981e91d7a3c7c743860f214e01242f390a51c7a383c17780550246031403e877d0f2a040c26d900f1eb6137c7b5845b0c5d09ae02f8f79004e00240038d9704d63af40eb8e870092383c1358ebd1bca3d6c30180071b2e015c35a8f451ed604d48b94f4588b618c26f2cf45000e365c02b8de500f9112630684490c5d3d160038d97024604d471e90871ed537963be87891e8a12746f24f45800e365c02b808f04b202f2135c0071b2e431c80a8de5049e014c04790e91eb609ac03e90f10ef909ae0038d972122001c6cb90a7210e3c7c09f8f6a80bf009c004800b000e365c0f281f903ee07c475e8f1f1de23a1c0268049008a3d147078dc50866017c7ad805904d638f418881c9049e099c6f2808f21d109ae0038d970246461c8b28de480bf17540038d97086607c474381f71de207e478f81e51d7a343c686918f21fa186c6f28e3d039e014c091823305aa01f40da877f0be23fc48838f8880633e140038d971a1e343402f8dc504d600c4743918b1ef207940fc81f7085a3af478f8ef1232a3d6a8c5c0311d0e179c21080071b2e462c77881dd1d7a4646307862ea3171084187c6b50c6100c60038d9703e2075c0f48f791d7a3bc43078031000e365c2138f450d6a046a135c0071b2e09ac8c58f79061e3a1c0eb81ed1d7a3c7c8539091824e38f2187c0071b2e343c68685e7037206dc1cf91911c7a424475e81e103ba3c7c7788227061d42460399090861f464471e811f1a1e34341668383079e0c3c1ab5191800e365c09581231e3e0b5c707518b800e365c135811f0052343c68681e503f207dc0f88ebd1e3e3bc4743918b002a01dc039806f1eb638f46f28123011e430470787ed05ae1e140d980ef041a059404f518ba326073c2d881b9036e0b34113826507060c340e4426b800e365c0148d0f1a1a462c7ad826b1bca014c03e877d0f1246447bc81e503f207dc0f88ebd1e3e3bc4743919580ee186c0e7919384660b540d95191800e365c047805323223a1c0eb8ebd00ee443480a51918c1a001c6cb8d0f1a1a179c222862d0d6a3bc40ee8ebd00ee4242135d18f04d63de28c7c071000e365c0f281f71d7a3bc4133918d8c3607328c5c0071b2e343c68691871bca09ac7bc81e503f207dc0f88ebd1e3e3bc4743806f04ce07240e68309061a16c48c4c1b9036e0b54804c227070509ae0038d971a1e34348c48ef1218e3af40eb81e11d0e3c7c2f381b9036e08cc11382cd070609ac1e79008a313001c6cb8d0f1a1a07740f48ebd1d0e01bc848518780521faa8b9c23d08211fae02987ea80bf001c6cb805f1d0e075c75e81e91de207c47bc81ed1e3e431c6f290a722e5017e0038d9723123c7c02f8ebd03ca07748c35189800e365c0f981f9230f3bc47bc823510b9017e0038d971a1e343402f8ef103ee3de42f3860f0c5612c4317405f80be08d40db86df0b6216cc16681cf04ca004c0e5820b061a0e0a3f5d0c1047b1fac03e405f85aa08f2003c05f000e3c7c8c2c15322af11740454007800e3bc48ab81e71d0d455e8c280071de2343c686915703b63af28c2cf79000e07d4778518389a6202c2a451818be206e28bfc2af07820c928bec54b0a0945de2d881b6a2df0e7c7e5515d820e033a044c0670111455e01f8069212121762f381b680bf217402f513589920ffa42ec067000e3bc46878d0d10ba3a1c01f917b1e3e07d40ed916e90bb07ac0e981e71ef23af48538f1e84db019c043423d847a06ca02fce3d10ba45746e2803b1c7a3dac0038ef100ca021c041842104da3af402f91771eb6137c30384130fda3fc40ed8f1f029a383c0e991571d0e3de41f184591f1244d47a25177800e3bc422681df1ef109b6032915d1b8a00ec043917700ca3f3c7c2915d1b8a00ec0438421012238f47b580071a1e343403084df0c02104c3f68ff122ae3de422c90910c1e3d1474381cd0bbe00e41fe826d08e202d482f9175874609128aecf6b22e637948ba80650136001c7788087008200fc7a28e87048e084c8ae89d0a2ef111c7ad51759ed6117c7bc9157800e3bc40fa81eb22ad45be7bc8ebd2123183c2f390a5039a06e47db81b6a04f17cc0dc501787360f7406dc3710491001e8138ebd00d2001c3c88f4522ee3dac21784231ef200c680b8f5a800f036c6f280071ed611748ba4007a04e3af403487911e8a45bc707917d1b8a00c406d8de5225a3e140038f5b21821fb47f884c921220ffc7bc85cf0c1e117c35a862ca2fb036c6f290271d7a44b47c280071eb643043f68ff100d245bc707803b010e117c22e84531ef23dac3ee8f44a2cf17cc0db4007a04e3af403480071b8a064601d9166800f409c75e90e105de01a48b78e0f01b637940478031088e21bc043808b09b6010401f811f021a3d147438e3d07ce064402d80c5000e040a8acc0410809409e8ac8f7908be409a8adc235036d409e8ad8067010e409c01f8f1f03aa3a1a8add15b1c7945668bb9158a22303140478031222145ee0338147010544461f4911121fd45de22e9176a2f300fc0d9517781b6) (ReplayFast.packedGroup 6 0xf841a8829b0c621b6c592862323be3e02346ca29030a26ea0b6c93b1faa473433e816d0e6e1a343ac808c8d1b163c1dc827f13ca188c332868d0e7d2b4e7c984ba9277476c49d91b106a20d3c56951b187360a548d851cda3b60e6c49d9009164a0f8404683bd06a22b4e503858f0dd21b6c8ef8ad31f1e442457ac1bf1d8924ee0b691db12760d3c1a8858f140e289457a89f692771cdc49d8758a31f1b4c38f493b85360e6c1ee83bb140e163c8d486e910e61dcc49d8a24952706fc17f493b8d9a28a428e833b0e3d24e6068817282db476c0b6893912762a4a593c2a90dd206fc17f87c510e646a2592c29b14552a4e1cd90090b1e26ec5038a2b23520a6c864857b10e20d447cd8fdf13ed24ee1cd91db127240240b689bb0b1e0ee454988711f362c9449d4aa78b2214bc2d5493b8cfa18c4503862306763c6a49cc16d0b1e0ee48ed8939069e24ec549c73d0dd2281a49dc58f02da1d5c8ed8939069e0d44553832d10e61dcc5938a9315161ba4367893a964f21c47cd816d23b624e4592c35123be3e92553caa716222bec7ec91a892731d5c5158fd50b1e0ee449c873f0cca279249cc8711f3626ec8e68fa484bf0bf40bc825e82db163c1dc91db07363e4c89d857f02e6039c07080a501d2463c8e8875702da3f54196834f164e477c49c887110e63e6c3b98b2507222b84374893b8c461c7249cc3bd04021cfc8d48661127624e4242827515af01bc012416da3a21d5c8ed857f073605cc0748f930b1e05b41a78ad7164f2c448da8b2695af163c1dc91ce95a72b4c56d8ad715eb46d4167468b8cca1a2a0b6c39b23b647442bf817301d21d5c7c9858f077205b4330873f10e23e6c59391dd15ea2bdc8ef85730c861cb28eed1df07222c92593cb2b164e2bec2b88fde82db476c8c791d1227602940b680c300ca01b42d4815aa39f288c8e789e482db057c2c9857f07360f741ba8fc506e205cc074913b014a0384073816d23ce09140dc87571f26179c8ee51e7873615fc0b980e90eae3e4c32b85e123b9479629791e1883a042c283416d8b86171c236802502da129c20e84c4a32716d48c951d1a3b6463c2bf839b02e602340a891e2a31f15fc1cd817301d244ec7c9829b052a08d48f091e302a218c436d91d1231d478e2c985aaa31f2bec59586d50c621b6c8c78f811e4a3a2c0f8814d1b3947861ed863123bb28ac36d91d18b1e0ee48ee866523a1477e36686cf15ed2c9639787310c8615cc59251dd95a6188c36783431e2d476e06489a2a3b321a48ebc8050b3d294e8d486cd10e23e6c81b430b867a1ba48d486cd0a4646e2167c5731fbd08a643287730c461c8a064c11f14a606240c08187137628a450a815f1f2615fc3cc8593144605cc064822905360a5451589e523ae28b439283bf0eaa1d2c1c183df06160b3c1aa51d7876a163c8e7c665239d474e321868b8d161cfa064c181137606245148799014a047c529857f02e6010c0c38a1502be470451684b31456474c330866513ca121410083bd01823f0c04280c7019203941c186db23ab412c5b8812717fd474e8e08a2d0b1e0ee47c991d19446473e39f88710aee190c7cd872d239b1b345124a65830e268a529c39b0746294c0c1818114c9472e840821ca3930aa40df876b0f6e09728e3d1b51fbd471643891c39f363f7a8e0c3bf0eaa0f828dfc5730d9a1cc28dec6cd1f4946ee7ed8730a3731c7c8dbc77310e546d67ed91a8a367202c26751b1877a0f828d7c0d1235b15fc89b51ab8dde1cf28d4c3b3234f1ba439e4f5b9eb611ea8d2c38d0ae202748d1c0d902d546867ed873ca33f1dcc4324817902e21da8cec7d310d1466e2f881b4a33321943b98722a32f1b347b451959bc205e471751938b86195a7cac3bb06963e528c7c34315f5462e02481b2a3130ee40bf873d01f645ce3708324a2cb19246e351438bce06d289dc57f1fcd449e2bf8174a0130eec1a783de9f9f179c01f81b69f1b11348934f79808603d20b6c04301ee057c0b685649e3f1f3c40384d69de3032415c427180de09c275ec69b0c593a1e266913a9b2f01bc7e74d0f805610c489a46a18be601340db420b808a06da018c3d30705001e0038d9704163af401881e51ef100c60038d9704163af401881d71d0d046e34d811a806300c42f386a122863bc2350c0071b2e082c0ee8ebc853b012471e420b8d423de414e80071b2e082c77880311a1e07a47434d0f8bce40f2350c0071b2e082c0fb8ef08d3b204c272463d808e10122d9c5f3009a102a14ec20b1de200c414e8f790d323e3214ec00703ee365a105c0310c2a001c6cb8d0f1a1a09a40e681cb0026002414e869d1ef207e40f88f1f1d0e0c3418491930706089c31e820a853b00c413486150396001c6cb91650b6619ec2cd83c30e960a747bc85e71d0e07b43508f1e853b00c41348615039a00240e580071b2e343c68681f903e23c7c743830907b6464c804829ca2cb00c41348615039a00240e580071b2e343c68691651ef207e40f88f1f1d0e0c341849188a2cb40f4018515f84ce0a7a883c44f21b543c602482e12301431e16c81b8a12317cc02690daa10f124c279c4f309da1592807c04722bd3e2623883fc9f0b08b41c144098bca11442044f6b8096423a7adc803103538f62f38e0f85ae06e26f2c5e30c513716228862c88d7))) (q (q (ReplayFast.packedGroup 6 0x15fc7d647d59456191c511476b879a1f5439e468d9376060c50a42f9877e1d5492642cb8f821ee210dca271456409402f8a270966274417c868d073a09fc5158299144a27941da81fd072a1b348df885f10ca219c3e587bd0f660a9c10d89f706a203a40b7922905c5086e0d182cb243e086a17cc2f9073a1a3217cc9d10c762bec17c808d07c20cb41a883a5077a1dac5978b0f15ba2be42c78b268ed72b8454542f98c760be419d8a0685f318ec58883bd07a2477c1d28a070c762b6c56f839503fa0a040df8fe30ed63a3417c81c900e6387a56dc6e9234e21c47cd8fe3072a46fc56d51df965e2c3c56e86e906763f8e14081bf1d9e3a347f0c61903952c4631d83dd1fa60cb4545838d15c22cbc58786cf0b1e0aa40d182c51fc246a2570cae1140d2bf62b68fde95f718ec1df90ed07ba3f4c5968b11065a2bec570c3950ada3f8a545caf915fa2b842c483950ada46a48ef91ba819f130c0674a2780be289c54551b5877a0a7a552c38d051e46d2545ca2913a228942c48a2d8ada0e5428e91d9237d289e812805f13a2289c1df875523f649341ca8645145a3ee491f89f6945b191454586cf244640b2513ca2d00be40944e883b90b1e2a941a78a27073a15fc0b9863b01d209fc36d83950c8a477c397885f10ce3e643ba873d0cfa12ac347865d0e1e3c72513d02500be2744552834f0b1e0ee44dd8fb910be3e6439e86e10dce289c297810d23ca056c928c159249f00f40434aa5954a281a8dac1a304492a962c7805f13a22a948da8fb8954b017c4e88645249e0e542c79025235221c47cd91bf0e5e1b3c552839d02e603a457b524f872a163c2b391b50e651d062c783b90dde1d028fdc57f073a05cc1df87550b2a47ec1ef524d87320d441ef524b80de0722155c661055538de87c886f0645378e71b81791bc5475e8eb8864a49319949225247821a0c92922c3b90b1e1cfa921c5950b5548fe367922390ca219c3de87b30686488a918c7bd058911be43287bd05970e340d18343059502662378098a453068404d821aa42303a40b751a58bda06da3cdc393234a1b543cd886b2421409602f9231247e48a402f923113460624514913b073a15fc0b9902509562744021809b144641bc05a80930b1e0ee41ca85770e66217c4338f990f661dd439f91a92426198450389e5077609e413f889aa12f16f484b52418aee1cca91fc64513a140961ce815f145215fc89d8173008628b439283bf0eaa16542d5874b204a1594277923d819648ee36084c4a4731b0c778523787320f7a91ac6e70f3f214c7d2474182021d043cf817ea46348c42598a2aa467068c1655231945206244d1521f8136487a917c7cb0f620872916c073039148ae2f681b4a453268c0c089ba964b06fc3b5c3b106c61dac3e287b716493f8e15481a30d9e3f7c7f182c4a44f19141ca86cf0e5e219443387bd0f66488a912c4810a8a167a911c28f034608741b082c4a4430a3c44d521f81a205ba90ec6650e75486e1548335058948662b4851d0b3d485e1de829907c1469e2c391a6a42b1474269521383fa0a1411052118c9215dc39a520f8aee1502107c361041e0b12901c35f058d47f628986cd0e3d477625f851309d1475e40584d2a0fb070c83e464d8ca219342e651a18b1647727e1c6370bd2195a31dc3bb0c7522868ec88a090ef475c43b48a187221b54398489d8e3e215e2cf880510ad226e311868e901f0aa419a91e68ef319947cf426d82b200ec136476d8b0e46a20b6c29b21d9017e0b6805f1429187e8ec873088cf12fc28986e709a621b439e44658c461c6a156c58d07721b9c8d091bc855709fc3118688834f0cfc14983cc834b0d1c1e640c98cca1cfa02fc1831376060c1d191f90afe29940b98fc301d2289402f8a070552480a02fc1830192017c8fc8a651f860e8c2bf817301d228943698f93144615c444e88a123fa01441c380d1113e226c1d59203054e0ab4155920f0a1a14bc0a78a270b1a12fc1a084d3100e203c3e7877908ce119416581a5034e1d9c3b6877f0b5e01f42fb861f1ae621346b7520f94ca04245118571070e056c034907d067e2794143920d9f8e1cc2901c6d3067e480a8fcc18b1451017e8fc818b00be28a2905c2a924131b548f3405fa3f2017c53252078b1e46a2902c5730e3e467c3984fc3874615fc0b980e913ed017e8fc805f073e3f0c2bf8faa9f87060c4dd4faf879a3ebc399405f9f8605b402f5203937627dc1d18f930afe05cc5118a2501a215c48f35201a33a11ea835d06b0e7947fe2bf91fd8f3205cc02180a501c200928fdc1510b55479e1c891e6a3f305b450a51f78c2a072a8fac57f02e547ce41887eca3e31ba439e91b70e393f0e0b68a15065a060c53283ab031626ec5148a07074615fc3cc80a9014a28941a6817313ee0344070814d070e1b4c7e186db059e219443587bd0fb60b2c1e681d303d20a1c6ad81c313c947be1c586431f6147b63388274a3d7075c74851e98f36203a8eec6e70e79476e42f8fde964b0bf40bc825a9277090c2f681b882db476c0b6893b0736477480491b123d20efc2ca91c107be1d2c14d91090c622c9450389e50c4606fc75d51e982da28b28f3c2c70f7a219439851dd8eaa28b249dc68d1f2628b41df893b0ea612ea8e8cfed206d473e32191cd9f3a1cb249dc39b07be) (ReplayFast.packedGroup 6 0x124401e821708f240cc23c85530ac6124422e849b15822f242128ac517a11dbe59c8041007e00f45878b7f03d62e3441c876e9097132456148398c12117c34d8de48edf2dec5bf8b8706d60de43b746b98d7213ec42581f7171a18245c68905001e00441b5837d04920dcc0ee81e903e62e045bf8839039a179c486484b83ba365c5c046b989f6241435c8b93109607dc2518bac909707dc4258cad009a2e560f48c1e9097109c4254b93893607dc66446b983d21ae2562c69b1e89046e304811a9077057c53f80d915851ae635c80791732085c482836b06fa09242b181610aa6058c5da80490bce12440f9883b06ba077461f8bbd18ae11e448bc4cd158520ee0ee8c3a8d7307cc27d8609120a003c008836b06fa09241b98d97039a20ec2f386b9121b170c334484b88f23fd241dcc11216230bc34d8f45228a306c3848c2a8d73365c304801102c2058c5da85e7209e192c5d38c8508f243bc7fa464b86f2157c8588ac489f72414007801106d60df412485630ab20dcc2a983790abe212c48b827509f607a40fb81f31072192c6138cf50d72326241cc3790abe2dfc5c68b850d73179c30790b11725192e2a98563120a15642af884b06fa0dcc48b827509f607a40fb81f30c96124413c8027001e00441b582490d7220dc23c9014906f085c4e946b98d7232b42ec882b08f2109c3f3c8390fce0ff235cc60107d2085c31a860f1076304464285e70bb220ac23c85cd106e243435c87649077183c1bc855f214e42c441d85e717271734562c35d0d8d20ee2ac840d0abe142c60a8be5185e11e42718ac48c97003c00883790abe013460f883b182113ee1be8373122e09d42a985590ac6157c4258905001e00441bc864b09f60fdc86e81eb03ce2d8c5a9883b8c1e179485885cd0d8e114442644fb8c962ce41b5837d0492241448b8b930d0218d41278b57105620dc27d90c3221d192e482803f161e01041b5837d04920dcc48b8275172615642af864b21ba07ac0f38cad190a444c85382ed197a2fbc654850509c2275a325c37d06e6245c482803f161e154c2b18041092200f4340863504ea093c013836b049215642af864b16fe20ac41b84fb0cce18048028c188c971a041b5837903d6079c3258479171a2dec22f860f109a1dbe5ca82eb099a0b0c559464b8bb218d40af8a7f0c9620dc41c883b09f61f9c3b78667080206ac2fb85ff01b242945e1831317b92e4e2b1815f0aa62e4c5b58217008200f42488cb517ae11e4812510f86fa0dcc8028b5aa1bb43740268041168d43765ab803f182921061888840a02b12746524917922e405486e910ea23f30542138c16a21f2d1c5cc81f7039a183c60f50dda02a245c5cc81e903d607343078b62a167059c4d85015922e42cc5bf81eb03a62e3480a8b80a167154c2b18905008212441b5837d0492245c587804121663ff460a50b3808207ac0e989d308f232b480a8c3ea067057c812c16714fd245e2a9856302c605845da8491120a00fc1b5837d0492245c59c81dd1702073430781f71719245e10b89171ffb11e44e9491796ae077461f81cd0c1e07dc656490f89ea0c92482c36b06fa09247d9891706d60df4124816106e6058c487890504ea066c0128b0f11113f8e0f48b66920b2c3c4824bb38336447a482c90515f6158c0b0855902c62ecc0cd80251b8b0fc42534b0f9b8a2c3c5c84dc58426085c6114bb3976609541288c529767158c2ac85530abe2e8c1298bb295f7058c061490f922e0dac1be82490ac605841b9855302c631d45c18c77181a243c10c849107de00940cd8275186e241412c80c31749245e1b5837d0492158c0b0855302c6245c63a8b8315f63034487849107de00940cd8c370b8216e40ec8c710d363712487cc0d043205840b1890f08f231941f78025033616e461b840708a62c460eb8b4e95f70dac1be82491f65245e1b5837d04922bec2518373162209cc588816102c63f8c10b890505123ecc5978ffd004a1a6c48b4ffd8d3624627d9c16102c63eca7f1cb8103a6077c5bf885d17193ece0db81990b6e0092487c16102c6243c488802497332e640e981e916952e6660481dd168d2cbe81981eb03be302257dc36b06fa0924588816102c6313c57d802503322cba57dc36b06fa09245888c4f15f62cbe0e98c22962305840b1819b004a16dc5888b2f036e308a597c5b70c2a07ac678869b03d218b422f8b669623154c2b183ef09222c4410a8911165e2e640f58b8c9733154c2b183ef092208544888b2f0b6e43745cc4b2f8b6e0fbc23c8b2f195a43746604b2f842a0fbc34289190d3e3302588c5b707de2c4410b891108f206dc60a4b11836e2dfa482c16102c624144818024961f08545bf4afb8b6e06da17bc2f704b90d7616c81b4844b081c13c421f844a0d7410f4af98b2e443c2534a65830a26e250ac4690921086e34a90b280bf086c02f8a648437086c50a44ef89de159202fc21b00be47e450a4ae181d20ba2545c38905062a2a56fc5e91ffa196213dc597083a129a13bc27b06e209da56ec3a124212b6e28e85418ad647642a04a8b83fa088202fc21b00be28524f2c7510d1b19bc4f2405f8436017c34647d58dee491a02fc3ab1376017c4fb89d1070e12ac2598fb30faa3ec2513c10b02b5288e39e91b70682463a503c6e723b927961e2874c9377)) (q (ReplayFast.packedGroup 6 0x312c8588c909593023c86c4a5f9162143c45649558c12000434a836b06fa090c2f6862a922f2434000836b06fa090c5b186090bda452a05cc16302c22ed4210849b122e02e45b149178842245c21380b91991245e21080b919592436000837d02c20dac0b1890d122e297c5da824312a9297e24d8ac5086610b452f4ac596b610945ab4917809e07dc48b8a7f009d212e2f5884a922f2434027837d02c20dcc0b18bb5122e2d5c2128b5b093a09e40ef918d16952b0604e89c8921b013c0fb890c92ab17ac4aa490d950624345bb4a838962017a486c04f150624345af81df16962b040fa8b52958316a42ac90b122a92aee04790d6950700045bb8a8316ae2ce401a849b16b617ec55d8b730bf61a4c31b85d509462cf4383805d16de10442f487ed0cae3fc47c44abb8d2618dc3088743094619ec59e8ab5849e2aa6047805d21b12a0e027816102c62ed453fc1eb168d297e24d8ca492ab122c10d491783ee013a486c04f00021c4c38681f716de44145b9490580b2104a170c2e101ed20e631b904e88ab05840af80f0809f11540278c7100021c3463e8713107111560278c7118da11544828c69121a2d3c0208c65084a20da486c02703e207e421681e500b230346308c37009242c45e08c7d121a047c0a58beb047a0ca2486c059004e21045f58329024608f2482c04f18e224144868b4e920b11540278c71007e30340ec8904921b0794482cc370c3607341be83732009212e24584029077058427b81149073441463c476f80b2015c02a8c69186e43f45f5445582c2058c3b780250b6e11523f1c1f903e231847078c0c88ab31b40278c7100021e94632816302c21dbc01283f118d2109441b8b4f0fc61b5c63c81f903ca318461b90b108a91dbe027876f18e120de22e805e8fc705840b185c920f51e962f5844f0f0f122c203476f8332066c60681d9186d11563838c7c809f013c16d866900010bb60c1895485b705840b190c4809f00042f08b8306fa0dac013804f18ca0bb45a782db18da10c435384550cd216ec307860d0c16196c61b8c6918fa090c02b90bb00921fd45e087830d7304d403e46698d4e42d222ac6a70bc2115427dc4a90c5911561be83730c12183c3068c77186e09d4634805715f62e94047825921d106c60d8862a85b70b6c00042ed809e00041768c6d08c210fe353863085db319401e8bc1099214342f085590abe1a9c22f862d0c1a182c6348c7d0a02108c26e8b2885b71a9c7a2404f800217840268041009630345a7804f1781073e3f9841483631a94640404f8ab2157c0f681d718c230dc85890a70c1e429463e8beb05de01540e78c6d0a0a138487d87970fe242ec634843f10c500061be836b049224141768c7517060004632804d008230345a7804f03e2075c6388c370143179422a9190809f01045a7804b178231b409a804d181a08640af85590abe07c40f681d718e2318461b90b1214e183c63e850517d642942708a8314be2b2406c834d156900061768b8318ea24141b5837d0492158c2a983f70bb211e4248804f043230340248bc1000231b42648a2e800301245e0803f169e009c0af80a103620ff43f187e90f0e1e0c0da85f118f2133457f8aa901a600020d8c433228631c2050c03f169e06c40508433084e31c42248c68814301245e0803f169e009c1fe87e30fd21e1c3c182db000301f400080a085b701245e0803f025e2d3a027c5530ac60fdc24882ed170631d423c890506d60df4124804f007e01245a782db09f631840fc81e118e230dc30790f71582116c5e0884b18d913ee16d8bc105b220ec55842db9782245c63c404f8aa6158c1fb849105da2e0c63a8479120a009c1b5837d049213ec5a7804f0d7219a416d8ac30d9a31e235ccb4f181a07b4630466988f21764334811f02a2050c6368beb0862015482483fc8cd3057c07944fb82be29fc01e816717810bb6482836b06fa092427d86b9196219a45b3803f161e308c3b782ed08be07ac67842ed999a00fc4e88c230846109466f8cf105da079c64a476f89f624143348b67007e308c2ac855f03a6079c0f58c4f192a33c487e9113089a3e3484f85048cd313ec1b5837d0492241400780110cd207dc678466983d2308c2f3856306fa0dcc0ee81f3189e325430781cd0c96173431f8d970cd11ae602680411fc6308a27dc90506d60df412485630aa613ec35c876f10721e940208491106e243486e845f03d632b2486c2171ff920de2a98041007a158c248876f042e20dc23c9033179a2b1424d8bc8906f010486e81eb195a1a6c31847a586d60df4124890509f61ae43b787a508f243745ab811b15751e9635c84fb120a0dac1be82490ede20e441b849b16b62d7c10b8027158a43745ab804b168224343d287870146128c59e40a3811e028a562c5630aa60fdc2118491158120de48284fb0d720dac1be82490ede158c2a98ac507ee11e42488836958b43745ab8451157707ac5b14837920a13ec35c836b06fa092441b876e90731ae41b5837d0492241427d876f042e158c2a9883907ee11e4248815f14fe0dac1b9818503062b1c55d85a907c120e61b5837d0492241427d86b910721dbc10b815f16ae012c8598b40921b176c0d0821703562e640f582c30c2a2d8c4268b6e90731dbc10b815f008200f441c90b3178d20e62a985630082) (ReplayFast.packedGroup 6 0x40540fb81f918ea32540778bd508a234145878d091d0e1f7c54b90c117623e8e0378b9184ce2bea587c5f1218d11461708cb120a218541348073039644245fd82ef000e0314091908c88132a5c88242e185c2442c5c842e1814210f4666845316ce01642288cf10bf6113c66f842102c215642af81630812308c5da804d0be60b845ea901503f201bc0398c9517622fec28190c709be444468484cb12f90b862048c23009a02842278cdf08a233c40b0815f0e260b846844aad8e263422224c71919291026050845316ce114486b40a19f6600242248cb100be02845d8807100ca33345b3842d224a33c2050c0a1189e017c2248cb11f6600241be836b06e60de405d817917f6019c03a8b67199a10b42158cf119be10248518fa317aa34248a28c2304960bac16190ef18ea09cc1288b0f15594516204837d06d6459c87782488143017c2248cb11f6601dc0348ccd16ce10b42158cf10142337a224c05f228a2d9c2198427086233c46668cdf08923ecc00c800921b2313c0eb8c22a28b3ecc0328067228a2ec28c7c82d094d45160bc8bfa9f670dac0af83791f6633c48a28b91231e32c48c8805f086610bc5b38cdf007a00fc84f8bd5184632541718167057a26d28c8d14500023ecc67881632322030c1338c4f03ca021c5b35191a31e32c47d98cf102c2058c02f8425199a0fc424d80251762066c627837d06e6341413e82591115463e7d98cf102c605845da8c2307de463c012819b03b2313a8c7c16302c22ed46118fb319e201040f88b66a28b3ecc678910b1962451401d8b67229710cc02f51459f6633c48a28ccd07e205840b190d9004a313c0cc81d9184545167d98cf1228a017a885c04722154516216842516ce32c401d910b891a417287bc37d06d6057c0b180b3016e01141224fb3a1ee3ecc8998b669f6743dc8858c4f03ba075c63a8c23008a08d47d9510ba1ee1024658837d06d60dcc1bc860f039a442c1f8900521b21ad402280430c5a308c5ea85e31a120bac161910f899a27ea885d0f7081232c48748ccca20b109c20850f7861e0002877c6b51e8943a6213805ea1b305840b1819b00ee0092224c5e70891435e0f88cf096f705840b18b7aa18b012c07b5015989e07946784b8982be40540af8b88a18715ec1cb8732990332040ee8c5c9a0331c42168c688f4b1abc35386ab0962017c027800918ca2b643d28d0098cb02e4035808b02a631f23d2c433086a07dc63287a518d942ce2198435195123460c088d0a0f701dc8c65025984e07c467a50158306062c4e14e3d9c7a30dc0fb8c4a9c7b07740f28c7096d707cc61d4ad9809e002471e8b3d00de40941b5837d15b2092480a8b4e95b340940278e3d167a01c4037806d0bc22d2c5a7837d06e645345b5827504a62b6430590338d4e18aa812c04f1c7a2cf40378b5b96962d3c0ef8b6295b32d0c5a58b5b0ab20dcc1bc855f16e60cac28584e305f62b6280ac85d17313ff65628b629c7b02ec59c8b4f009e00241be815f06e63fd40398b4b04e609444d98b9903be076c0b38b6316a638f45a04ff582f22d0a7f1c15f110a060c44c4b8994ca28725c3cb87171a10945c44f89885e017a662c05f18fb3e2463e8425085e33127c4cca5195a10a46544c7d9f1233223c3c5b70b72009205cc5eb0082114c3c3404f98fa013c7fa80b89b2f128c13a40b981723ff401e803f1b2e013c0f58b7f17760dac1be80b9007e090c0b3804f00020dac0af83731fc626c4355828d07c226e27fecc7d0172013c0b08163004a020c0af88850b6e060c44c82db06d60dcc7e9863b037242945974d979b2e31f40278ff58332066c5974fe38172013c1be816106d6057c0b189c5110a0a3c01289b1007e090a7c4c42319b5365e05c816102be058c6cb8025010e12bc6f2c885030a22da6cbc0b918fa2e34027837d06d600fc01e8243183e2f44109815f216532d60b38bd098fb02e4000856306fa15641b985e10d4e117c31686090c1e183413a8afb094d31e601e80f698ef00fc7d94c2b807a05625e4c16102c60fbc020802491b7236c0c088fc96f7066401f802491c7057c471818111912aee0b389bc921b44e428240b9809e24345bd8b6315760df405c8373093a09e40ee918d18952aee4868b7b16c6013c5c680b906fa05841b9816319922aec13a8bc919ea33243008b63005232b42138c2a81df05840af804905ae05440774c2b80b210440f987f519221e0c03e811f025e049c5e8910b17ed2f5e0f98c90957724345bd8b63017233d45c6804f17ae32b42138abb15f62eb25ebc04f02c2058c5e4cbb517292dee5bd80b90ac615645e4860d094d2f265bd80b900021a9c2f08695088a18b25e3cc89084e32125bdc37d00021a9c2f080b906e62bec10d827495932af40c28a7c8d2b158c2ac84a68c97192c34a89cf050a287a34ac2830516276a325c9c913de0a444f144fb9d0e42ac5e6421b8c1e18aa05cc0010d2a02e432585e10436182427d464b800202e4486804f0c962d8a4aac42716f5245e254805e8c9718dc0ee81e903e6312c60f8c91033618542f68fb30c9600442e640b980022434027837d06d6090c48b8955171a1a542f680b915912e4e231805e96f7126c6644ac9959218540ee8c4a9593126c664805916f633f430281dd1896365c0e68bad049e2b225bdc1dd03e6)))) (q (q (q (ReplayFast.packedGroup 6 0x111c21f912d00d22e4434a409f887e028422284510d5a017c04f8447191244b464c8c910bf21abc15182a5049e099c11d8ba715522e12356cc9100d2066c5e48c8506e60de43bf842f21c22ec4646862d89ee243a04fc44708420dcc1b583df0d5a44b42b185591912027c13384a6813f2c3c608806903362f246428039225a32640b181cd01860a7c16d8ba7041a08ec01e90c1170a2f0c3f6808f02ce1e1404f44518bc21aa4307845f0c59111621f8b0f01420dac1b9811519221aa42228ba708a20a941ef845f22511146032816301861aa411d8fd5170a01943f4803d1786059c0af845117da04844cb80810c611fa622f808688a301948b58c8508a2059c5e1803d22d111460af89b9030e265c24e845f0292322402f842319191116050843f161e04546488c3b06fa05840af837302c602ec22880670fd208ec5c2844504fa326412c888d1366222c0b38025007a2f0a222c5e108891fa6354837d06e60a7c8a6827c88a302840bc8bec888b117c416443f814211442228065087e2fb40bc8ba6887f1114228806900ca10fc0bc8ba303b62e923bfcc911912109464242418bda09040db46b98d72060c0c588fc8d7323ac0c2895888a3019c222c04f00761112224c60f104510fe5f381db03aa2fac5878be4862b307c0ea8c4a822b04540f781e31811045660881d9187502862ac855f0142054c0a38115062a066c8588bc90a0a10fc224886f198911260cd816102c6020416d8025214a0d3c7f14445891e417221fc5e10c1e40ca18ac0a1028e054c2ac855f062a10fc2f0844d121a3e3221fc115062a0fc45bd80a102a605341be8373088a02e42248447093a017c24d842f04fa33d46258bd1175a096426489e8862b04540508153062a10fc22880810efe1ae40b180c306fa0dcc25184a9096212bc13a865b052a2e22222c445183511262248c3e88a3021c02f804118f910fe08a845f010e00ec5b3804e862b0c5422f843e862b045405081470fd202042288409062a013a228c45110772f940bc8ba088a3114441d817917cd20ee0ec883382f22fda3f4c0a102a6017c05c8c7c822b028403f805f014201fc032806b022a3192225c42900bd04562ac85630fd102862b1855901420454225806500d201ac0338be717d6077c41d444b822a20cc0274315848231da08ac0a102c22c3c2258be500ce045408983150ab2157c045844708ba1402225cab50d5e112a55ac0a10ac61564032806900d6019c5f381d910772fdc3f4d14d094d112e05085590abe1fa455a8b7d08960c5441d91570a0120ee05087e9156a2df422583151076157c842808a889715642af8bf703b22f9c858850b0a0a112c0454b7d82c215642af811317ee07645f390b121c2142a55ac83302c204545fb8b7d03b22f9c0cd912d21622f245fe8c0117de17fc5d88bf1156a10940e4824f04ce2aa45cf4bb1888e21ba55ac19b17922fbc8968bf1084a2ec412681cd156a2e7a5d8c5630ab2058c0e280c3094d1fa60b0837306f2178486a87e9022a18ac5d8860f06552ec61ab83db18092c3e01f84088fd318c42ac855f089a118428040a18142002401d804f007a057c2ac855301162c3c22e90830fd20f6c5564b678d5218c2301c6a90bc2180a587c03d0f0e11743f44aada06a265a3f4c12902422f323c3c15f20b51dfe0b081630f0d1ae60b081630b8a171c0124451975a07645d1444599b6076462342e18846017a050c0b901f615642af808b0106108422e845f088e014403280690a06115417084450bda10240db824108a232b45e88cc90142336a228c1930bfa077c5d28b8318da31a48888bc0888b157c2ac80fb0a06111422484510142306c0ec8cda88a333240ec8c16889330540ec8cac888b2f440ec8bba881308dc8d242e18abe156407d8503188e310c61f8bbd0143137c264812514e50006050840916ce111c666845f19e217ec22e8cdf0842058400087df152e43fc3868bfb1a1a1c640338c95062a051c0894001814210245b3845f19e2117466f82e11962000461185df007210840b0815f226a2f5401e80f1029a1122204c001184602842048cdf08b6435a204c409199a01641708cb10002308c01c80a1084211145fd812d00fa028403c840905c214342318ccd196210843bf877d1fe22a5c85590bb1a1242dc6864445814201e420482e10a1a118c0008c2303ae07b462790a7192910260008c230142111486b400185c232c4050842108a200240138045007e01240008b6717aa10246668443088a337c67881350fba1fa43c181e500fa313c029918d04ce2ec2204c451007e2d9c1708cb10142016435c8cdf08b633c42fd8aad08121df2556c0a10d72337c22d8cf108a200fc5b3805900922f54013842100fa40540fc811f024632544208bfa8d73114401f8b6700b201245ea80270142108409a807d08a200240228001014200fc20682e10a1a118c35a85e716ce1df454b90bb21aa3432228c0a108a233c422d8cdf0d72179c0dc82d9192a1c443df8d0c8d7302842288cf108be2d9c2228ccd00b20b84658802f08b6337c2108d0921561fa43c18aad0d722f52556c0a108b6337c684829d0e2e3252228c0a108a22d9c22e8cdf155a02842288b6708ba337c1f1844888a318742288ccd07e2436480a445185c232c401780790c3a0284210840d08c6) (ReplayFast.packedGroup 6 0x2d8c02d8a7e805318dc01683790abe38f430a80a12036037c0fb81e919922eb45fb8c1f07d201642f6805b009e2e3400c80090052023c82781b9036e0b5c16c820d17a21b1c09180c52212093c05e878b0f1a1e143b387ef0f02028c2d6910500fa11c465684212015037e01680a11a022fac6348c710ede07c42fd8c0d082217b402d87f5009e2e0c3c18009005201f43f181231781028605081f903ee3182050cbd718e100b68a6802d00b6013c04f8ad901be028403780770d29037e06f85e1005a016c3d290d481bf19a43078609005a178402d809f15b202842dd80df0d4a18c42ac9155096a195a06fc02d013e016c56c86690c1e3202050c0a116d630da050c1dd03c2318202dc045048100b604f80270c1e00b402a8b76805b027c013802d0c1e30cc02ac5e1215d00b630785e103d206c2013cb99186e2c4460640038002000c013844900b6180c224805b013e1aa413e863106e6156402a802d0cc21d3c1ed84af0ebd016e2f082370d52208c2dd865b095218c202ac6a9228100b68a68449004e17840778c530efe338c68b81e1046e32641ae87091a2500ae0248408804f1aa401385e1217e18aa013c09f01de1aa42f090d520b22dca001c00101de027c05080030bda102411b8049008a0d74013804d036a0aec015802d16c62d7c3898b6e805b00b402a8bd1171a33e465681350992177406f8d0e80ab07948598b81177a315c61f90ab026a1fa2016ccdb03ca311a015c001000617b411b81b5057602841ae80ef081201340248027001201140d0827f013e15642af81371f4642c4282802b00b600b45d68bab173a2edc5d490b300aa42aa02dcbf717e61c34600402d80a600b466d8ca9179a339c8598123209213ea016c02d09c233f465e8bdd0baa343c02acff301b900b60af802d032a065c48988f5072605f4917402d80aa2f740168b9680ab01543868bd080ab00b43868b8c805b014c0478fa9195a1c4c65c402b8ab2157c282802721ba2d7c5a08b3916862cf45b983e701ba1324062808f00b613843c7897d0ec5000e050809f089e000c04f8fa3167a03bc09b8ff4800703bc050809f089e04dc222802b19b6000c03b8cc909be10ac60f802d025a0154207400381de028404f844f026e11140158c1f005a336c09680550ab2157c8588cfd0a0a000c3be807d084210ac4378cc8800713840968055152e1e243ca90bb199241ec870824f04ce0bbc3168003020504de0b085590abe01cc18f831121fa140408e402b81de07c460d809f089e028409b824d177604d421a85590abe03ec0158009008e42c48288b7f0a0a409411e8c17087a21ba11ed18717222e82015c05501de07c460d809f089e028409b824d177604d401583ef086a158c2ac85530abe436460c85fb047a43fa126c5eb0096122c205413783e2306c21a844f172601dc858870d185d028604f8137049a0284356424d96a609345b14137813e0a9407781a10bda102411b8049008a0024013804d036a414415d86af22be1e1c86e8b5316822ce45b18b5f026e1f743f4c4c901bd1e1e04f82a50f0e1fa4029883319b632445c68cad086204fc047807d0fd61df46648789221a41ea419c053216607e45e18c85191a04d482487dc854b0a945b18b4b03c62d4a3f4cc9903f233d23c3cbad03f22e9a13ec27d168e2d2c0ea8b528eff314c0eb8c268c0730cc0eb8c5c88ab012c22a444f889e180c5b1462d975a07c45d0444597ee07c45f2443f8c4e017a152c62d088909f613e81ed03c2302213ecc3b03ae3042077c27d08b603bc152843f001201bc03984090efe07c441d477f90662eb221fc2a5087e09f2356cc9103e23042050c1f901410a96077827d08b61abc2278409046e0124356800905491ab622d844f0bda06d41b58379212a0b9a227c44f1896075c60f444f83ca07c460444459922079461d42a5846e0a942f681b5081201240b0834b06a2044c5dc865d096a1e1a077c27d089e116c357809f02c2057c5b18b57088a2d2c0f181d916a62d1c2f68409046e03bc1ae8045001206d41528b4116de2ce41a5835102ce1334089902f14a9111613e809f087e01bc0398ff5167910fe22185630ab22e4482884a684fb10fc13e84448c072d2c0ec8b46888b017c301809f0efd09f621f8603088a212c13e444586e60de419681f903c2312c30d90e100ee1ea4487841e84fb017c313805f0c061abc1be8373192232b42228c4b03ae307c11b829f12aa127413e4445a1fa41ec5fb826702f22eb221fc05f013e111435687e9109610fc0f890ef11d733242138cac905b17ac20147e980be027c877877f8c4e2d8a356c6af013e17b42048237009a012402281b5054a1ab48778ffc8d5b057c03d8bc721de0d445c389970c4e32d2222c6af013e158c1b5855906e60cb422285ed081208dc026829f054a0f7c89486590c6e129c1338ffd0c5b07e40f08c4a888b1abc04f824d0c62028221fd11f168d09360f781f9168d02865b181ed183d027e2b18559087e027c034912d0142186c5c884a6814310fc050809f00d2111402f83150d5a44b42b18559049a4294253806906e60de43168bb08d5b066c0348bc918fa0fc48708bb121b200f40458451821a056218ac6a90c1e3e4204fc445013e10fc58780a1022a2d9c18a4445813e10fc58780a1088a045422f8314888b)) (q (ReplayFast.packedGroup 6 0x343612c8e969a130e1c1634d058c8a122a680c38b0e65095e1c8825699fb185c81f47858ca61e1261bc45d21cd1cd61c887349667165c61b463f9666190c31f4b3396662b4267ac01d002e030a678c6eb0a261c7a673c6cd160919d62cd85cd0dea19d43a746c58d8a130c15c4ce3856e0c8a66fc01b001a02ca666c6d50ae6035c8f34cc58eb246c212bc2a904ad32261b082a7191132f62d8867a99730ad41924cb587360f8212bc6e904ad0d8e918836296270f0c5894cb18c1a1732652c4bf09a132567cc80c897db0ddc5f64c8d837a02ec1394adf9d9a2b7c7654c89864606f412e4c8587661bbc836840a990309140228c778bce06e263ac261224531b679290a91e3531a67ed91a098cb178c31585bd0db131862bd80d924110c063708504824b0aa443888730f761f143b982c70602049438f4c5d84022e2433c886098af3f848fb874e989f15ec586d1c5240d0cfe0269026866f0cdc574833f16190cde198833715e1312e00680150105311e2bd91e6988701148c04c3f808a010c1714c3b8dd246e261bc4a7082e12ea31cc639094d30be00480f098470b9c02482e4983f004c00480b49837007c00880b0983300ec8984c158742305260bcbf1007e0b8a60ac0e904162b72608c623237e148c36691989667192459944e98a7e13a2606c5e70bc60ba2380c5c30b761c0242cc64517a917a62f486588f931f2442c4c098c321c025f6c74317d930060ce819b04e92ff6261811297f71dd43444bf78b321d3a5f9cecb1ca608646d74bf185c62f740db4bef8bda19625f6c26f06451fae39387ea8cef19dc13c4beb8c2a4292272c81709c92f9e261856490bb0e840af858122c610f432f885d0edd082e5ee820b05c52f963748a7697bb0b8c2f882e697af12c429d47ff8ffe202423e85478a8e133a5eac3950442420439a4bcd8aee190c39a4bc7872a46fa5e1c5730e592f06267854708f514f629e8732977b01b40894257875e3e643e082570f950bfe1df82fe97770efc3a9924c97731884347453d8a7a1cfa5dbc6eb097e144c08084e8976307bc7484bab9aa634fc0f78d5685ff1d4c17f4b738c122dca5d4d0710012417a5cecb9d1cae47ac6b24b9d973a07940f88e40974f08d41714ba580ca01a413946778cee42941394ba3821241f25d0c347069229b2588c3af16212e7e6b58e9703ae397a5cecd4103b235425ccc6150cf51d362cd874d0e9619cc37a4b9783e607dc0ee8e9e972b03a40aa4b918c9a11b42e64b898cf2408430c8822970f0abc1904b858142090a5c1c39f01da02a40b74b7f96f62d540fa8b6496fb152c2a784a696f72d4463181f918e52dce305874e812f025c838824896df328c68181ef18692dae22f863096cf13142b24b53876e4682168c2d107052d3e7538d5d03da39425a5c611212e1bf25a3c03b04852d0e1df83de8ecf01a48a846518ca21d9a5a0c07315f12cf67f08ff7039201cc2834b399d4e3f847934b1987161cc2589c6f70e9d2c46374921c84af095c39d477d873e1df41714b0f869a114217fc66d05fd2b5e032806d02ad2b1e08584190a0d2b161fc847e956b067c43742058e5208141c14aa980ca021a3c3c0af0f0d0bfe2cd874c84af0d8412b82fe951703048804a7f82c20ac47da4a778d9a148c9024a7183420b8a12dc36104b529860d6905e94ab41c4004906e94a71b5c1724a5180e607324bec6d705cd256607280ed004925562f886d69227040453b490d86ee0da417248fd87e6371247aca6101fe2c4a31fc645158d11b6236863e90df0ac401247878b0205da37ac6f50f0d21760728024904709d44118278903f05cc40f81749077011442e483380de42c2411c06f2149207e02180b48feb05d40b9804320dd1fbe1e28ffa8fd70acc1c147e98b6a16c438047e38efa0baa3c7c39f0f1d1f5636085cc8f4b01a40e4479586c209723c7c2450f170b341c14789873e1604057817705ae091a3c3c6f10b9911ae102846a8f0b0e8c05782488f071ecc5454781808a456a3bfc64324811df61bb824a8edf0e840b94767873e0a5c0d7820104891d8e1d991f08ebf15a490a420f871a083a356c58714a5197e005865e81930edc06443038b0a0c0a354c05922091a561e187d48cd30d0c91340bd817a2b1201bc037226918b62928a70881f163c207440b8766102a0c8c06b032117ae2ce8b888b5b10c485544fb806e3a1a194c0610651122e1c58fb088933f1c81644459e261c1c387870d1e2110f60af881e836317bc0d8441180ee21ba0ddc04d0375103e1dc873c8817162c8d544098b2a0f0c3a5435d874647fa188c75301f10c163b08ff885170a2c81d43038a1e3efa048c27504f2024456b424d871646fa120c51d163108f6182835f060506c6025840a832f065c0d881f703ca37320d8cdd303ba373a0cbcd251a4e077c69441959a4a074c691417d9b9637340eb8d26826f2fdc33f8bfc805305840b18028825b17a484940df8b521d62062c1810312270a05ec42d08663292051c0090076013a050c6530165027e00c8f7080fb0614528402d805a267406a89b4805b036406b899680530664022802480070004001802d00fa38f4047805b009e01dc016807d011e016c0278e3d00de00a2047c08f18e207c4606408f83ee2e52014c07d0ac6156401484a680fb00b404f8ad9169e) (ReplayFast.packedGroup 6 0x2e5229dcf950b3a14ec6bf8fd517f935fe7ca839f07a22ff41008d7f048a057c1664bfda4962ff23b7c3f50b9216fc37e8500859b0e7c16682d70ede05bc2a88f8492b325640b94d7f873e02fc100916f048a01140594b97972e3cc42138f4a9aab06741224bf1972e35dc5dec4251afd2e5e21684331e512e46320800294ab130c75844a18942064435b86b11aa60d447e98f95077a492c419cb97172118b60868b8689431adc24e86b1094212b441984b10322167429d875d07323e541ee836f077a295473c8daf177a492c5f880f102ea1534281862d1aaa2e42817d00b08061da42f782e8a04f409c0f981f51b0d409e6b681f71e193f5e2f185e705c920ce41983db1f5120ce2588d6f204e1ac424e88329d5f355481748338b3a14ec1a588331fea2ff66aa8fd69067165c03788330a022ff42834d559aaa07740fb8eae9aab35540ef8d869faf3f5c02f502f9ac63b840f28e8ea04f35bc1a5832d096206442b6862d00be3eac2c3859f104a20a47cc87730c4e1db439086e7141903b60768404860f0ecc8358306a02b27744f8828314411f8e02687e2818b03140c289969f671dcc3904fab831226ba6b7c1911aa716743ae49738ad615a44b940ed874203b4023816e972f2e5c6b781df03ea354a6b7cb971aae076c6b7456f8ade15a44df477d807e1df2758c2b122b939e600580090185399e0c288e89c9305740ad80e302392a660c581851531391e0d882e480fb062c0c4807c9ad7124c279841d1abf43dc0274d4780d6351601f8086832306443a986c68deb1bd43a7478b807e2aa216ac2d50f15350e39282af227d2eae6a28d471a8607640f88baa9a8f35140fc81e31755350e6a181e51c8535166a28d4703aa07b45d54d479d3e075c6b74d459cce39240f08d4698db31b46a281d903e235526a2cd4503ca391a636ce791b0e075c75747e3873e011c02587e297232e447468e9103f235425c8cb911aca078c6af4b9183ca07847644b1d8a2a147458e4a65883e16f4262489d81c603ac545486f80da01bc5c346c78316299220dcd6b18d9064635b819084830e840af81979f9a21bc1c141918b3619b444e83a10ea616747d48add1f5603a42a784a70962065c0c89024832f19b42cd889d07421d4c7d48fab0a9e12c402f8fb3094e40547fb86b10d56153456e88fd095a16740c88197204e2e0c202818b0482106c4f181791d620944313814b1c31106e3368b9d03320b340d782d9045a11b45c886c70b9a106c29a8ee11daa10cc6b150278ea6062c5028c6d0c4e3a440df89e2a04b05740aa84f70a69405687082769fe7451c20b8ff498db31b44f14eb184aa09447584c5d8b7a16c436b4ad78332294e0cf8a52913b1adc7f98fb30ea63ea40748add18ba41c444e850d15ad22761d087531fe63ea47d5854d15ba03a42b6815f0b361c942ce907115ae01b4032807109621aac29a81550a160cb437087470f1e0ddc11682eb0d92162444e4c5d878a31725c8c3a102be19b43a386170fd62e427fdc6270e45294e2e585b914a536c66d882191ca93fce7f984b11feb149402f4ff38ea612b40c58589139e150450b4fd79dc2358c2168eda848314941204a93875e2a4a7dfc51d13a93ece3a98fb29f6b12c40424fb3878619b42cd874f1f663ea60c48fa89f670abc1d080e9069a36d27d4c18b13413c9e2ad84a69b6b0b9c35e897c9ad70a1c14689c892fb2f744be4c6d8502273a5fdc015001203da489c58d020205fa417c3ad105e468236ec5c90b6e1b723d8c7b124251e1e4898ff90b361e1a165c2cb058d2bd63678af4979b36d40b38e008f0f0efc3a586e101f2198439289ff148e27b41448bfb02be0e747d983b5072231b450782a923922a4c0fd81fd0f860e0c4ec8f9b0d863bc43c38a33179a1b5451d4c6d93fe0efc3a586e120561bc4520858d0c461b3c636871d069e213c42889ab10223e6c07f851909d313a47ef4bfb93da27fc1df874b0dc2270c5fd8a0f06620aa41d78a931fae1f0a5fdca4713fe0efc3a586e120561bc4311834317f60d3c636c9ff0d9e31b25fdc9ff068629044e189ab0a3235aa489c91313fd2c9e5fd8874922729244898fa92362283c1d98b2713d9244e1dd8f27073a0f847d48a471e4e0a544f6866504fe3e4c4898a329f533ea45234fb3873a0cb41ef4fb183fa0972593c58f164d097e3da87c104bd2c9e1988b26992b466c79247b1992a1ec2793c9ff06863c9a7c8c647013a087a793ca471f223c9c8d88fa89f23291c7c88fb113fe283c524858f07722c9c4f64f91948e3e447d8c2951f5327fc33489d89f230a7c1cd90091f1b270c0c089aa9ee3068c4ec4f27948e29244f686650512188c77b8eef207a182483a4f1381923f6c3bf4c478d9e311a788cfdb0e653a1e08481c3064d395e36f918b02dd244e1c88f9e91eb244c47a4dd38c42017a6e7c5f10db1339e3678ce69b9b404c18e4dcb873a2d0a6aeccf51aba17325decdaf1779244e07e89129b8b02a4073816e996b0efc65a4daf8036005406147d59f8a1f542b24d6b8d9e1e7a6aec09f003e030a69fc59b093603e2694c39b1685349e36182b8871f0e3c2ba91a28f2b06fc19d879515251e960e487a500e6055212bc25723b534961a18af09a471b5406891e69a2f1b3c3b14c8582023212689c10b00ca056a687d1b507bd))) (q (q (ReplayFast.packedGroup 6 0x108404584f500ca155c00c80570e5215843938199035e199c66585e70c261732333c4f500ae01a462281e31916054c33341af89ea01a40d78429084a2cfc19681e306da0dec6248c41029e1eba59fc36d06f6199c0a9814f190e1ebe82182e68ccf015c210909120d506be27a806500ce06bc3d584f500ca015c21085610aae179c8c741af89ea01942ab806700ae15840d787ab0c27182425341af86ea0dfc27a806500d209cc00c87290e4e06642e685e7035e31cc7e9841a89eb00fc210808680af108402b8d4709e917f60ee8c7280af17f43d6805720ea32ba2fec057084210d484885d58e4e1c9465585af216632fa2d7c70f0e0e321c16c8cba89eb015c83a8b5883831c1c5b8405783321c9c39483f10382173430985f70aae15442b0838119fa35bc02b84330baa0f9c2108d47169a2dd45b6849d167e096427a8193211a05145b486350cce20fc41886bb16e2078c16c8b5489eb077c5a841c180ae10bc219842100a317c42f685d507ce127427a805100ea01dc0358b45169a2d845b48b71167e17f424d8b6d0c6a09640e090bf16e907060c986bb05f616bc3d781c089eb16c420f85f11a8e2d845b884f50e0e2dd202bc7ad0842015c6a38b648f5b06642f38bee80af10c42108cdd20be015c24e87ab975e1e360bc8bf880af42fc67f82d919f61aec2ee83e700ea1ea427b90fd21ea17dc24e8c4d19ee2ebc0c9805704b2436417781c10f561eb4418878d0c6a33cc02d911b171d43660a58116a0bf108464987050f52186c487c1e118991c16649872706ea0dec487832120be1c9c39286170e09243e870890f0821435e34f8cd89adf1ca439383f11add433e1ee8702a18f1c9c4aa50c18e4e1c9430c86faa17f1c9c39290b2a16f109427d50b38c2e13d437d50b199a642be3898cc6a157334c3838cd4a1471c1c68c42d98e4e0b626e7c72719aa1c1c66982d985b2373a837c42120dd425e3738d2099631ac45bc4bef8e521c9c1f88cb0828b1abc5f74119818e051408c509587e233f2849c7270dad2fbe3948beea11b1ca433e867f16d22fbe11b8beea0f3126c5b6507588424242382c4f50e0941c62168433194d41be848904ea0db330c2138b78953f2a7c5b08cc7084e32aa54fca9f16b210ac6534a9f884610c45ae4a578d8e28740c189c280fb01f452b818703022a7a82acca30e1e3482650cca120aa323a835d06b084a10a4655506b998e10bc653505f99fe1c2c82dc95519f5416638c8cc6a0af1c3c3868c8e99431c643868ca0a0ab1c3c675504f999632bc2138b648ba717542e98cbaa07f08546d44d4580d23512279c5a509e540d63228649146940ce1ce816ea04f276c1468a1ea04b0e6c14d83e08deb0f0437a4ff5805e17641ff44018bbe1002621c2d918853fce033803d21bd353e7f98ff51b092d3e5a781e103aa353a7facf2f08623d427f9cff31b16109c79b4ff3884610ac6be483b83aa3a5a415c23510751f9e3039054806b11e401a87e71055105654b84149f0b00e40d54b3188f208645584acd959a19245984ec79d8e3e2a5fdcbfb249d3ca66bf91329e4f3c9c6a48d7103aa3562793cf2703da07847254f279cd2075c75047a79552129a200c7a7080130be00a8c2e9d8f3db42638f4688930e1c148864508913ac62bf81769633188c19d872290a7214c58c4eaf8a3a1b342bb84bf0b0a4864412882710123e6c267872d08e61f3a73cc39b0c75399e1a0882e9c930ee48d04e37859e1b548eb4d6b877205fa0d9c1b3036a00242d890a4976f16345db465f82be197a489c3b1122535561be80030c820dac1244c6d8b1e4622048cc010121119e2c5846697af01d471b4a23875a288a463c1850312231a5bec2e51ed60b8a57cc3950e6129569078a7c8b07062c733422581c62952036c6b70d3e01b2039c07320f101b603682250b3a2f5a036c1910b3a39240c8859d0eba0e641ee83750a4a3e54358822500da167425684b10d5614d45be85831ad620cc3d28fe1028a2be25becfad01d240945be42cda41e273a112c2cd044a31b414d85251f2a1ac46aa815b245a20ca6aac2cd044a31b414d86b10a4a3e544198d55167a44f2636c2cd1cf23ea2166c2cd18da0d443634e4986a21d72636c0c5059b0b341128b831f2612c420286b109623fd447ecbfd00bd0b3611281910b3a1d74358815f06960f4487082cd1fe631b2250c5970a0508960368225094205740ad80eb01c603a425686b70d3e1ac405b8eaf073218ec7e98ad71c920dc42cb810b013223f40124e4982b6392403988329d5f08942508e7982ba03a436345558aaa3c9a6d7c075083d35fe0098009016135be30d85cc9aa7307c0ba44a19aa612c42504d538d6e1ac41128d54863f0c7c28042258d3e06442ce822507b61d72112c06d032235fc25684b10d622df46a9839907a20d441a580c502ea207c60f8d6f044a07226bfc19109621ac46a9834b21c235be7fa8eae9aab409c7708d6303f23b1a3f1c7e308092ff65cb8bbd9aee2ef46c34ba98b62107a5cad0cf094d2dfe00d800d01692dee06580f094c306646aa49a3873e091453082488a77079461c4097812e2dea292c39920ad03162ce80c48943149429389a2812f2dfc0f981f7192501b62568d6f09420a6c25886ab0d6212740368ff50a7501b61cf83511faa405c04b8ba900da) (ReplayFast.packedGroup 6 0x124002850d081a1c9c2ab87250aba1c4c38690c716e2346c0f2885b18b101268638005026a01246578cfb01ba1c5c64940dd8bba015c0d78bd3006e1f943c9812b17f21b3c06e412b807e45ea024c005007e015c2fd85d3009232ec0a590ff17fe45ec024812b0009052e02b87ed1fe200dc5ed81af02571c6464f40498e2600160e08329000a012438a8c8e8093001419481c100920704081c5a906da0dd439287590e061adc1ee40498e2a328a002c14b026a33fc66e8caf0652070402b872706ea1c941bd80490b6217b437d86fd19e6136c27c82ef17f20c84002883716c90016637800519ee027e3518bf4800b324c095802f00c217741f480570c0218d420987ed0fe21fcc7f8879707fe040c00286cb103901260a5813519fe070466e8caf06521ca42b087270aa206642fe8049036e1c3c30c85cd013e073463781450f02414414b8cf309222e3c67b85d708f225e2387cc93189a07842388b648bfb324c36487290e4e0db41bd819905ce06e4008803f0b9a2d9430c890e865304d4393832920b5173e35b80de8653318c0e0872712aa327c0fc81e316e2319c62c41c1829604d40e082d9065233ec68d87e118b207948c28b70865307040a58135065233fc1fe8b751a42037c35b81f718fd0ff602b88368653070409a80570e1e1f842e78c4d07fa2f4c0a8832922ae1adc2fe8b6487fb0ff465745cf8fc2173c62f86b7187207dc8c28b4c8fc31c9c392861906261bf22e7c0570b9e1adc0f281df106e2d422e7c1bd05b2015c19485cf0fce136c59f845d02a614e2387c1c1026a015c393872501be0ca42d785fb0fc21bec37e84db09f20c4c3878c41177e2fa427d806121351f860e080df0c32317c0e08057026a037c19485af0e1f070416c80df00c6015c88185cf8fda3fc453945af995e2f4c1fec4fb0fbe2a5c1fe86191e4631321fec7270e4a1bec37e84db06261f9c6264329826a015c39387250d6a0b5c0a8918b0b9e16c42f683550df60c4c26d9157167e32bc5b28cf3189a00bc3f381dd0fda31cc7f8823507fa11e45c741c18296103402b87270aae1c942ae8cab19d60b6467481c1179e1ad42d886fb20c61bf20e0c40d0e4e1574392855710b631243f084fa835f00fc16b814d189603d20a5c135081a1c3c3c5814b19ba06bc231414b8f161c3c09a82d908ba052c0e08b6482972db4387878b05b212e409a814b153e0544370840d0aae1574194850b0a6d0ca635a85b105ae462c0a8901b189a0d6414d85fc82972db4387878b0b5e0b6425c8605026a015c6588cfb17a613ec3ef8a97065224145fc84db029614da658c2d9153f07dc3838a9f0d6e31ea387c1350e1e415c66e4c63a18e33a2387c70f16da04d463786b718c531be02b8837012d318e09a8d028e1f2db409a870f153e1adc631809703be11746a28c3c8b5f04d42d78cae98cf11746a24b6d96da1e2a354c70701be1aa25b6cb6d01be04d42068cdd08c6415c0d7c3e3035d2fd6394872504d22e625eccb69028a2d425b6c135153e340a59fcb7903ca317a54fc6e107f60b6482a4a739a3e330c85b8be28d6b012470746a985b233a22ebc6410ac215443408c73046a12443d7447188ba053c04543fb9a061c1c68f40df8e4a037a0d7c70719d104d63c5845b035e179c02b81350d52424c53983fb195633a42388bcf053a1c2c647447189f61f7c54b83290d6a2fd21fdc6a90e1206bc354878b08b61b842f390930e2242ec3f68ff100ae32ec64f83fb053a13245ed43fb805e3fd41fd85d708e2410a539cc6f0e1231ea35ac1dd03e631248538c8e8d5304d43c5845b035e1aa420687270aae1c942ae8c67197e216c0ee8c408d531e2c22d855d0bce424c09a81af081a1ca439385570e4a0664354860b10b6173453986b518b2077463d4a7398de077462446b5898e22b2354c5e7035e31fc354862b0d623482354c60f03ba316a09ac78b08b6179c0a286b50c56182c84981350baf342c67085098e12001a09ac78b08b6179c84981af028a1ad481e862b0c1614242fb821b07d218d409a8cbb1956310465f85d7032642ec35d91f2826b179c35a821b0e4a04d46778c490eb60f6c0f08c8e826b179c35a862b0c1617dc10d86a918b204d414e81e1193d1aa62d687df152e1aa209ac557081a157428080790e4a346c68f8bdb09ba1d6c264813514e60f6c0ae450980ae32dc6728d071a3200bc2ec90bb0fda3fc428480371a2a43c45ec47af8c86229a3c5c05700bd06be0d785e7081a15842ab845f168a1e2c25341af8bce32c40d78b710c6218ac22d860b16c21c245ba41af8bce424a02bc42100ae06bc3d78b6d20162a7c7c68b3f20d9410e39486a70cad3e360d7842116da402c02b87af153e3d1659f8cd896db108484887af035e015c1b68375153e20ac5b68f4507c22cfe2d48b3e9e8b1c9466c8ebd8d621d6a5b6c7af035e015c54f8b6d096e3d125b6c1af0f5e2cfc8364b458c123af2415c5610aa205144158490967f1c9435887588f5f1ebc0d7805720dd1ebe0d78057084242443d5d07116ba10945ac46678e4a1d62309c0c51f1913d67d489ab030e28720d7c057084200fc27a81af18ee0cfc3098ccb20d6022c0348c4502a6078c645461380ae06bc19f803f18ee13d4032806700d2184c21287aa8c2710846578c4120d6427c0f18c86835f)) (q (ReplayFast.packedGroup 6 0x62c1f8801907e6007c2cd866d094e12c418884ad128a2524189856b0a1a030c7fc85890322167c49491c3104d1aee7458ef903a63b1235cc15f0b023f12354c34b07bd1a9e5ce888d051222f231ac5750da63f021fec39907f918b63bf864310ce200c23f46198dce3f6420746099cb639340ee8d4c8bbb0e2c90644c787223f1c16741af8d9a06ba1fec2af06960b9a0c9c2af069603c61dd8320810b02147e283fd03260fbc660815f004600440788be1099a23cc0c088d687fb0fbc660815f0baa33b426388f3030a26120c9c3ef010a3f1466083f119ae0dac0af837303260ff40a7815116ee0f7c21386b90a66017a1fec3ef19820dac0af837905ce2f841a884cd11e6060c4a74193810a3f141f78cc103262f8426681af8d9e24b20c9c15f0046004407b408586f60db40028193010a06bc2ee8005186a0fbc66183fd17c517760028c3507e233641f7814f02a241b465182bf00be14c430441af85d6054417240858d9a0fbc66185dd000a0db41bd81af125a0b9430c862d08420212316c4db07de330c0028c3507e233642df83f5006a1f7c54b87e718be1f8480d850a8c331c944c585bf0b92260437d90968c131c9449a85bf0b921bec84b8930810b0fc466c83ef00320044042906c835f001461a802300220aec16180f517c5064e1f78cc30baa33bc2638985032633bc39285d5130a0fc41fa81af0ede043428145fd87e60fd468e8d1f0ac917ee413859e8bf3258c4b685c50b6e0fcc1fa86570c86000468885648bef15642d545f382be15fc0a545f1852a3f922eccf1d1eee1c647b445d78bae25e432489188baf190c32289108bab12bc2e845d38b22140a2e8c31300bd16be1a885248b5b05e4715453b8032004404344fb8afe16aa223c8c711b50c4e00880190842021c189416d873605b21ffc2131b7d0c4e1f783f106260f8c21085bf0b6e18a41f783f106260f8c3588d4e87c72e5c215843508623caa189c313088e1ac41f183fe888f0fbc1f88d4e87c70fc41f783e30803108c2148d78807300e420043ff87e20fbc5de43fd899a0b0c49643138b6e16fc210831307de0fc45f886291b0d0c4e2db85bf08420fc41fe842306250ff61f783f1084216fc2db8d751aee10a43148d7887c735d4194c42f1b010c4e21786291b010c3645e864511110bbe61d91a885b316dc2e486d685af164c2b2429d869a18b20f9c57b2402430a0e0c4a9114d06be28a89808327149c46b414b8e4a16547e241458312061452c413f88be0c3a09ac30d200104ae03490e480af0e7490b4053872a19142b6873280a318dc65e8656809b188c3138b2c806b00e41ff4005800a00be02685f3107900160028035005e01440d78cca80a3179c3d68b5d08be2d140a28cd0805f00d409a800500ae00bc6538ccb07ce17642f38051053a0b645e58cd309f61f7c0298cd900f31ac431540538bee1824305860f19a2335462286350d76064c3b24051800a322c7a28cc700a2182c3888cd480a30014645813503321c9c39485e70b9a001465381f318d620ac3c08b8b08f2229a017c0350f5a32bc028812b19260784626861b00f21eb483d8267175e014c0cc8d6f0be233ec649802f00ae04fc82485ac825701443d680351a06027e39280978d6e42f203cccdd08861ea43824051806a1eb463981dd01ba313201ac005006a0144653849b196d014601a8051000a01e404b8b5d19160ff482c407980f2025e095907880f30b640028b5d19a60ff48574051806a1874002805700f20144668809702960b6404f8cd3198e118c26390d71655052e00281c0813f435c06f8cd8812f04d4002867d0d0a3364635809f188a025c0f08c8a812f001416c80df2161014601a805105b2126c68a809703ca315204bd0e10626428a028c035093607e464d40358c3a00d40a58051012e00d402882d7029604d419482ef1fe20f8c22384430f15111e0fc8c87191e327c3ee90f117890f8e09a803505ae01440a5832905de3fc41f18715190e16b464743e3806a014438a85cf19450bbe2fc867f0c6a20fc0f281f905de30f2194cb550e2a431c5b8405185ae052c02842efa19641ea028c05116a2037429d405185b20fc439485610702155c2a8819906520f8c38982ef19fa42fc3f08c4903ca01442ea43e396e2346c0f287e118b10ca616c861d07f61c3435b86a885df33ac2e78d2085af052c0028b5d0382079462287e11b9d07060fc8c8a82970014095814508ba331c0a587191915052e00283e30e26334a0a2c03f0cc215842ab87a68257015c0954035828a052c01a81f716b100d60a281350ba2015c01a81c103ee2cec6218b710e0e2dd40ef8fef169901465b0844300a1070613f861d012d051600281f503be07dc6458c4505de2d7209ac005026a333c0a28c6b0382332c16b8b5d03ea077c6458c4505df444c1f190aa85af0704665814503ee31aa0e0c14518d617b482186a716d62d740ee8c450952407209ac1990f5a04d467985ed028a35bc6398c4d03ba06be0a58b64826b04d40a281af028a173c68841af99c21c4c8638d0a8297111c6a3413586fe0dd40248057026a30e40f2812b17b104d602b81df03ee2d34095c44700bd03761bf83750093401483d4005826a037465780050a1a1034024846300ae431c67d86cf0e2e131c3848af7192633fc16b85ae81bb) (q (ReplayFast.packedGroup 6 0x4ac5f180611986177c11c8cef084600dc3ef8a97015e317c03187e72142136c2f98d20815f0c541618cd90996340c11c8cef02562f8c0028c3500c2330c2ef8423006e1f7c54b842916f2132485385c52226301c0578b288853001461a81d72176317c3f08d208473132c6818005186a16dc5bc81e9085101862658d03000a30d403082390c1e317c0e98429a1de320a030c011058633642658d03062a179489c8d210c0a04ac5f18005186a1ca439385570aba33bc28084dd085201844b387f10b9a1e5c3078c5f03ae018c5bc80410112301c17d90fa885333bc2658d03058633640028c35085610a45bc8c5f03a6172220ac4150f4517ce39387250c161bea2e2c5570aba1712030c7e70826317c03090a7180d171685387e10a15132e2658cef0b8a17ca2eac42d00bd16de84f831489970c540028c3503e2427c5bc42c3862a001461a85570aba17541618d0303d607640f88c8318be2de420890fd0a0a054c2db42c382562f8c0028c3506da0dec306884d1a3e0bac16184cb221e330a265c01117c6001461a8d1f05860dec1b682eb0e521c9c2f282390b9a33bc265892a8be71c3469045d5862a171468187e118be001461a81d703a62de42e4c13f1905171618a8005186a17145bc911303b2317a2e2c00503e230d218acca3000a30d418a81ed16f10c566518005186a0c540f38c828b7f1b6c68f44298022066c39487270852108c6818cc30c1e17942e643159946001461a837f0ac20db42a8837b02562dbc0ea8be305c6317c15e8c1900d20c545cd87911a22092c2488b3119850c3e2d886fa8257001461a812b194607b40ea8b7918be00f4898412b800a30d40958c830b7e2de40f8830f1a0516fe0a6808a8257001461a81e903a62de40958c5e8b6f001461a90ef0116340c0f88b788a7700a412244a7877e2fda233c37706d20b8a16cc2d91592060c54243f38346087a014c0110052013a1f8c6bd19c50b660c2818b14f906be0c281891499069e1a6917e810b0e1c0d34011810a00420c8c6e714450046008818b116d052e40588008023004444c40c38d9a15cc23340af89c63482008c085116e1b2c00881af0b0202bc2ea4011818622f40d78085116e052c2e285bf0b6e0fc41f985c9114e15ac0c8801103a2357444684a71666166c46186650e05008e1dd85f2803f0d2c80640198b0e0322008c1af029616fc00883bd052a08041aa88228023008c00c8011003e2eca12ccdd51a1a3bda0e8c3bd052a2182061c0190b7e1c3c29d81d1010a22dc06185c90dfa06bc14d814b0b8a16dc6ae82d91186224c45686e90d9a37a444687391d2a096477a47398b7e172437e814b04a2095446188930dd23afa29dc53b035e0a6c73c470f8a7606bc14d839b029616fc00c83bd10c218ec85246dd90ee1db22f9c34b04d506be0d7853b810a14ea223d065088e079c0f581d31d3d111e22381d517610fd62878876836f1db48119218835f00442db81b7010a22dc2f982d90d7206bc2b6888915f221a4402858907ea167a35cc35115c11a9e687808c8d473f7c28a91d88d3715b48ec80528c530ef414c83dc8bfb0e7431d45f3810a37922eac085116e3f9c36540858baa16a4042449f86fe127a042c5d50b4a16dc2e486d70b2602120c6cfdb241d021604285fc8297063445b84b30295175e0f481d303d6355a223ce8d03b23b221f7c50f0b3d0d561a78fd4831b063436e430d8a96142a0c6c18d02961a8c34f819105730d44046418d8296030c33082b906aa063418688d2831b063444c43558572052c351869f011a0d542ce83bb07c20e7422342b982961a8c34d869f07de0ae22e8ce5f1d06077c72843ef8b6e172436c8011011a06e41a781af0b7e00648528f811d8a076474542b982961a6c34f82b9018619842db85c912e61b640c5895f1252161c7ef86cf10be21a47c08f99100a1ce4386859e861b23842c383ad0e7e23344388f9b059e235a0e0cd7d0382361215cc4ad0295098e7889244838310946c9414b8382052c131830d0b8a16dc32c8c1b0e4a0fcc1f786cb116e16542d28fc50922175c00041c184c6052c392830d0b7e16dc01180190022007c2cd86790d7206dc3158bb30382117414f86a6838317cc25d414b861a098c0a585f30e4a166c35c84bb116e07042988190838312ec45b81c10ba222b20a5c263061a379431487550b360efc3a5839b0b6e172486a814b0a5e402484c414b87e2006400883ef010612bc2d2805f029602f605e82b88c533f8c2d2814a8bf30e6c8e0453b832222da24fc0050489098e2df85c50cf60c3424f8263095e12ac2d285a90b7e16dc1f883ef0bf21c3c7e2853b0c521d22387c5c50b6e195c0008fe32362175a15cc8eb1ff9098e45b85bf0b8a19ec18680230b921c3c1de86cb0322057c1ce875907be0f84926900902a2098c15c900302e51d263d5904e8e1f1b7445b4705800a0dfc1b682950489174675788b087eb1474456430d861a230c2ea88b70cc217440e0856b07ea1c0e2c3924514be21da36ec18b11310fd62ea88b7061a165c1fa83f10a060644086876e861b0c3445685d5116e147445e85c50b6e195c16c87af232d0c362ea88b703220fbc36587250b8a16dc35c85811f263eb43a486dd0cb222b41868ec68d9706144424313873a0f72188c38b0efd06460c4887e8187) (ReplayFast.packedGroup 6 0x3bec77783510dce2134089893d089a118428347a38b8216e40cd819907a201e4223473f8b960efc1dd85c10dfa16e40cd81991d2e3a541e884471d1a18bc0f687111aa2118474746bb86ca067c0cc82e507a23be212ac097077a0eec2dc85cb03321ce436c82551212249448f82810346396a12ac097077a0efc35d893304aa246a35dc5b90b961b6404b83bf0776170437e8739077a066435d8903123a068c3748e888d7716e42e586d9033606fc3748ec284b339ac76682151e390956491819b03320a040df81a31c81094e49f8189119d027e330825904aa094c6e840978b72172c35d836d012e1b6439f83e10e72171c0cc8c2d18f60854685809f03d633ea39fc199012e16e42e586bb0db21cfc6168c7b0336074c62c412b8336066462f8c3503a6320a04bc6bb06da0f743d1835106961aec04b872511ba250448d85c10b7218ac0cd819d002e00840958281124609d434c811301fa301a04bc5cb0e4a170437e85b90c56066c0cc812b012e317c0e98c34812f171c2dc819b033a066434c809704ea1e9c6148c0b1862094c374891e8f4f066c0e98c5b18a21ba410a8908825717042dc862b03361e5c09547a38d760b0e0cd8199047231cc60781d9187108e60cd8199058608e46104797801e005c7da46bb8f2e0e741cc86bb0f461ce42dc85cb0db2003c0cc801d01621e9a3cbc19d033e1e5a35dc7af033a067c35d83510732238c1c146bb8f5e06740cf86bb0f2f1e5c1c146bb87ae16e40cd85cb03321b6439f86ba8f5f066c0cc8447011a1ac40cc819b088e1eb62e085b90c551e9e3d38219042e396a3d3cdad042a36ca304c739027b182409e8e9303ae35a22ebc5d717391e8e0018fcd07321e8c1eb87a68f57066c0cc87a91cb517460cd81990ba11e9e3d388868f5339fc0ef8e4c8f4f223c2dc85cb03321b640d187391d151e8e44783430f45084e7348ecb042636da3d1c08d0b8e16e40cd8199088e025c7348ea103a63b2a3cbc00f002e00740af80b1009d160e0ce819f073629845c8838285db160c17688f8827b07a40e98d5a82771e5c099813b027a34ba3cbc7971ada04c46984797827204bc6ff47938f261e5c093812f1bd51e5e3c98d31024234da3c9c133027604a469647918736003c0ce8199003a0a6c5c28a60816b0e8c05a478d8b8e16e47c983a30cae29823c5c499172903c60cd819f01e11e0624d85068edf22543b2c18311011d36007801d0162458405a47498b72172c36b47398d9e1ce239fc6cf120d1c3e0af870e8e731b34495470f87760e747e6470b8cde1d3a381ca490dd2283a37dc6fb1e1e1c2478e46fb8e161c447b44315a06a274c32189da84e709e418a82728deb43840e84693880235d21bfc00506fe127c121869301211b2e009800901651af608083350dd60ec47d34675855e41f2173c2af069a0b9a326c5730f9918361c38e6685070a0c81d44838ae20fe42414605859e17ce7f692188b9f19e42424417882e128205fc201014a02fc04c45cd8b2a1d541df874a85eb19e43f7423f8afe490a117c22f047e0e0a178c2f505e23a522e4ce2305e6385a2e2c08100fe009201ac5df099200d2008c0110de916de00889588a03004455a44cb802222720cbc011032d090600882408853004433a4375802221721aec0110e990c860088a8a812300440484315802220e215fc01106b9080e008864c81130044101404980221732012c011004900de01b80890b9e00dc04485a900920db41ba90ce857b31a412641f7897e037e2b98e3681bb454419281c881130224024800501ba30740f78c8e81bb0374044804901be1c9c2ab87250aba216c65040df8112012400280df0e32304a06fc0dd0112012406f871903e22d5206fc41121c2022c0868c2b2261037604480490173001406e80b91825037600281ef03c6302a05cc1ef03b230f2057c0af1562190c55c40af8c9219145804089811200dc8948089006e01241ba836d07ba1c9475e409f8bc2025e35286588113012404480051842324c0f38c72811300146108049192602240f68b648113022c01b8049000a0db41bd86b7011201ac06f809f012e0b8c0758086813f01ac0028c2119260af49278bd2812f33741b6855124a205045e98173012e32bc26489fa81131adc06f8ccb000a3084649836d0aa20dec66e808902820b8c5e98173057a025c657842309922bda04bcbd3000a30841bf836d008202e42028cf3091a2e3c1258167043229ea044ccdd199600146108c9306da155c1ba837b0aba2fe4281815900be137c01e8423226232bc1908c4d1ed60bc41728cfb057e2b9a024c037015e012404b8ccb01122d9404f80650116054c66e805f08461e44657409f975e02245b2809f028e1e3204fc08901162d9204bc0370e4a025c02480af000a308463980dd047102263928089012e31ca044c00503d23082024c04905860124044800503d607da024c037013e10a461c804916a2022618a81471082022218ac4cb0116054c18a805e899701a43c8404986fe0dd402f842d009231aa21ac43500bd10a60ec8428813f027c01b4315862a41aa214c0050e4a025c607423983d608e218ac5570aba444c282841083ef07dc5a442c383be00140f58c0a8473074c626412b800a30e460781d716a102be01b80618d6218c201bc005186a0b0c66c84cb1a06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65e1cf8d42822b46ec72440b58afe003c00e8173016a42e2078c4af006d02e605c80f1022a22541e783d507b6066c00780170332065c7e685530ab2057c301888116ee061404390831165065e2e085b90336317c2db81d90c56340a08ac0f1065a02e413f83ab11720e2c1e383cd0fae3e6c3b7838b0efe228c7c988870c8a213468040f1817222e413f80f1022a2b5c3b7815f112a16e42e5888f0db21ce40cb8341193e1eba0cbc88f10820d742bb882f110d045605c88b901e209fc2e385b9001e067400b801d06ca0db408a8659110e19143b78241111e225424583c90e921ce478e411581e20e8c3b740f1817222e42e085b90336172c0cc821907b20f4c078888f032e0a54445819f117e20fc31586d90e72045467c419f8b8e17040cd81990e6e19ec332819f1f9a326462981d5184d067e3568c9b03aa31520cbc8b90b8e16e432c88870c8a068c00087851f9903c61e983d91172171c2dc819b001e067400b801d01e2196444386450002065c3c28c9703aa3142078c3d307b222e42e385c1001e067400b801d052a222c0cf88bf0cf619940788c991936065a0cfc19b001e005c0cc883f0d76020c13e40f19116067c0cc82e31172171c2e087370cca19ec18f81bf03aa07844488d4b0f2a03c218fc19b001e067400b801d18a631540cb4219817222e40cd821907320f7c41d83bb077e0ef444888bf111619940df8ec08433223c05c88b90b8216e4315862306863c6a05cc31f0536221c05c8219111e068c44785b90b96066436c8739068639aa10cc0b9063e066c007801703320e6410c86b30d76020c5d54219863e0e6405c819f03320b8c14c888b0b8e17042dc819b0b960f7c1dd88911aba06fc6e88ea702f22d3c3ca8e1c81730c7c14d800f003a02e405888870532222c0cd83cf07aa0f6c32981a3111e0d2c44881bf0432317c7e64219800608645c04653833216dc6198fcc81730c7c14d888702be0e7442d888f034602e41e783db0b6e3f3205cc31f0536221c14c888b10b6223c0d1839d03362174448870f077602e41ef86b30ca521760cd8199037e0cc4721485b873a057c41f88bf110e0e543a688a910fa2b5c196834b17ca22423a6c3a101d21d3456e431f84fe22541d5831f109b15cc4544841911e1ce42eec3410bb90c7e1a385dd0d9a22a218dd0e1063d0c5e18d8317070507360cc8025040e02248bb81cc90571aac09640cf856a033a407c2971f951f961a786fe8fc70f0c5f6422f800a08ba31ac0d90c69100621584008f2b00f48b6470b878a1c2a00fc3bb003d177e2ef8f848c9f163c6b5449f86da127a235c64f08d51e160028c248d5b00146144653800a30822dbc0051869097e1da825e824b0cd409243af875e1e521afc35f191110a61e28b88879720b43f1437f874216da1aec2911a090b561e184288473001416a40b387860d72050c2010f09027e04f88870336067413f823901420d941cd83a323da02ca050c00f004209fc050888b06fe46c2050c88b0142044e44a818710f9028613f8a610c82194c050827f04a61fcc089857f13760f040b9873901a21ab41e5872f1122217c7cc9207117d1ab64a38927126e15dc40740a1833a0664121800f003a0284530437f877a0dfc4154239813e221c13f878d0ede1f9444540b38eca248204fc887013e0a1c44a409f84fe06640ce839b14c2090c420865304fe1904001883f049e066c007801d016608e445f88910d5a33d404f86910ba11ab63ab88b30d5a22a211cc27f0e1e0eec1f086a50471210614488b8813f09fc04f8de704a23b0241fc19d033e1c941df8382907b0f141c1483b8b8e17041df906090730aa464248378eca20da2e8c19b0ba220e474b81d91ddd20e60e981eb1d7520de46888e88b07160c04b482f9f26228a197c32f05523422129c19b033a094a415c3bd052a160a195c19b033e1b8437486e7126e254408683c106551fce459818b11291fc60a381530a091fbe59392448fdb0d1c4174253878a094a3f3ca6100aa0b0a3f2c39b0336074414a83bd14c2160c8a682c28fc30e7c56b47af874a3f323d3c09d22c91e8e0cf819921d517de2a985f68e7f16544f245c983a607ac75b42f18ae61b34289885284ab0aa466642538cde09d2108c2110f95044e0cd819d23d9025e1298255012e0ef41dd83bf06ca170400b80210b961bf42e4891b12460a0417881130d770d4456b42f183360bc41a8873f11b917262e58097077e0eec2e086fd04a609541de8017004217241a881130d76066c0cc86e90f46232c07e8e1503a6386a3d1c19b050206fc46480fd1c351aee37486ba8e7f06fc07e8e168d77066c74a8e23037e03f446545c98b96025c1df83bb0b821bf412986bb0e7d0bc63d182f10b92387a178c2fb05e23a323d1cecf05e2388a39fc6e906763b3a35dc0970b960efc1dd85c10dfa094c0cd81990dd20cec75281d31cd9094e12a80970776094c48442eb8336066472f883b1da1094e1dd83bd123e0a041df894106ca17040cd80170b96067c0cc86fd0f461cfc17282eb0d760f441a88b9f1df6439438486e704a63b9c296893c8f470eec2e583bf0b821bf42dc819b0332390472e8e5f07a2111c729862f03c21c446a084611ca91cfe1dd85cb077e170437e83bd123e0a044a0819b002e00840cc873f03b207543d18b9f1da2) (ReplayFast.packedGroup 6 0x12ac4ba4321884207cc25784e512d10bb621081f3095e0bb419085c112d10c861768321084212bc20988ed0a2215cc1ba441385da0c8421085750b8d0c862738755084207cc257898f12de240429e8511237a16dc24542ed89ce10842bf913701a20bb42c6832085db10840f98413095e25a428f82ec8b8f144c1ba45c589ce10841f383ed226e034426885b9100d170627288f688c31b8423045b987da0fac2c587ce8b6f3e6c3fb4421882610844a64583895625ea230c3ed07d21182210c42113121734370858311e215ec257896503e625fc1f683e90a2e16342304583884207cc25789890eaa47ec29c823e884307cc4bf84af12ca0ee42104549868a1c7a29fc6210e350dd61f683e907d6162c373881483e714fc0f9852f0a9214fc0f9850d06e915260c088d48a7f14fc44184e703e614341f383ed07d615fc89d913701360344455814b8ae211f40a584d08a7f14fc40687fb114a07cc28684af07ce0fa444f84370c4212dc45d453f83e6143429f82c311e114fe45584e70afe44dc06881f30a1a0f9c1f6857309a10b0e1f383ed058513661f383ed07d615dc26c41f38b2212ac0f9857f0b56139c89b875501a214fc4bd858f064225c229fd13b01361d541f583e70aee11f440183ed1036163c46044e78826225a0f9c4ab09ce22940f988828a7b1d5c3aa899489cf12cc45d44e58a3e0dd226cc6431eb50f261f683e907911356369828e882712ac209842712e2147c175448b8c420f9c1f48436889b00dc2b24413882612cc4c384af09161132267c7690c7a3ac2210c5170841132e28f805e8917147c4b5446183be1a7222cc405080600245d4444d85d6261a216c3e707da0fac2b8851108f6052c2674427895e017a209c3e707d6104a0f9c64307ce0fac0f94413871615dc209442187da0fa437391a10b161392209c64324021dfa1e6c2af069a1a521e4c1df1026139a1bfc80909a10dd62bd83e707da46f41acc6cd208d0d5e3ab902486570afc478432187ce0fb41f585730d9a3c7a17dc64321850bb64a9897f0eaa0afc2c7898e85d70f9c1f686cd0ae6411c12642d58eaa16aa15fc573057d0b0e3668573099d0afe1f383ed07d61b348d98548856b0e64829428f89aa14fc26c425384020d9c15a8245101e011400e420384063d042138f58840710cc2168f2e83bf0fac1f687cc83b7010422c912483a715b48e2876c833f15cc0cec3312415066e1b78fd08333210c4228f991f3614f20cac6370c71003e00785c48023003c008412b801e2fba089c00f06fd02e600787d4816b003c26540b3801e425204fc00f05a9025e007837480f3003c0594063801e0c82024c00f040500d60078bc8804b003c15f4021801e012200ec00f0049005e50b81831379003e0078017032a044a00bc0b90336066422385c10b7201e4010400f803a04ac05c819b0332003c22385cb002e42a401a87391d9900d61a3801c802f00d400e839f002d00d601a801d025602e40cd8199001e111c2e590a900c500d60cc800f14a5007600e88950172066c0cc800f088e008404b839b0f1a1a94530401d801e007405c819b0332111c2e085b9006a1e443154035801e00743f0800f003a083404f80b90336066422385cb124e42a41e68343006a39aa00ec0b9012e2252007c021001e1ac43d6400f816a003c0cf8764802f1d343b2400f832a003c4ad8017051e027a00bc195016a0d340e98021126e003c4ad8623002e24841e280b90336067413a874303322e747488eed028e0bec71040178172066c81c400f832a02d41a681d3126e02e41618021001e067400b801d0ea2094c49081bf03be076c3a3824105d9077e140809e83b702e40cd8199173a3a5474881530e1a3a3a0e9c937017217040cd85cb12ba1bf437481db03a63bb40ec8e9483a7076c0cd81d303d63ae20edc0b90336066472e8e8103be393a05ac195016a04ac04f828f12b60a0449081db124e068c2dc85cb0db2249c05c87ab0da6252a0edc195004202e434c8353078230020cac0210172170404b839b0fce065205ac0210b72172c36c80b5017217040ce8199124e076c02a83cd1cb6068c48591750edd076e05a85b90b961b641e680b90336066472d8e9303b23baa0cac02101720f442c140b5817216e40cd85cb033202d436c8608816b05341e38021002e06543b08765217244cc25a80b4832b05341e38021032a1d443f94195878e008400b875d0eca15fc0b884b9226504ae146809e810706540ee81e91b91008605c812b012e08340cd800f002e066404f82eb173e00840a680828257066c0cc841302560cac0ed81e71ca10cae0cd81991cde074c753412b882604ac05c85c10b72027c2e8828d050218ac12989208257104c05c809f02560a34140895d12420e541ab832b081e21c47cd83c886af003c0ce8017003a0d5c1ac83c1048220da209c0b90842104c1754421817217042dc819b033217445cf87970c55104e01080b9033606640a68b9e80c71ce472d80358172066c74981d51d99008605c8df9033602e40cc8b9f05d6174474b8e5f0b8216e400b80210c5e42b42108461089a3b647738edf006a018c30387df152e43fc20990a11c4a136c77d814721a10f4e2c782ee879b1b3c49343c9a37e252a18fc395241e19248e542198ada22820cfc5b90b961d3407486d70f45)) (q (ReplayFast.packedGroup 6 0x491420785ff10ca1ef443586d5072246b40688165023e0f1c0c787a1073a0ee44578321141a0aa437687d1059207fc0d4883086430c84804401985860ee42c7809104fe006414d82951f26290c4f58a310cca474a00cca3913ae0e5400c83c91419006603982c3073a024480480190d6e290a00cc073069e0e541618a39012209fc029864510be21944338f990f7a1ecc00c840f13d61b8463a832b13fa068c36a83f3043a026c1b0903301a20b22195c3bb02be3eb42a882b4858727041f5832b148601cc4e0818314360d3c16189d71faa27ac1ba924885872704048832b148609fc1614357a49227aa195c9c10306286c0c28a4101221d5c14d89d71382024435784b7033328c405b87a680e726a40c381810312286c4e08a41024a01cc5224125a35a15fc0af87250b2a0f942e68495247a1592039c9a9030e286c048873700e6283408b86ff01fa0cf43748e3f07b6389a039c9a9024a290c1dc8187143606044e0809104fe0d5c1ed807313fa0e4433489d71faa3e4c4f58a310c460662039c9a9024a290c0c38a1b031229040c089c1235a28e42b986cd0656217c7cc840f0dc2008c039801e86572be4195872c86af0eec1ce809104fe0f7c1a5862313fa0e4433489d7052a3e4c4f58a310333199432181990d1104960c484b3148102460928a1b07ce0d5c1bf89bb13fa0d041ab83e706fe26ec4fe857f0122283415483e907ce0d5c1bf8125143612cc52183ab137627f41ae89d68123049450d835707ce0eac1bf89bb13fa02445218a390526131a048c35707ce0dfc4dd89fd0122291436785950afe049450d8751096e16ac2048a310a1a1b842bb885281230fb41ab83e706fe26ec4fe86cf024a286c1a083ad0afe3e4c1d180250f3228c40b98a39002a00242bb80d1098e0b3c8f3885f05523e6450692450cc20a1c4f58201078202421f6c9d7024a286c1ab83e706fe26ec4fe8341075a28e414684c687d33e4c1d18a3102e628e42bb8d2286ff2704092818314350d5e0928a1b030e26a213cc4c7147104a632287b0824b0f9c09291c107ca17342fc8755073218444eb808d13fa04a41a787e9200e1b3c33481a3036a290c72d873f050227aa094c3e7024a0dfc1f4412587ce09e48d680d1024a26ec2fe8a3913fa067c5064125948a09e42c783b913520fb44fe83910252275c3678357141a46a4374812486af0e741f383bb07c20c863ab8669148504a61f689fd07220f9c13c91ad01a20e745228f93146215dc1a286cf0e62479c42f886505521e747cc8773141a0eec19083570176290c327862302521c8a1f6ca450b1e3e54506830b147109e64e08a4507d209e44fe8f9507d72834903837586ea21c213cc3e71f92217c7cc879d189e49145068661077618ec1a7836706d243246368a430176492413c89ea87d327040c089a887cf29041f583e714820efc2b683ed13820e748768a4307d217f47e98a39141a27f4825851d1fbe467c58c43e987d229021f6c1851481094e024825287cf29041f383eb8316286a1f3ca45148206144e0839d07ce27f40e98a0d0c760fa60c489a887cf161c7ca8a0d036e28e2177c33b05dd0f268df8fdb0ed90dfe1ce91c08657275c321832a86eb3e6c8de8a3886573e4c51840578eae015a190c3bb248a19841f087571486492433489eb090a275a176c4a9006d0bae1e186f70155077e2f784028247077c0c281228587188c3b88fb88247048c45a42bf8c46473a0efc12303be22d2055c59b0585029e05380ab003908fe20e84a083e7411426b41df83be147445541df83be07cc2b683eb07da161c3e685fa83e7077c2c78123057e260a0efc23f03e615b42c481df0bf50b0e3a5874f0cda1d820f9c123132607cc09182c305fe2642161c123058615cc4c142c38246260c09182c30d9a202c4328af90e5a24543218f9312ed08fe09188fb0b120caa0f9c1f3130508f6373854883e7048c175895682f706fc11e414b81ae1352091c4e703e612bc19083750246263c47b823f06fd048e1e483750642139c2108123120215fc89d9137013603442c183e707da0fac0a5412389ce07cc257817b024608fe8fd85388247139c1e485cd0dc20dd421084af07ce0fb41f483eb11da15cc25582ff11de23fc321847b085a1ff440086d510221fe440588e709d610e426882f9024623120bdc4e707ca16541e4837505da0fa411f85ab0afa0bfc2518d3f11de23fc6ee817b09b10f261ba832105da1084257850d06fe14444b7823f11d90dfe1ba832105da07cc4c7823f11ed0dd621081f3095e0dd44b4851f06ea0c840f9898f082610842ba83e707da0dfc1e4441389ce10840f980d501b2236417c892e87930dd40f984e70642263c257896907ce0fa43fb843705fe18944c64375864216341ba84130792118407f88de88c3139c1908375082616341e4810112860eec07d84210aea0bb41a7900906ce118419243c9884215d41e444138b1a10842ba84e708c217321bac51308410c86257805f08260c8421085750a220dd2209c4ab08260c8421084af08fa258447785110afe171223ec4130642162c17684e707ce0fac2dc84d90ffa11ec23e86410c92026c89d88ff11ca0e6c14d80db2049104e2b98420864310840f9832111ee163c24585710825122e0f984e72276026c1f383ed07d6206c401847d0827) (ReplayFast.packedGroup 6 0x3f7a357c48113a91ab6144889a8d3b0e541e446978ad620143e992248d1b0e5c789467b8312266a336c185149d185690789dc85bb1854528417d958226ca0a5c5210295020e041817c84070b74101427986a209e215ac3bb0569194e14a852484733f5410083bd052a35541cd82388c73165c3c5449f893e1e3a31bc13513a518ce3668a9a8c5f190c680414b87f2052a141c3890505161e2c386dc8c230ef414a8201047e12842e38676838708040e142b780060adc6aa46098dd22782303c4451ec518161dd86a88873349c21c44bd897a037a260c4c10a0d105e204841684a70eec0d441c38386094c0148382856f190487b4253856e071412942398472090a301c10d0be517fe2cc8b128bf716d431944c189821bf22f9c59716261bdc3c040cf821e033a2f7cb030dd22b8a2dbc507098241a2124cc81049116be1c185b71a4e14122afc55f0b5d179e02090668bbb0a54100839b127617c22e8c5b121c5172e2af85b68b8f129437a45c584022e94043803f168d17067fb924b23ee07247f08b408b732e9c0b745b78aba1b141c145af89821b141028020806300141cd82270061105e29884168b070e7c7de43cb880617bc1e5456f8dee0c9a2a4c04121a515160b08be68a870104025815681a7056c63c8158805b00b44df89a701a627ea29ec725040220f20bbc3a30152022407381768a4f1adc35888328a230e8c0b944eb8222043c00e44e78d9e1b3457744e58a9a45f226cc51d0a4e269a269cc77067e118a168c6cd09a5080e00282d08383080c0e044d58aaa1282210c0a50811069e08681a68813042c21040a9814a02a2177c10b0a0601ac0ab41b78a622b1a09ac59d026a184c52b820d030a10241df816d0b32271431184d5136a0b241a881b713660bbc4db44d5830a04d42ce8a5708120d0c0b689c50c4615bc7ef86cf10ca1dcc39184d18a3a26fa204c1850b3a04d452b8613138e10241648355136a074c4db4409830a04d44d989c70b3a295c1cd8613081209fc14d89c50eb24924332900910e621d44db87c50f6e0ebe37483ae8813167452b8613073618ec4db876d0dd221c44398f9b0f8a10241ad841386762a4a204d1bf137d0d5e19882a9037e0bf2161c29506aa0b0a177c33b037e00e48fb8fe1094d06de37b810d004504d61d18f9305de11f40c484d103120bbc7c9847d0ad60d5c7d48fd5077a08041d1815f091606dc7d5840903a63f7c4cf885f03523e64922866103a204d40e280490e090bbe1ab859d05de104c14a91b106aa135202acb7300a91356161875885df0dfc1d18357052e0bbc1de91b105920d5419042ef8316286428e8357091628842c4815f0d9a13547d685511f6e0bbc50244d59432147410c89f489170a5c1008599078a19bc3858b130de6208a210c10700390d5e2108f9307460d5c23e848b036e0624268c9ad134e120628e856b0d9a190c81b886510ce21a44058803100a167c2a285430902487c3af41b7853605b47ca85891f5606244d381b7133d122e1ab848b0811128e0c489ac89173e4c23e856b0b1206247ef8869100a48644d3447d83122692204c18913390d5e2108f93074616740ff83571f5a03a41a8822515ba15342a580a5003a10b4085815500d6142c6da836f1fa60a6c25d43578b120d5c4f4860513bd0d5e2048f930ada11f45178a3d20960d5a23ec4090b123e4c23e89f91402190c82591d1243111f61678869100a162490c440988420a6c0b685fd081228fc4fd81d314151026210829b0bfa05b42c4840888f71db437483352371102620486051405102620481b713e50d5e321828906ad118608380e102b110b6298842c84530d0c114443981120e0a216c01d001e289a210cfa908273e4c1bf84131f5a089456e854d0136029400e818b1f52042c2b68a171432162428e86cd083a1284298805f07f240a43ff88268827062c50c851d0b1227d410c8a188813161c10c851b15050cce14d875884ab0ccc12a43f3802a002407a43ed8da61c8a054c0a900390fae36080cd09890fa659b86e916290b0e10082c2863b0c743618c0887cf0ce4145437f874637121bad08110690d5e31191cc814f029c7f4432b8ea61a32190c2010d3e1aac41182450b6206e2164c2950b5d0b0e33c842903a10afe31183430e4508ce1138233070509e6074815883ff039c054903283531c9c808412382462072056c0ad00c506662b986d50e69063e31e87692171028614b80a0812336d401140399d3e2dcc31585e10bc617942f38ea11d463a6472186430d9e1b3401c40738d9e177200cc073012209fc0c780191436062c0c183ab148227044dd84b31f2627f452191ef146100660c78019148a01cc048827f02da0e6c14a8a43033229040c2856d13823e4c51c8a310d9a0afa0ccc9eb05f20f942e6875513fa18448048a0d0396401c57a418f80e6275c0cc8a1b0316060c1d58a41138226ec259818f13f906664eb839500322914039819923f6290451c85890be646fa0ccc9d70032291404889c1030a29041f287550cc206a452184b70d2e06620d4c09104fe3f720c7c35d1485006603982c30032286c0c58a41137627f41dc809104fe0d0413c4019858601cc0488a39003229044dd89fd059e217c7cc818f13ae0a6c14a83571485063e0918073058628e400c8a41137627f4167885f1f32))) (q (q (ReplayFast.packedGroup 6 0x140e56e916316fe307c08e42df85be4472200c29921d90f8e2c0865f02250ca65fe869307c6100419444d98dea19da0e3c66b038d1306370879e88fb1304281437580da19ec2c2818906ea11f42b6818514b614543a6447d83120dd47d483b51f56269c06180d122921cda1bac1891f520e641df83750ea60f7c1a584d886eb3ea40c48399018a128c4d3848108fa3e4c1ba44d989b6045c2ce913d2062267c3758537134e38cc36687e90f7e38c2268c56d0c4614542c286eb0676215c39042dd87321812150c7250b3643ca048c6eb1c7d01b600c82a10cf60b74268839909b20d445dd8185026a185403684d906a20e640748add013602441cc84d906a22eec0c281350c2a0ed42b586371f7e161c4e64615876a271c4ee80e915ba07f404d861489a3061409a85890d5e26c426885408d5f13641a88135076a0e640748add01361abc4ed863783fa18da357c135059a1aba34bc6230d2d18de31b920e8c2b185431bc3950c92088a16ec2a10cf61dbc0c282dd0ece26f45dd8351073203a45178a370c6e0e541e48a0901230abc08680908ecf06148b18bbb026a271c036c9b1072a26fc03683c9136d01b61cc83bb021a402414e80230ece01b216ec1850ee228d44de863705ba0b323b8c1850b12458c3b840398c4600e23b8c135138a26c425489bf0a36017a3b7c6c5054219ec25681350d8a16740c48613135a0dd61ba89988d2f1dc402943759fd2026c166c1fd050a0dd4029422390be219c3e587b3054e29c411142a18032062c150859d14ae285c09a83a10d8a03a40b7809b139e286434b82cc854312b415046c79f52458c36347658cca1fba131c645072a098a37cc18914d50a862ce8019026a0a843258fa90d8e458c32e8761062a3bca34dc8731fd62eda33dc67b13bd146e28d869a8cf719ec37c916313ce27a43b2876d826a3abc00c47658a3a279c2c4854113911d7e7d6855101d2057c1a8839907760abc2fe823322a51a5e28e88690c921a5a37cc1851365186e1a6810d0df20c9c30d85068e9b21dc72440dd81ba064a3a4cfd3249a1d4c14f473b8dd6284a39bc9a71d5e269239ac9c500a626c2377c0d5147d102e19c86eb05e10c0e377840b102e0c0a387ca3f0816282a183c58f02021bbc18344e98d9e1c7c427885110223e6c274470b8d7a1f2467846e58eb21e1a371c1051971198e2638aca83cb198c6a68e7f03ca3932368c00d00120472346cd71025e380a0dac5b10369198e33181d903e2356a331ceb703ae363a0fcc1f90cc607bc0ea8eb48cc739f40f18e4a83f33c5473481d91d41078633181e103c607e46ac41e19d6a07846c641ed8d1a1b440f681ef1b191b466b881f11e291a367348e7d03f23522331cf151ae2079475044078096101a317cce71e49092e416824a8c5b165c204850a875f2c4414483ae8c5707f43e5447f8692188c78a421b86960abc7eb862b0436182c00f43ed8a460fb21afcf990f6a1f2c1af873a88cb0f6c3c3443786b61dea1c7c2a722e5069e37081a687130d34184417b8dd60cec0808bb70f8e05ea1c2c38f23d218d2184c2af18290b7604d8adc84d70f0c806826b05ba1d3a145c3ab034b0e240d241cf86820a2a071c0e301d6007202cc9ab039e12cc4d289a7070a01642b889ad0c861b3439688690eee217c7cc89970b1e491490384650cc2267c184809b016e0e3c329899c861326b43218003077a10dc1cd82951faa08040e885f104860c241174437935a190c2b886cd0e5a219c3ba922113310e1602c89ad135e0f943aa8661134e15dc32186cd08fe1cb465a886704fe212202cc9a5086e0e14257805f235a034489d809b09b626b443d89a70c86016221bc12514ea29e489d809b095e017c3218436870b12cc1c289a48a8f0ee4061453f8d9e0e4408a4465932e1a344cd4385935a0064232838488ff197405b870b1b8d0e1629f847f0ace00644d789a707ca0efc2e686cd0c861984370872d10ca1dcc8fe832d011a0f7c13f83851f3d14fe00c89ad0a7e11964d385710a261b9c32186cd0e5a21943b984648a7f1d544d7447f8b2611fc2d544838c86001a1d7c665075d11fe257853885a312fc16841ad835a007221dc3f90a3e151c241418d831a46820e7c1cf096626aa15ec3ad0579104e3248413241d069614681a488271e0c43341cf9356104c0e78a67155a1e6404d89ad0c8612bc02f8a69086f15dc3668ac5233a1cb20e7c1cf1349109e8d0886d0e6d073e4d68aad0f32026c1c584af0c5a1c3c02f41239c921b9c28b88730ee614fa02cc62107f2147c23f87fd10023e643fc880b081e491421b843b051e1b94371866300b21b440e78122882726ac4d689a5134215dc31788670eea1cd43218bb9084d098e332826284b70cec0df817b082605e412d4739a08a3f021d7c8750f6e21cc3e283ae86d30da4103881e8e6f144c652473585222662387c3f9134d092e2d9824a8d272ff41f186928e17265c04e899889df044401141258eaa17342ca83e50e4a057c2bf812509f61254277470581361914029908115490d7e370835e8d530e6435446f5840e0072376c34b22a5119e11384668dbb081c35d46c589b211f2361c345071a48ca360c59d198913662c48189026a266426c85408d770f0482941c7838e09da0e1c00503850cae2cc832a8ca70d2c32946b1a332) (ReplayFast.packedGroup 6 0x1cb20e1c23d109e21447cc87bb24061cf20d4c329172502fe0af80e9069a454c00286ba813f0e8c0af80bf0ce2012614b8201078206a430281c503860124122406d83a600443604053852a17f2008c72500220c74029807d073e01b41e282010bd604d404f838280db014c008859d00da295c03e8f930316285c7578a18863b014c008818b0b3a295c03e8f93073e287c50c8481142d014e0298011031627d2184c311141106b61cf834d0b0e09a41579153174606b2166c0630337408433c819a8443161411041d18d8a04d40e940538022014c15d8391031604d400c85850ada2c74273861e813f0f143378605063a4082029c1d31f52004604f8053026a0a541cd90210cf200440e882b7063a14f204fc09f03120b0e0e9807d1339027e0c4809e8433074c4cc409f80a6027c0d782c303a506be36283770cbe006204fc05305fe00440e984a303a619a44cc401184020a541cd87250b36173c81086790182074423584290022373432a853a80a7062402981350032027c1ba856d0b0a1a8c4ce409f80a604d400c8585013e06bc184867a835f0efc17f81350032451c10c8135228e3e4c00c839b0a3a06bc1a880e91fa61d7c56e83250f4a08d411d86b90d7e3034166864303f10b36517817b141108662c28a3d02f60864508875f140106be4fd848113f1027e029813500320e6c2ce82ff08f6061428a84d10c4626dc1a790090c76166c28e869304d61b843788743013e03444df82d10d9a2024428871a813f0abc5ee915308ce027c11b846c828b0344168405383a60bfc0a2899b03a615b42c489990946014c1668869013620147f483ef034d05160e9807d05fe19b40d786690289066e18e819a8c570e748044605852e21820b8c6df231605c2198c2a903fa068c19883628ad70e342b545b98daa460a1abc3b506ad15a61fc805e8a3b1b3c1148afc882f130c20b451b90ce1dd45dc44bd8c623cc20c8c513032109a61a68268849718f412543ed868a0fb210dc39904350b462b982d0891f15cc905431da1820c7223dc697148d0f262c58a068467001411941cf870e073a1bbc56d00b10dd615d837480db0aec0364321852e0c82192c3a30b710c761bb831c85431dcc19242538652017a0e9c1d313aa074c03e82530db615a4247851d0c561b4c28d82cf10be21947cc877305420bfc4ee42a18c56146c1ce847b0a7e103c4e680190dc217f41a790090d66181c29883431ff62742129c51d0a3618141ce81d30b3a1a9c12983910eb227741e490091399094e0af82530b0205cc15080d109791a9e0e9862b80fa272a302c1d30c561a9c0c281d30c0a1b4c11482ce8d4f0614543462b80fa061453d448f830a26c2192c3431ff5074e28d86af091e01f44fd86c70d4e15b47ef885f1f320e341dc853f03a6103c00c8a0b0dc204342fe834f07760c9414c82a70c5627a2363c48f00fa27ec3348a3c8d5f123c0c289be8d4f0bfc51f448f8d4e12c42474677853217f2247c07d0db6162428d86af0d4e16743638531091e1b5416788650f7a147433b448f8d4e01f428d86af0b121b1c29886db073a280428e904b090219144fc8f69091e3fa2363c39d0032451c110856914022f1c240886513f2202c2c0893905a1032651b80c913cd19de7b986770eb11abe03e86930cd21a5a353c05f00fa1a9a354c6e10c5b107431646a78b1215a48258af910d22014814469d83460d0c7374697830a27121ffc3ff1b62085c81f43ff9cf60ffc7714693830a26d233bc6cf072a068c1a186690c2a0b1450882a7069e1a520cec0d9033919ae0d18e848a830d0c0d186231cd6450c78b451b8316273c0c5851b0a3a286228dc18b0a36285c2c485408cbf162435146379e9206ec74546338da60cd4385456b83fa0a042b54615871a068c90d42eb85d61d72055c6e1078602aa28dc51b0316273a28dc4ad0316286450f85890a36245a2b5c2a906622c9229acfb3108d0c262b686a285b3003c29a41f78a1e07da110c50f0431069e0c489a680fb15b403e40eb81d602040ae407d80fa062c2c486c71432285c56d89ce80fb06242c4807d133228b44d3407d80fa0efc7e9827f1776069c51e869713a9069e1a881a70612069c8b180e92066307c04d807d17760c5432e815f077e3f4c13f835107321c9412983950e66219c3d9821f034208841748c5d073207ec1c186bf214a30340fc425393a612044ed41a780fa0efc7e98bbb06a206144e287350d9a21944058773034e26dc1e680191f820344129829e834f147458c407d8ad61b1c0c5818900fa29745378a690d8a0e5437c86cd022901f62b5807d031628644e78a21072a0f241c48a0480fb15ac0c581851546167416c8395057601f40368633022901f62ce82d90316061403e81a710e23e6c52a8053153212b455041a7a40e39242078a91034e2a722b5c56b0c6d0fbe36283ef003115ae0c482bb0b3a18541ba856b1f5626644d3869d133d15ae1de834b0ad61aa230ac2bb0b3a185403684db01d20d4432f850304f2055422e85348cbf0d441844637818a061415d859d0c2a01b44e389b1072a045436689be8c2b0d441cc86290ad61a9a181c1010605181628e8a808ad71d742b5875884d30abc5d1858701c5094e157839917ba0f046da897d201a31d42e1825304d21564008458782c61b722b5c3990c51)) (q (ReplayFast.packedGroup 6 0x27ec188864310ce200c2578ac513ed048e08a84ab014e045405581230e7e06140c583ab140627e40c689ca83170614055811502461cfc0538aed155e2bcc1dc818c82470614053812313ea02bc4fc8a01139627dc18882910a35061609180a7022a15fc1d1817301a208840c28a0313f227dc4fd83ad07f215c4213418595da2bcc5758aef07f215c41dc8426824712bc08a40a7824602ac08a91ad01a2029c1c886cf034e282c154833505961af2053d1ad01c20344092805706aa0d3c36d83910d9e069c0c28e4910e21eec7cd902d039e029c5d182a70315061659a8541159d01260af83a30f3202940244123822a12cc091818504520d040c88633107228fa0c8c58d1426064450541858452048c0c28a3d057a292a0c2c2290d9e048c1d583410472112412082bd13b9048e08a822909ce048c58f8b230ae614fa091c185024614fc02f85730aee12d458d41858afe06143348abe830b0e441d18f9302e603440d38b21030a2c6a11cc22901560f0408a857f02be0e8c100817301a209043698239054e0e0c3ad85be848328fc149860c84730eac1a083870da60b1c3dd87d7010908a6110822904720eac1a0835d204e131c51e42398756276c1a08293098e2752114ca1f0cd2273a110c1150156136c0af83a3004a0dfc29e80150599045600889ff022a0044507863314750456055811500220e7480485fd05320d5472b834f09b6057c3338ce70db61d6411085811fd244dc07080a71d0e1d1491d84890ac9088600882210c7e1974335422180220e445688acb0a2608a48df41f39226323417e411583a20454110806d002202ac1d583410142276414681f28443004408a806d072228cc367857700221cc443587db0156027c14589d8822b01b408a82198022291c1d5835d1f26276208ac011148e28cc188885f1f32004405583050756468452440ab815604544dd89df022a26ec0558219235a04940688a0313f60ed40614219822a26ec05589f5043212ac4fc4219822a26ec055838b0432272c2bb8413241e026c43290b9101603448258fc113f5086608a89bb015615fc1d18f9302e627e482589fb01a215dc398817b8a2641141684115802227b40088a3b022a05ec0088a0f14921a6c90341d1831208840364115802205ec05581d1073a17f4804875905360e245858b0519ce2adc2b983950229074605581f7074203a417386c902f601b41c581d082f705ec0c4c011147505ee0558189043205ec110806d077e1d2210cc1890156057c0fb83a101d20abc6a1834d12fa170c8a78adc831302ac26d8219044201b41df81ff02f603a41a88fd315ba1e941928235014a0ac415985010d72062436b80670bc62eaa0bdc01102f62ba2110c0110816283a10cc3a302be07dc0748add032e0d34116915283ef00444ff41cf959a19143218ac282530b3c51d40ab839e15fc09480ab07560d04367858d072207dc0c881151c9215dc43c8a2f0fb63e4c4f4828313a907de1a083c7147e069c26380d10a2240520e7c0ab07221b3c0e840ab815612cc09480ab0afe12bc1d586cf068207dc51e8a250a2e1884391877313d21f640e741f786820f1c0d384c701a2144432540ab825200441e38a3b068218cc17880ab141d07ce2638a3a83a71b9c39d412983a612cc09441d38252074c0364135802227b451d86d50269074e00882bb19ce0e4417f81d1802228ec5248573022906662b986d508ea11dc0f98198838b15cc36a88091f36193426b8473033106be0fe8858830b15dc08a4129830a04a44f191ad024a27a4068854713e104a60c281af227646b4092809b01a216340e28f930722069c51e8a3f025227520e2c391034e28f451f8f13145d06be0c28a190ae6287c2bf8fdf034e219c06887b3217205cc04d83a30c96273c0fe8834834f12fc28980de83170d0c1634189a06605640aa80a505b1061600886cf148e28ec1678513045104d600889d9141e0e3419840c580221e1a036ca1d0023062c0c2806d018a01b40d381350312004203ec7bd0d8500460088f9300fa26740088581226e03447c9821915fa1b3c2374011838a074400c81af053200442ce899d1f2a14dc89e8a630dfe33ac03e839d0c520a641de815f04022e0c11c86510fd6127c0528273018209020e2c189094607140d78f931fd21c1410c41c58022167466282c2834f04d4036818903a6160489b839d087a0dd423481a7044200620d3c1d30b0244dc06881c503ee069a110c59701ea0bb42a241d3835e07161ba899c826b3ea4036c1c500da26fc00889c703a60e6c09a80190b3a0c0c4db80c98c760ccc804406d838a03240e98135003214541cd806d0c520cb402982c91f2616142b680110b3e209441388291f323e6c3b9870f059e3abc2f791fc8193074c7c981c5026a00642c2856d0022032414d85150bfa167c4128f990e1e088433d8eaf16a628da064c1d31f2604d400c85850ada00441288a3501920fd4517425183a6071409a80190b0a004418e867b065228f451f89fb0c863c4c33283b70ebe1a2c1ad8a0b060e09443a043298eda074a18ec1d3026a00642c280110722088451e8a3f1e2627a20e2c9b903a604d400c8011144228641818a0503a604d400c8a19097e143c7c98a17074616142b682210b3e27d4412882701d22b743e78f9b05ce026c36487ff08e6) (q (ReplayFast.packedGroup 6 0x961a38024819f0abc067402583360cb40b88025067628141578a57019f015c07483a1182a2b747d68019019e36d42a6854b021a02a4285806b02a9066e08f819a839f3cf47aa90e91b1d07060e0805e838f363c0ee8eb682ef0e2c7d74059885e1f7440c81768023004402c41bb80221c0a026c011009906de00888f4833700445d041918022283a0c6c01113d9062e0088a46830b00445194177802214aa0b8c01114d905b600889d882a300444e1414f802226aa0a1c011149104a6039813f02b503de37180f68247150c20241159e1a076474e41078b52118a080c6cb2265039e2bf8fad0091036e2558768817f178488b40218e4e1ca401040af85120a1c50f40a786ca036a03bc27f0426085410b8da480a704043ce87c103e5012602484b3009212ac0248057003214bc029801b031e18c432e86db20960c547bb8f431f123da2039c0730c0e111478b87111efd01ce3648821088a3d9438b8f1880a712bc024c01b00a6012403980111f9e1b6c67380768093004467386db00e6014c00d8d9d004a450c74581e900920eac05381a303ed01ce02b801900a6006c3b0875d0d3217fc8a18353017d014e008805301ce05340a980730db6339c0578f811ee628a42178f49201e010489540e7802202bc039801b0db6339c7c08d9d00be10cc0f88636815f015c00c805305d60d4a03bc0af1d1501ce029801b065a12c4039405380a6009403b40e1821a15ba029c053003645e405fc011004a1b6c6738e6b015f3dc40fb40538022014c02b80190ec2006c36d8ce705d60cdc0508d731e2e10cc78186ab0d6e06ec12c89d880a7004402b8019003614c40ad815d021a0cdc36d8ce71ae6014c78b40a78022198c55b40a1802228a203bc0110db618ba039c01100da27fc4ec8a4707561b3c224405383e2462c735404980222af40d18af0804b00441a38d24803701240ff805700320e8c00d8201077a014c2e585dd014a10243088049003646c402983a3077a07fc7c98057003214bc298807706421d6200dc04903fe3e4c02b8019003614bc2c8857f004a16ac092810b0eae12bc2028631083a47940398b4b01421352039c0570032006c2978025021601242bf8f930b2216ac3ab81ff095e479420e8631006e10143cc812502be0eec2fe834f04fe427411d82351a260c64039805f0c4e07e405386cf0e562c1c56a8b090ef22bfa053c51f232901ce31886db00be189c7aa8f3d08463d8a00dc04903fe3e4c02b801900e602bc00d8115080a029c14d85fd0bf606e407080bf02460232070c0570032021c07380e1020e055a05fc1150092015c00c801b1f26029c14d85fd00e617ec0578b3d03fe101405f8123a272042c20e823f0a9a44dc0a68252817f07fc14d85fd0bf606e41d1831306e202fc22341158036012425880a681cf0e8c04480a90485029e00886e4803700440578073009207fc7c9805700321c941df816d0dee01dc36d8ce7003611941d1815f08c210b400984388037015c00c86f70b3201241df8c570e4a07fc1d1815f014e10e400d8416814f029c03f813c815f0044039804903fe3e4c02b80190a6201dc057829b0bfa1b6c6738fe10bf606e489c844702a60792057c057003214c4569407782da12ea039c04903fe015c00c83a300e601dc07080af015202247f3854d09ca050c8428ad3053624ec80b40af80e6015c8f0801880e701240398057003214c4569829b0bfa0e8c057832d02a205cc2b3801113fe27b45248257141d02be057804903fe015c00c8531010e2b4c14d85fd03920e8c189808d06e202fc41940af8092015c00c853115a60a6c0ff80ae81bf042c0a7806b02e6153418640bf8d4a0922057c0130bfa1704316854d226e05440a78527011902ae00889ff01be28ea039c0491f26015c00c83bf02da02ac25d8531036e01cc84240ab80ae00642cc83bf0e9e17f41a7810d064e41440db84ba814f106403f84d280ef0dfc1d1817302de108427240738746153426181770b95018e008812913fd0126039802506fe00540538063014e08040398057003216442bf852f0b560094085837f074602bc01b80ab0e7e0a5c34f81c7009209dc03b847c8157015c00c810b002a057c3ad8fa1015616ba057c0150026164429785ab097206dc216875b0dee0d4a053c0730966029a055c10b0be5029e0398057003216442bf852f0b561d6c1d186db02e60344012810b1f261e6425791e5047e180c26786e10e8e1bcc3a1855b0b96157c13d8231045a344c2fa832d0c3a029c0c2904b0e3a21443dd8f9b065e0c2450840a793ea28642478a04814301941294073802202ac05389ff1492163c03980a1013e28cc5078577238d01ce00889ff143a0eac5238219146615dc14980728157029c02b801909160c12053c01113fe00444f68a1d075228ec1a08287098d015e02b89bb014e02ac1d0916306a20b241c48629077a49343ac80e92066305426d815f0a060554845819a814f015c4dd80a707120742053c05713760e840558201017e074202bc115095602ac08a8123073a46b407080e72276015c053857f03161fd40b88c1f0cba02bc0c684af077a478c318808703da0d3c1ed84d8831b14cc87381510c6207b20c5c0ab022a048c1ce83bd235a015c7ea829502a2053410084af200a092c3188252830b1e6404d89f91402) (ReplayFast.packedGroup 6 0x17f41a7810d1f32056c207813f0dc201ca047c0b5135a062c06080bd011e00642c680a101de15f451a8a3d01b212fc3cd81c513b61f0c1cd91b1201227bc508912f06ad03be2bd80a1011e00642c6818b017a14fc52585950b56143451e80d9097e0e142dc8199095628d2050c08f0032030405e818b0eaa1864525408f82ca02d44d6818b018202f42c8852f011e16ac3aa8a4b189e3f24508885f07760d3c08684511f32056c050840e811f062c06080b5135a14bc05e80ef0eaa3f24525885f189e3e64508840f021a023a077c0bd0316030405a89ad147a15f451a879b13b60e6c06c9009033e2842062c59505a9030605a89ad017a0aec0249040816b03040c580b501de292a05ac0c5003203fc05e8345016903160c58187143e02f41c882bb068a06044e291ad2276010c062811f01e2062c2c88a3d20e60c0453b40c5831616a406240f1898603d2062c18b0b2202f41c886cf0302271451e84fb237e148c2968865054228aa061c755205503060c38a1e817b28040c580c1018a292c2c78a010316030c50880bd138a15fc7d689ad061628f205eca1f01e2040c4388f9b0179030e50f80f11402031452583b907fa034408780c30031043e5008a1f069603c41cc82af05ca308c7ca82dd020621c47cd818b021e058c0af816109d600744e28193030201a44d6852f02b5043e01889db178e28f2081c0c5149628041cc83b92342481c207801914221b84157834b07fa008c00f8c2305ca031c08884eb000a058c0e682b481e3287c0628a4b1402062c08d80f102de103c37086e914220d2c011810d0222043c4d68181138a057c2bf913b07c6044c0548a3d025a024c18a8523056a040c670416f943e03c40628a4b0b1e280416e91a9142103c64388f9b0d9228040628a4b0b1e062c7d289c502be15fc7d691ad227626b41698a3d06162f1c50889db07763e54078909c82371b240628a4b0772062c00c8e4910e23e6c7d289c5235a0344061c0c31479031650080c5143e062c17c89ad01df04940c089c4818b062c50080c1878e061c82089bb135902f68de8a3c816b162c373851909d102b6366857310a5028e53b8437109d0286370803d0dc64062047c6e109c9016e7cd8310809b03fc7248047902e0f22015c18d008e0a540b6829903160134015804f07b2023c3338669069207dc02d814e811f0cec0c8404f853201341de92370189011e14a816d008e07dc14c81f2808f01341cc83bd07be0a540b683950056013402782e90d92011c1cc915303220a640c5827f0e5e219443387730eea1d64311871d0d1201c637086eb00df1984037404f809e053c14a829900560134023839900e205b40c580d101d209a40a8818903220e4c2ba808f05ca0a9c7dc885f10d21ddc0b586cd07620844735408f809e053c1cc8295053200ac026804700e2000c1de82df040e098410480e30bd23c9c0fc807f0c6101c61bd8729192e17a4172406f894e0062027c29502da0a64027818a808f0a5414c804680b709a48a9404d852a0a64026404f872a013a015c299052a00ac026c18b02da0cb41ca804d06a2053c027cc11031101360b6866903ed00ae14a82990056011e0b68645031500ae01581f7052a466c8bc918b228648ac00281e1036609840238f211c220b047c54047800209fc1ec81d1062e05540a7402b83420a6414a83bd04fe00ac0c5816d0c8a0e54000804702a206242b9873310ce1ecc10f821d013607ec1019032808f0a640c5829502da068413f86452186219c3d987751f220614347862509520282015c299052a09fc32083990056016c0b7818b0cba054425480a10c4a3e7486140358a3208f2014c04d02c200a415b80ad1aa900a602680030c8200a40af8035009e011c87b4035805201341be836b02be0ef403780651afe09d456c803503da000c32085630aa60c54248811b1c79013601482950532000c18a815f008f12ac309403582be184a014c0b506a201c401a829907b60312013c027042e00240144035816a0d3c109837d077a00d413a882300de438416d860f009e011c047805e806b01c405a834f06a2084c13884a500be00d4318804d011e31c419f8b2e806b084c05a83bd06d60f841a78271094a017c1a88699011e00d40774071842601c402f408f98fa054c05e4071816a084c1b581ed0c620d3c0b0816300e201bc13390e1003a013c01480a3008e023c7fe4071816a084c1b581ed0c620d3c1a880c10a5e054c22780ef0b8e01c40da841e83db1d5c90b40ef889e0cfc05e40c1816a0df42ac8553077a16ac1ed8d96816b084c1b583bd093a18a41ef8fd507ba3e8c05a85a90c62017c63e86a104fa00d60328034816b0ef41b583dd1f463f5431482130976030405a815f0aa6000c0f68641006a3ca450a40b58182158c0b0836b0aa60de40b180b505c6082c60b8bb502ba03bc248421386d60ef410983dd06a2084c0b08163001e085400e806f042f009c63b8e3d16b5085600186410012013c25490f684270a5414c84af02da062c0018647095206120f6c27d22860a9209ac1ed029e06242b9801b02da07dc0c88b0d028604d40f9c669031504d60f6814f073a006c0c883b103ee100409a41ed83ee064412a818883bb466439641d182620f6c6fb812f1acd04c63468139026234ca0cdc18b0c8606120b8cf930c25))))) (q (q (q (ReplayFast.packedGroup 6 0x1260b7804e807300941dd802b0696013c1d083df00723e5435b8758807300941dd802b0696013c1d083df1f2a09fc0c4815f1a861d4c0fd80cf011e15cc366814f0072148c00c804902da2be43228bd510ca026c405814520650126027802500560d2c067814f07760e841ef8753011e057c6a18f9502e208ac10d819b08fd00e6027802b004a0d2c1d0815f1a8640ac37b85ff0b321f8c1354025831200e40368191074e01242b9840b0d9a093400c886510ce21ac2cc880b10061f6c012806300a6053a031c02b009e08940748fad22c62b742a68185013610ec02f853105de02a40d2816c804b00e403680490322102c00c8599004a00ac0278053029e08940748fad22c62b742a681850c9205b45c180a501520bbc28686a90159014e01c811f09e900e602481910056013c0318753011e014c0a7833d00720f6c31181890ae61b342918c1103ba0e54320819b0f1205b201cc189009e0644029814f01fa0ec403786e100921bac00c84a70cc216641df8065062609fc01c816d072a2f1c0fe885f0f961ed417b403980ca093c02483bf0322014c0a7833d00c61d4c62b803880a7012403187530322013c1d8802b0742014c1a880e922c606240b6806515ba066c1ca8bc703fa026c1114063809200ac0278063029e0d446e5406380c61b840c883b101fa0624037c52300dd018e02483bf009e0644015874b0a9616647d68019036e045c04840498286018c0244065836a00aa031c1890b1e06448d488711f360c2c5e3814f00a605b2024c1430b1e0644036818b235100ae015804f009213d2015c065031a018c0b681f703fa00ac04781a305020c7c256818480c7018c015808f095a0614029814f03ee2194405818902962a0a032c02b011e0194027807d013e05b203ec1f70056023c367839100ca013c33b814f0156159c398818910ca035c03e40ab8056023c032804f03ee1b3c33b814f226e034436187bd10ca018a015c1f7031200ac09a814e805700ac33e875901bd00ae02780ab0032062403281f70bfe018c330885f0f6a04d40a7801b0bfa0d3c070816d04fe00ac0de83b51f6104d61c88345182102ae0fb8189009e015c25f8513029e035c05540df809e18ac03240b194fe06b2022c3450a321b9c2c581c2800b001402282350162058c04982b481bb0d2460840c989560042051c0c91f02028c7c740c981921c1c3898f7481933e0c3848f6681471c347b940718f260042037c33d0d9a028c38f4065826a013a029c053009d015615783bb01b9014e0ff80530736006c02b80e915ba3eb43af8351003202942a782250812007413c815501be01946da82b320d209ea029c04f0036014c0748351249a0dbc1924053809e0ae400d404f819206441d8861314ae05441cb80550676013c1a881f7189e1b3c0a183bf00de063401591b102da19a40d1808f00a60cac00c406f989e050c154856b02da32d413f8fc900e2217a027c19106760234015804f037e01bc0fb924d077e06ec59c406f811a00ac627856b028634a40b6405582a203240c88a5700aa1d4c0a181d1240d01560a88397019206441d8861314ae023c3ac83bf00de0cb41a883db07ae07dc15486cf1f9219a4623885f10ca05b406887c10f961ef43b986bd03f60b1415f810f0032068428686e10b96166412282ef0e9e1fc402a8beb0bad01be52b8759077e05441cb80c903220ec409b83dd04fe00ac1d881bf035e1ed43e0807104b60d8437086eb00de09720d7c85f039901c60df833b0f82097c0388a92826f023c1cd839907b205b40fb80630c8a0aa419a86cf10ca21ac3e887bd041e2b7a064c61314ae05441a783bb0192093c7ea802b02da3e5404683dd03ee0d9c0f381f28193295c309834f02a203240b68137011e06bc1b3839903ee1b3c0f081e787760d3c3a98fc90286217c30c8f990032103c0869172835f295c309834f077605440648137011e06340b681fd07260ed41ef87530286062415691bf0032217c0868f990f960e3c2074137831a05b41a781e703ee0a140fe8393076a15ec1318fb90d9e06bc0a1885f10ca059c3e5880b054e1a5409b41e783ce1b340c441e785ba0a1433e857b1f721d640d78865079a059c405813780323f040c440c994ae184c0a880c9026e079c15382af03ee0d0c630818883cf05443098a57069e15ec1dd839b0c761a5400c823303ce07dc0e282e501a21b240c487391f49079e0a88fc910ca202c31a8188826f0d3c1cd863b0536023c3118003033604dc0fb83430d9e32446328c9c826f19041be81610ab2058c1cd863b05360d3c1dd83df04d6086c2c18743003a21bc0848bad02f204da064c39b0191062e0c5887083c308340fb8343192a1a720e8c8711f3607368de8188838b0e643764039811e08340df8038836b0634015852483671b3c50041998a5e055a0c5cf9b049a0622029c2a906c618540fd80530f7105be1a680ce8237049c69941138b6a0c3a087c62306861c72081c181002101de03b8bf281ff15f423482d681eb03d407f8e5903ea39f207fc1ef03ce3ba207acecb1e2a07ac73440ef825e049c6f740c19a6a048469e40bd952a1ba455540598992016205ac4dd09be38e2050c1870021011e02391a0811f062c05e82bb016a26b4060808f138a049402b8a4b003228f429786db0ae62c347ef8a1110be) (ReplayFast.packedGroup 6 0x9409282f9136226640a280d480af00941e38055830626c4073818713310116022899900ae26c47e48865101618d44ea4045868a14643678025008a277409285cd098226c2022c391068a146402292350299014e03180108027004c043401b9376006a019c569178100c63aa8b42801f0c5432e8006800b00142d982af06960e6472381c4800b009425782dd1f2a04d41578399006e0684002865d062a03b4000819b04ca41ea002c02505ba3e540d08037001e136c0498005026a023c3aa827f055e0eec1a58399057608343298dd30062014c0598383040a08cc115890d014a1b240198b87003e3fcc27c8252806707ec0479013173201547388f3b1e5636e46ed85db006606ac300805c80ab01546e08dab1b76367c30085df00bb017420a405588f226f451b89e71f4a05a4332809110bd014e83d819a806300940498f9505ba0014157834b0732454c11b8031020e0002007c2af06960e6400780a900a9003e07283fd06960e6401280931f2a0b740028135055e0eec00780530a66004462e897d1b6a04b41f88023026229442f88314801f0d2c1cc9153055e00fc60b803102c2003c88c9171032501567ca802505ba039402a834b0732454c0498005026a023c157809501da08dc0188dd3014a041e5e88cad171a11e455d40ed81da0092072c2dd055e0d2c1cc80e901520392076c65d062a0292072c095004a06842d48253249e3fcc03481928167332465682e121d2336c2388b628153402c5be40a58b52033a04ac4110335015609a821a800b1d5409a82af07760d2c1cc86cb016e337c61f8005003a0224329905d038a0b9404a82b50436015410281b10aa2155c01b8795020e41ec00f84ff022602ca049c025137600440528523034a12cc04791ad01ca44ec2bf8399009a006425780ed1ba600dc049815f01521074045863111fa16a47a081c31b25057e012857f095e1fd432e8c1f062a3ffc3188de28127057c1cc8f9507760abc15a909d0126207a052c025095e00944dd80110966023c0d281f314163e5413f8a2f0c8615fc0af8dd3006e1d9415a80a513d107ce2c7833d0dd246a425788730172374c7d941a5804a049451f8a37137600442918571004a12cc04791ad01a21b34321872d10ca202c14784af0ad102be0578293011d033e0f980cf034a112c79641f39e663d840368f4c83db079c04741eb893236ba0f3c643002d0786369807a83bb243415a41d79b3a017c7a441d3a10e14e20e8c5a70899073605c86cf0d61070e8748f58837f384c69c81d71c3104de2bb8569097e04da0ddc1bb037e112c2ea8d88837f360c21a8f4c837b1644870831b0ba506ee6c68f61015a3d4a0dbcd991eba43a47a341b5835e36246bd8f891b1906be0d78f33086a3ce20d7d14b00be3d820d6c1ad1b0636241708d7a835b06b479980ad1e5906b602f90e91e9906960678f388347031c862416f82de0fa2090c3390dd21daa08ccc2f0231046e08d812f024234ea08dc11b1bd9068609a86308337064c87c801e8323374c05a8720819f3e241708f52819b033c066806d1f123b6a0c6cd931f1235f20c5c18b1bb237740368de08317062c6eb8f891bbd062e170844b1bb506266c58d93089636120c2c0bf04d905ee62e807282e3015c00c416f8dd61b9c58b416d896a00420aac3c7137a039c0504147a342151c43880d11f3646b40a291be81ab03540a34151822643520a7c43f1ef505368d789b0829715fc02b8aa7003102c61e080b0828f05ec8df4145872e0e544d841438736402209bc359049902fe074806180c20d440a68025235a051c1a78153065a04d43188137028605146e980bf0296053c2658b0915ca0ebc9038ad510e20ef47cd8fb915660e6c14a85c4829f38240b38dbd232a00ec554414b951e2a3454484cb0d9a0f4a05fc02500c204d43188137028a374c1a8814d02a6051c36d8143235a0d3c19680bf02961b4c2658f6282972a54555858f1a2d02fe03081350c6205146e98351029a1b6c05f904b1c1902fe0128061026a18c409b81451ba6054c0a3814d0286052c51f86cf004a018409a8631026e05146e9835102a6051c36d8143069e3e040b383db1b863bac01d814f1efe444c2fd81b9017d053e3748a0a829703642658e08828b01840a98351026a18c436d81b3087e3d8c2658a3c82870f94062849b0a9a174a09dcdd3011d04de0a98061026a0d4436d80190c6202d4047904b1ba63d8a09ac4b30049045e2728aa6801f058c0b0800e80c30184074c4af0049018606b80c102a605340809159087e03a403080ef80f6038400b85691e6d03a607480ef01fb005c2b4807a81df38140b38db881d30384798807b0ad226f2070c4cb00f5037e366807a81af12ac01240cf9dae3b741708ee0819b3b542258ed28183039c01240af815e278a05fc5c90f51017e218805e817314a402f40b58a2e017a056c42b00bd01b6212805e80cb01b4032405586960152055c0ef018102961008368808f0eb4023406188be018204fc691017d026e27e83ea81230edc1af4021804202e203ec52100bd01ee4df8183143101c65028183136d01be4e38183144101b605a8e2f09c63d92032ce2b1e9613847ab4063830e06044dc405382ba04ec008404f81960334024c15700e100e60e98018805701ec02f4025804a00ac024803909e9)) (q (ReplayFast.packedGroup 6 0x4bc26d811f0082020401d803f007a029c0ac8103022a02f404a8e6100b2399208acdfb1bfe06847c48e00812b136c05e861d012a438427f81151dfe1c3478241158c3a016408a40bd817a13fc0d08f08817b02f40d08f00817b136c0d08147012a3c3478c849b09922f3403d81390179040e09780bf008200f40ac803b0102029c01f802f0206438427f81a102ce07547594167828e066c0b38df11bea3e246f941679d66059c0cc419b9b5236ac7c48da683333eec0cc81e31ce106667c484c91d020bcc54a41038102068401e803b028e0204053803f005e04bc081871903de39ca081cf2b1e96381c6dd84c902ce0cec54a40959dfa3c1c78480591bf901060748086805f00bc0ed8199008202fc04a8e751cc6040c043806903c63912081c12f0332076c04a8e751ce6040c2f387131ced0256097819907ee02fc0cd8f07012a067408185e70e263c2a0cec3f7033202fc04a8041010e01a40ec8e9a8337076c0cc80410336114c043806903aa3ab20cdc71903b604bc0cc80411e96114c84787151e9d0666020806b0882021a088ca0b0ad2035c00b40138c62141c3058133022211f2005c00b0025064e77f844b1df9063e38b87151e61030e35280c2831b13fc039417b8da21012018c61702f5009601880248037006c012418783a20092052c0a5004906060cc802482eb06f4012414b8296009208bc11700490316062802482e717dc01240ff81fe00920b6caa70049036e06d802482d7063c0124125824a00920b4c5cd004905962fc802482c346b4012415f89e600920aac2f9004905368938024828f42e40124145a132009209cc3e5004904ce2c8802482631684012412f8a5e0092094c59300490466299802482231d44012410f8eaa0092083c4b70049040e25a802481ef16ac01240f18b520092076c5a70049039e2d2802481cb168c01240dd8afe009206cc57d0049035606a8ed52296358a06ac4351f123582029c133025e3622021c0250aba15442ab83810ac203540218053006e00942d4853308ba12d400880f316f204bc5f14053804a010c2d487270e4a00dc299852d08ba12d4008805305ba426406c803916e903663928039025e049c5ef81191805010e0128043137615440b9803702da00942d4803708ba116c5bc81270272301c651911507f643346904043804a16a40a5855102ea05cc02183f320e630dc01b84b50db6475400840d58b5612bc0e840c981920092069d1f5004903361dd8f970c75030e2e890b4816703a4053c0250a5e12ac08680b3069a0f344dd861b161e40bc0ad84b3007a493c0808aa90c621074034867509aa064c14e82a320fe029c20d80cc8167009429784ab021a02cc0ad845117f6493c2bf80e700360e746a940b3804a14bc086834f017e055c2f984b30a5e12ac3b486db0eb6412c0eb8f7281533cd47a7806d1ec5027621a805f1e81025e0c68d8a812b3c240ed8efc80ab023c00b864300c605940128055008a02dc32e809d1b8e1d5451f879b140600141a88a13067636da02ac08f002e0bec433877510ca1dcc3218063012a28fc02a8a0305921ab44f840558d9a00940b280d9034e0064297819f14260154370810e8123004409a8091011e005c17d88670eea190c0318397012a037451f4095804a0f9415585f88123023c00b82fb10d21ddc3218063072e15e40b28025008a02dc32e809d1b8e05ac3aa86ee80c7015c09a808e80af0e5c00b86430efe219c3ba80570c461a1a02ec3450399015e3328661002e0e5c3bf885f1f321e74321867d081e015c373801880af0604008840f0dc200940b28017095e14bc01b80550c12015c07d864f0176121402280b70cba02740008dc70b4e18e202bc025030200442978165002e141c24e8485008a02dc32e809d1b4605e46d0405587760d3c08686e308a2056c01e9018802f01544fc8017142e024c4de802500ae28dc17c810280af163c02a89f9002e285c04989bd00ae28248d488711f3646f4517405780aa27e400b8005142d005e1e3805513f2009400b81871376004202ac02500aa285c0c1815480ab01540088391026a023c06e8a2e80ab28bc15d802500aa28241a786db026a0e448df885f1f32015c4de8125003605c451b83150cba14bc37d840e80af009402a8a0907220d3c8df88651016217c7cc83bb0576059431a8019018614bc0868451146e056c207803d0dc203da02ac02505520cd42b98b0d146e049463089bc808b008c4e780550049008e022801913aa009402b89cd018627741dc858f0d9a15cc031885f1f321cf43708091136201740118181021a266202ec9b1004a275402b89cd018627741dc858f0ae61b34031885f1f321cf4370805d03022664297810d069e1b8c0694091808a006401289d500ae273406189dd0772163c2b986cd00c6217c7cc873d0dc221943b9913b235a010c04886db012a025c29785fd069e04a204bc095139627540128591133203c41f685050a5a10fa04ac10d20e5024604984ef012d018e0128fa51fbe26c44e580931f2a0d2c04b84b7022219d414f405780c627742c792071fb6015a031c573004a04944d8818113320be40ce89ca80bb0e941df83bb13ba27342c786e90e7a21c47cd89d500af009418582cf237a26644e589bb1361011602b89cf13aa01144ee80250772051a022c0451396) (ReplayFast.packedGroup 6 0x1fa41cd8659062a01a200dc00f0016007c00c8135011e001c0b886ff007200c409f86231ec9003e005801f003204d4047800702e202fc00780d7000a00c4311813f1e1a0d0c4da80631405003e005801902e204d408780c502aa050c06c86db2096197418a801a800f002c0b881350032003c003863b0736008c04780d7002e197405b8315006200bc771828502f9001e0078135003e023c00580bf011a006408781710dfe00e406b801700623b940038f6f00a2120a003c6830d023d9406180068063035c029400f803e02fc7ea8525001602340878171026a035c32e831522f2003c0a880f4805f0c546df401f805e007c018834f1f2a17f40ae81a302b500c606b802f0062055c0748768806300bc06b800b01d205ea017c01f0082002c0d48031021e039407680d701d2124c02a8411005e11340ad804f21f201d4066811c806303a400f808d008206a469f802f826a01041a7813b00161f9401c8f3f1b22017c7b2401f81d204a40058041005e104401880f707b605740ad80c721f201d46d7811d0b7a16c400f86d900e500c60058041093603b409c805902b600c46d740598082002c1a887e50db6028a017c00b01ae01040d4802f01da077c20180db02ba0d3c3f480a2805f035c02081a90252002c06280f707b605742038f6b022601ca007c65d016e008c00780770e2200ba020c1350135006e0298f68801704d404d80af0026103406b812f001603740b0839d0296006c3fa814101d2029c02084d4801702cc07480af017e04bc05e8013087e035c080805901aa002c054818f06760442005c155025e02bc00580bd017e004c206813501ae04cc62e812d08fa033c2048ff30efa0c52054c40d0151035620686db209602a679e82e1015102f606b845322b102be09780af06a20d3c05e833f01aa0f6c0b6854d0db6412c0ba81e481ab04d404780af06a202f419f862301971b6c8258e7f1dd607a46c740bd81aa032c0c080af025e06a41a78351222a438409a80e101fe059405e85fb0d6a079207fd18b0279038606a80cb030202bc09781a9069e035c1a8911521c2010c09a83db07aa0f3c0b9811724720e0c07080e38cba0c547c540e1844e079206ac0af06a2412a065c0af069e04bc0d48351026a13fc05ec6db03524384047904b0146188c1ed81c71dd502be06580af01b202f40b640af825e05740ad810b0196038c0b1804301d240bc057803c819704bc0ad815d01ae1b6c0748769031a06a205ec0d7025e05740ad810b01c6058c02180e9015f40bc0d480ed0931010e1b68042813b130c29c409b81d218c203bc24707fe0112006c1350926035c006800914ca107c22685b10b76357c15b865a80971154025405580aa01dc66d805f195901de21a914b195101565b18b5f1f122d5a029c5130a32004402a89be8003000403b809b037603c47bd85d51eb9012e07381310ed2012c2468487220e11342da8053019604bc262409b813600040d680f1036d01de0008077013a041c31881ba813b000403b81bb203e06b203bc0f11b31014e02580cb10aa2dea000c05303420fdc0da809d000201dc69d849d02f234aa04ec00100ee452c24e8de280a7035c029809d19e632cc2f2812a813b014c0008493013a077c22c815f203e3d8402485091eed027609a80530c623ce204dc5e50107035c201405380a635ec0418d95012b035c0ef404981ae43e43b480488107020c3898d888107026c27b80830ed2046c0434083813613b45b4800101fd014e0418053012a026e06b8458812f04a4249844c812b025427b80d70ed2046a029c083012a10d406b876900a6382a04ac435012a42440f88e7a812b035c043c011025e1162041c61d035e03c47a3407781ce04c4844849309e21132033c45722b101960788f82807f019c01f806480cf00fc7bd40659f0e1a0c779403f807e19fc3428ef6807f3df43408eee807b025c04e8f6722963cda015c3731fa6009a014c6ab0cba00f4318802901e2212c0d4802b01da190401b803f07b617440ad800303d500fe078884b0c6200ac00d803a807b00fc07886310052212c01e865d035212743ad82f5015d00fe01580f10c6200a4425865d0c82000c0d4849d01da00dc1cd863b0ba2464c87081eb027601240ad835107a23bc4117808302f206fa01ec0d51dae3b8402f8d64805710fc014863101e2004405c802b1b0d00a631880f1005200f404580611056026c0394029807a3fcc078808b030a051c03385490c620394415807700ca125c0c38afb005200fa032c6310a9203c401e80771fe6022c030882b01ca0654032810f0ba2464c039809501661bf203bc08b00c2039420684930026061c1bc837317ae01da032c08b030a051c318803e807b022c03085490c6203c40728159007a493c554806b032a021c250801902e210fc032803b012b043c0898656810f1554043810f00a23f5432e4087818200ea040c6e700dd01fe06081ec80ef019c368808680d31b6c82585d880b3016478682e11e010166206806d032501062db84a0807f01ec04780e11ba602a470484cd1e6100ee03d808f002e03846e985691e6100be106865d016e01da009c03b005e02fc097813300ce344c035807f00d21284053854d01ee00fc00985ad031500fe01f80411f12078c754404183c63aaa01fcefd1f123c1a01dc02f017e))) (q (q (ReplayFast.packedGroup 5 0x1c419c83e702ee26cc13f80e904023fe417a8029134500b609a808f01ae005c188886b0fb60eac042400b826a060c1e380c1011e01bc074800b136a0d0401a80a700323924040802c806b04d41e380c10306002c4da8341011e03a46e9806f0b1e01c40f08762801704d400583c701d2035c06080b7079618c401d403181ae0f1c06080b7073e337c36582af069a01ec61f800d20ba022407d810d032e0064023806e805f035c050402da36e0642015c007005a001c82586db01e63832013c3b3024100961a581dc8047132c09b4021801603aa00fc00b02b90036005800c8037034c7bc814c801b00340ad400980360024045801b803e039c09a800b006e006c3188021038203240938b7703a5008600f800b009602ac064401f834200f40108f67003e362c2ea80491ea100860d080210046062421a80ad1eb1008e024803c8043068401e801f812a028a00dc0d701d2010471d80211c6a006c716806d0baa007a00dc0e70016301460380970036421c04e806b14c900860208e3b1f1210d400fce2922b234f200dcd3d01d210d48a58e351c52006c06b80ab010d006e00584430096452c7144015812226da009c6cf1fbe467c01a400f8a72002e08c81350c62002c08c800e80170524005400f825e001c09a80c1027603c406b80fd1e82116407880d7000e030409a81c1105a07b4000400d81d2003420680130016035c004806b10c600640148007026a04ec05a807f1ec100360d0800901ae00a48ac80a5000e04d403f400b81e2002607480d70012002c033814b000e04d409d80fd1e81002e091814b000e03ba004c13516d5001e0048135000e043c0aa80250db6412c1cd80d701c5001e003800b001a00240078007026a03c414f808c801b03c40a1400b800e002c08c843e8017001c08c81350c62002c00386ff00720192004c351000e04d400483db023210fc36d904b0c623e02004c135000e04640078351069e0184004800b01ce04c400687e50e0205143f481390b7a12540158020801b05a400380f1026a04643188061069e0d44007800b001a41dc00a801f0036212c01f4015801a16c42da800b000e04c40738043026a04640078351069e0184004841f092600540138b66801b002c003813101ce04d408c835100c218c4011801f005e00340dc402f8c6210fc0654023800e046404140098c6241ec0e581c90b62002486d801e801f035c007401f8db6412c21f81ce80371bfc36d816f03663dfc6cd85d51ebd003e09a80070232003c32e83150002054c078808d027e053a007c00701e246c2003c00f000e002c00f80bf026a035c00d813902d205540128673027e) (ReplayFast.packedGroup 4 0x23c06b80170c86002c087800d000e00440b486f7003214647b680e9001d003609481350016043c07c866102d21b8409280d7000e004400b808f002a0cf40748dd30172190c09a800d011d002e00e80e90016132c50c401d826a002c04780d7002e00744dc82fb10ce200c432880b01d22864366801e803b04d406b8017001615dc04786430182004400e8a190d9a1cb443288671016200c074801f826a035c00b8577011e190c019401d81d202e2005c00b005d003629a8686801704d41e380c1011e007c0c1858f001601141c58291004e00344db400b826a0f1c0608183003a010c00580b1136a0e1c00f808f052600363f680b30031002e09a83c7001603040c1801f011e035c00b9121001a103a00fc3c70182002c037401d830604d400583c70182023c06b8017138e26cc924800d80b621c2005c183026a023c06b8017078e0304188886b0fb60eac00580851369002e09a8129078e03041d5808f01ae005c18888651016217c408879d0aee079c005807b01be00b403882af069a0f0c1e6800d003203ec08481050b1a47740118fc102fe1b8401080d101761d3c191801d003e41341378098805b04d404780d7002e15dc19c829302ed002e09a83c70182023c06b8017016e0eac0c1800b0716079c188857710d61f6c01689b50062)) (q (ReplayFast.packedGroup 3 0x4d40478dd30c62000c005800701ae3e0c01586e9000a0052000c1350016035c0038011011e000405c86311ba63d9a000c1350006002c06b80070022005c04780010aee374c02b805d001b26fc04989fa800304d406b80290016001c0088017011e01f42b48001062a374c25e800b01ae05ac80f83cb0055000606b80170ad2002c003801100fa00048ac8f328007000c005800701ae00340498091138d003609a80030016035c00b808f0c8628fc3668bc310ca1dcc00380110a460afc5014003826a04a4005810f001a01e406b812501f21c940078fc3013e17b409a80d7002e023c321862300060094015400f826a) (q (ReplayFast.packedGroup 1 0x5c0478577000a015c009800c800b000400c80d70016001c008804d0005000600080f10002002c00380d7001213e40028161073a024c063801a800b) (ReplayFast.packedGroup 0 0x1d204d4000801901ae002c00380110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30332 : (runProg 6 (evenMask 217) (s30332,get4 s30332 0) p30332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h62 h64 h72 h79 h80 h84 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s30332 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1737,Z6286,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z7242,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z182,(R (R Z3978 u8 8) u72 72),Z182,Z182⟩,⟨(R u20 Z1202 20),(R Z5095 u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1948 u40 40),(R Z6490 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2844,Z7555,Z2844,Z2844⟩⟩,⟨⟨(R u15 Z531 15),Z4187,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1383,Z5621,Z1383,Z1383⟩,⟨Z2236,(R Z6670 u64 64),Z2236,Z2236⟩,⟨(R Z3049 u124 124),Z7691,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4652 u106 106),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1498 93),Z6050,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6850,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3353,(R Z7841 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z4858 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1818,Z6380,Z1818,Z1818⟩,⟨(R u60 Z2645 60),Z7337,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4012 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1251 u72 72),Z5144,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6528,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2875,Z7583,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z566 16),Z4378,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1407,(R Z5737 u106 106),Z1407,Z1407⟩,⟨Z2257,(R Z6712 u64 64),Z2257,Z2257⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7726 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4740 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1532 93),Z6114,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2466 104),Z6896,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R (R Z4889 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1848,Z6412,Z1848,Z1848⟩,⟨Z2734,Z7489,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4047 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,Z5464,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R Z6566 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z7629 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z593,Z4510,Z593,Z593⟩,⟨(R u60 Z1426 60),Z5962,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z6794,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3237 u61 61),(R Z7758 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z962,(R (R Z4762 u8 8) u72 72),Z962,Z962⟩,⟨(R u93 Z1590 93),Z6186,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7023,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1175,Z4997,Z1175,Z1175⟩,⟨Z1864,Z6450,Z1864,Z1864⟩,⟨Z2787,Z7512,Z2787,Z2787⟩⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,⟨Z1353,Z5588,Z1353,Z1353⟩,⟨Z2199,Z6636,Z2199,Z2199⟩,⟨Z2999,Z7667,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4555,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z6004,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6819,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7818,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4814 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1656 u80 80),(R Z6230 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z7152,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1762 u106 106),Z6350,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),Z7272,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z3992 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1208 20),Z5115,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u104 Z1954 104),Z6498,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2862 u64 64),Z7564,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z546,Z4322,Z546,Z546⟩,⟨Z1388,(R Z5637 u106 106),Z1388,Z1388⟩,⟨Z2240,Z6678,Z2240,Z2240⟩,⟨(R u60 Z3055 60),Z7699,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4671 u106 106),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1502 29),Z6066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6864,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3382,Z7846,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R Z4863 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1826,Z6388,Z1826,Z1826⟩,⟨(R Z2675 u124 124),(R Z7361 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z290,(R (R (R Z4022 u8 8) u72 72) u106 106),Z290,Z290⟩,⟨(R u29 Z1255 29),(R Z5158 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6542,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2879,Z7588,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z572 16),Z4428,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1411,(R Z5768 u106 106),Z1411,Z1411⟩,⟨(R u60 Z2262 60),Z6742,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7734,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z901,(R (R Z4745 u8 8) u72 72),Z901,Z901⟩,⟨(R u29 Z1555 29),Z6130,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 Z2478 104),Z6952,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,(R (R Z4897 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1852,Z6424,Z1852,Z1852⟩,⟨(R u62 Z2754 62),Z7495,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1332,(R Z5488 u106 106),Z1332,Z1332⟩,⟨Z2151,Z6578,Z2151,Z2151⟩,⟨Z2946,Z7637,Z2946,Z2946⟩⟩,⟨⟨Z600,Z4520,Z600,Z600⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5976,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6801,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3245,(R Z7767 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4799 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1612 16),Z6198,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2518 113),Z7082,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R Z5005 u106 106),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6458,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2817,Z7517,Z2817,Z2817⟩⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,⟨Z1357,Z5593,Z1357,Z1357⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,⟨(R u60 Z3006 60),Z7673,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z685 16),Z4567,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1486 93),Z6012,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6826,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,Z7824,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6244,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z7170,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R Z4845 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z1788 u39 39),Z6358,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R Z7286 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4002 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,Z5127,Z1216,Z1216⟩,⟨Z1975,Z6510,Z1975,Z1975⟩,⟨Z2867,Z7572,Z2867,Z2867⟩⟩,⟨⟨Z558,Z4336,Z558,Z558⟩,⟨Z1394,Z5668,Z1394,Z1394⟩,⟨Z2244,(R Z6688 u64 64),Z2244,Z2244⟩,⟨(R u60 Z3062 60),Z7715,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4695,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6082,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2409 109),Z6872,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,(R (R Z4870 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1833,Z6396,Z1833,Z1833⟩,⟨(R (R Z2679 u84 84) u124 124),Z7380,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4028 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6550,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u104 Z2883 104),Z7614,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u16 Z577 16),Z4448,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u20 Z1415 20),(R Z5798 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2277,Z6757,Z2277,Z2277⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7748,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z929,(R (R Z4753 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6150,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2506 113),Z6975,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3527⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1154,Z4910,Z1154,Z1154⟩,⟨(R u104 Z1856 104),Z6432,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2773,(R Z7500 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨Z2158,Z6588,Z2158,Z2158⟩,⟨(R u60 Z2960 60),(R Z7642 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z607,Z4530,Z607,Z607⟩,⟨Z1451,Z5984,Z1451,Z1451⟩,⟨(R u109 Z2316 109),Z6806,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3298,(R Z7781 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z988,(R (R Z4803 u8 8) u72 72),Z988,Z988⟩,⟨Z1639,Z6210,Z1639,Z1639⟩,⟨(R u49 Z2523 49),(R Z7106 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5015,Z1193,Z1193⟩,⟨Z1924,Z6470,Z1924,Z1924⟩,⟨(R u103 Z2823 103),Z7525,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4163 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1368,Z5603,Z1368,Z1368⟩,⟨Z2219,Z6654,Z2219,Z2219⟩,⟨Z3038,Z7680,Z3038,Z3038⟩⟩,⟨⟨(R Z719 u80 80),(R Z4595 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z6020,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6834,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3331,Z7830,Z3331,Z3331⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4825 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6258,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z7205,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1114,Z1114⟩,⟨Z1800,Z6368,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z7326,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R (R Z4008 u8 8) u72 72),Z244,Z244⟩,⟨Z1236,Z5139,Z1236,Z1236⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6518,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2871,Z7578,Z2871,Z2871⟩⟩,⟨⟨Z562,Z4356,Z562,Z562⟩,⟨Z1401,(R Z5710 u106 106),Z1401,Z1401⟩,⟨(R u60 Z2252 60),Z6696,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3072 60),Z7721,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4736 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),(R Z6098 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R Z6877 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1135,Z1135⟩,⟨(R Z1840 u40 40),Z6404,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2713 113),Z7386,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4034 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1304,Z5439,Z1304,Z1304⟩,⟨(R u104 Z2073 104),Z6558,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2893,Z7621,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z582 16),Z4474,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u60 Z1420 60),Z5954,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6773,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7754,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4757 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6170,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2510 113),Z6995,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z4917,Z1167,Z1167⟩,⟨Z1860,Z6440,Z1860,Z1860⟩,⟨(R Z2782 u126 126),Z7507,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,⟨Z1348,Z5526,Z1348,Z1348⟩,⟨Z2162,(R Z6600 u64 64),Z2162,Z2162⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7651 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4536,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5992,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z6813,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7786 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4808 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1647,Z6220,Z1647,Z1647⟩,⟨(R u49 Z2528 49),Z7130,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1198,Z5053,Z1198,Z1198⟩,⟨Z1943,Z6482,Z1943,Z1943⟩,⟨(R u103 Z2833 103),Z7546,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z511 u106 106),Z4170,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1376,Z5612,Z1376,Z1376⟩,⟨Z2225,Z6662,Z2225,Z2225⟩,⟨Z3045,(R Z7686 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4608,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1494 93),(R Z6028 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6842,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z4829 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1723,Z6272,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z7237 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1076 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1759 u106 106),Z6288,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2588 49),Z7243,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3979 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1203,Z5096,Z1203,Z1203⟩,⟨Z1949,(R Z6492 u64 64),Z1949,Z1949⟩,⟨Z2847,(R Z7556 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z536,Z4314,Z536,Z536⟩,⟨Z1384,Z5624,Z1384,Z1384⟩,⟨Z2237,(R Z6672 u64 64),Z2237,Z2237⟩,⟨(R Z3050 u124 124),Z7694,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4655 u106 106),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1499 93),Z6054,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6851,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3359,(R Z7842 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1120,(R (R Z4859 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1820,Z6382,Z1820,Z1820⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7341,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4014 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5147,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6532 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2876 104),Z7585,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z567,Z4418,Z567,Z567⟩,⟨Z1408,Z5749,Z1408,Z1408⟩,⟨(R u60 Z2258 60),Z6734,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7730,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4741 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1534 93),Z6118,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u104 Z2469 104),Z6927,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,(R (R Z4890 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u104 Z1849 104),Z6414,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u62 Z2748 62),Z7490,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4048 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1327,(R Z5474 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z6568 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z7630,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,Z4511,Z594,Z594⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5966,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2302 45),Z6795,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3242,Z7760,Z3242,Z3242⟩⟩,⟨⟨Z979,(R (R Z4763 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1592 93),Z6190,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z7024,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1178,Z5001,Z1178,Z1178⟩,⟨Z1868,Z6452,Z1868,Z1868⟩,⟨Z2789,Z7513,Z2789,Z2789⟩⟩,⟨⟨Z488,Z4130,Z488,Z488⟩,⟨Z1354,Z5589,Z1354,Z1354⟩,⟨Z2209,Z6638,Z2209,Z2209⟩,⟨(R u60 Z3000 60),Z7668,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6006,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2326 109),Z6822,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z7820,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4815 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1657 u80 80),(R Z6232 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z7158,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1091,Z1091⟩,⟨(R Z1763 u106 106),Z6352,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),Z7273,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z3994 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1210,Z5117,Z1210,Z1210⟩,⟨(R u104 Z1962 104),Z6500,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7565 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z547,Z4326,Z547,Z547⟩,⟨Z1390,Z5646,Z1390,Z1390⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,⟨(R u60 Z3056 60),Z7702,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4672 u106 106),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6068,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2394 45),(R Z6868 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3384,(R Z7847 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R (R Z4864 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1827,Z6390,Z1827,Z1827⟩,⟨(R (R Z2676 u84 84) u124 124),Z7364,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z291,(R (R (R Z4023 u8 8) u72 72) u106 106),Z291,Z291⟩,⟨(R u29 Z1260 29),(R Z5177 u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6544,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u104 Z2880 104),Z7598,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z573,(R Z4442 u106 106),Z573,Z573⟩,⟨Z1412,(R Z5770 u106 106),Z1412,Z1412⟩,⟨Z2264,Z6743,Z2264,Z2264⟩,⟨(R u62 Z3176 62),Z7735,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z908,(R (R Z4746 u8 8) u72 72),Z908,Z908⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6142,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2484 u80 80),Z6953,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R (R Z4900 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,⟨Z2757,Z7496,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z4066,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,(R Z5489 u106 106),Z1333,Z1333⟩,⟨Z2152,Z6580,Z2152,Z2152⟩,⟨(R u60 Z2949 60),Z7638,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z601,(R Z4526 u106 106),Z601,Z601⟩,⟨Z1440,Z5978,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6802,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,Z7776,Z3260,Z3260⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4800 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1620 16),Z6200,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2519 113),Z7083,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,Z5006,Z1182,Z1182⟩,⟨(R u109 Z1905 109),Z6460,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2820,Z7519,Z2820,Z2820⟩⟩,⟨⟨Z499,Z4148,Z499,Z499⟩,⟨Z1358,Z5598,Z1358,Z1358⟩,⟨Z2213,Z6648,Z2213,Z2213⟩,⟨(R u60 Z3009 60),Z7675,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z696 u13 13),Z4575,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1487 93),Z6014,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R Z6828 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,Z7825,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4820 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z7181,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R (R Z4848 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1789,Z6360,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z7314,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4004 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1219 20),Z5128,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6512,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2868,Z7575,Z2868,Z2868⟩⟩,⟨⟨(R Z559 u79 79),Z4345,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1395,Z5693,Z1395,Z1395⟩,⟨(R u60 Z2245 60),Z6690,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3066 60),Z7716,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4707,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z6086,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6873 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,(R (R Z4871 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1834,(R Z6398 u64 64),Z1834,Z1834⟩,⟨(R (R Z2680 u84 84) u124 124),Z7381,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4030 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5436 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6552,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2884,Z7616,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z578 16),Z4466,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1416,Z5807,Z1416,Z1416⟩,⟨Z2286,Z6759,Z2286,Z2286⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7749,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4754 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1566 29),Z6154,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z6979,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z4911,Z1155,Z1155⟩,⟨(R u104 Z1857 104),Z6434,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2776,Z7501,Z2776,Z2776⟩⟩,⟨⟨Z471,Z4080,Z471,Z471⟩,⟨Z1343,Z5511,Z1343,Z1343⟩,⟨Z2159,Z6592,Z2159,Z2159⟩,⟨(R u60 Z2962 60),Z7643,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z611,Z4531,Z611,Z611⟩,⟨(R (R Z1461 u84 84) u124 124),Z5986,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6807,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3299,Z7782,Z3299,Z3299⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4804 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1641,Z6212,Z1641,Z1641⟩,⟨(R u49 Z2524 49),Z7112,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1195,(R Z5036 u106 106),Z1195,Z1195⟩,⟨Z1930,Z6472,Z1930,Z1930⟩,⟨(R u103 Z2827 103),Z7532,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4164 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1369,Z5607,Z1369,Z1369⟩,⟨Z2220,Z6656,Z2220,Z2220⟩,⟨Z3042,(R Z7681 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z720 u80 80),(R Z4596 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z6022,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6836,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3333,(R Z7831 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z4826 u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z7208,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,(R (R Z4853 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u103 Z1808 103),Z6374,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),Z7330,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R (R Z4009 u8 8) u72 72),Z247,Z247⟩,⟨Z1242,(R Z5141 u106 106),Z1242,Z1242⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6520,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u104 Z2872 104),Z7579,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z563 u79 79),Z4366,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1403,(R Z5718 u106 106),Z1403,Z1403⟩,⟨Z2253,Z6704,Z2253,Z2253⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7722 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4737 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R Z6100 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6881,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1137,Z1137⟩,⟨(R Z1844 u40 40),Z6406,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7387 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R (R Z4035 u8 8) u72 72),Z300,Z300⟩,⟨Z1307,Z5455,Z1307,Z1307⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6560,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u49 Z2895 49),(R Z7622 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z583 16),Z4476,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5956,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6774,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7755,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z934,(R (R Z4758 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1580 93),Z6178,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z7003,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1169,Z4920,Z1169,Z1169⟩,⟨(R u104 Z1861 104),Z6444,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2783,Z7509,Z2783,Z2783⟩⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,⟨Z1349,(R Z5544 u106 106),Z1349,Z1349⟩,⟨Z2189,Z6630,Z2189,Z2189⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7653,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4538,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),Z5994,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6815,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7789,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4809 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1650,Z6224,Z1650,Z1650⟩,⟨(R u49 Z2529 49),Z7131,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z3973 u8 8) u72 72),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1199,Z5089,Z1199,Z1199⟩,⟨(R Z1945 u40 40),Z6484,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2835,Z7547,Z2835,Z2835⟩⟩,⟨⟨Z512,Z4171,Z512,Z512⟩,⟨Z1380,Z5613,Z1380,Z1380⟩,⟨Z2230,Z6664,Z2230,Z2230⟩,⟨(R Z3046 u124 124),(R Z7687 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4619,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u93 Z1495 93),Z6034,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6843,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3341,(R Z7836 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z1042,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1042,Z1042⟩,⟨Z1734,Z6274,Z1734,Z1734⟩,⟨(R u49 Z2578 49),Z7238,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1077 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1760 u106 106),(R Z6290 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2589 49),Z7251,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3980 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1205,Z5097,Z1205,Z1205⟩,⟨(R Z1950 u40 40),Z6494,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2853,Z7558,Z2853,Z2853⟩⟩,⟨⟨Z541,Z4316,Z541,Z541⟩,⟨Z1385,(R Z5633 u106 106),Z1385,Z1385⟩,⟨Z2238,Z6674,Z2238,Z2238⟩,⟨Z3051,Z7695,Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4656 u106 106),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨Z1500,Z6058,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6855 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3373,Z7844,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1121,Z1121⟩,⟨Z1821,Z6384,Z1821,Z1821⟩,⟨(R u20 Z2647 20),(R Z7342 u64 64),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z281,(R (R Z4015 u8 8) u72 72),Z281,Z281⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5150 u106 106),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2022 103),Z6534,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2877,Z7586,Z2877,Z2877⟩⟩,⟨⟨Z569,Z4422,Z569,Z569⟩,⟨Z1409,(R Z5754 u106 106),Z1409,Z1409⟩,⟨(R u60 Z2259 60),Z6735,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7731 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z897 20),(R (R Z4742 u8 8) u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨(R u104 Z2472 104),Z6948,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,(R (R Z4893 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u104 Z1850 104),Z6416,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 Z2749 62),Z7492,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5475,Z1329,Z1329⟩,⟨(R Z2133 u106 106),Z6574,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2939 113),(R Z7631 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z595,Z4516,Z595,Z595⟩,⟨(R u60 Z1429 60),Z5968,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2303 45),Z6799,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3243,Z7761,Z3243,Z3243⟩⟩,⟨⟨Z980,(R (R Z4764 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1594 93),Z6192,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),Z7029,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1179,Z5002,Z1179,Z1179⟩,⟨(R u45 Z1879 45),Z6454,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2796,Z7515,Z2796,Z2796⟩⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,⟨Z1355,(R Z5591 u106 106),Z1355,Z1355⟩,⟨Z2210,Z6640,Z2210,Z2210⟩,⟨(R u60 Z3004 60),Z7671,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z671,(R Z4563 u106 106),Z671,Z671⟩,⟨(R u93 Z1484 93),Z6008,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6823,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7821,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4816 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1658 u80 80),Z6238,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),Z7165,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4843 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1765,Z6354,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z7280,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z3996 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z1212 20),(R Z5120 u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u104 Z1963 104),Z6506,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7567,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z548,Z4333,Z548,Z548⟩,⟨Z1391,Z5658,Z1391,Z1391⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,⟨(R u60 Z3060 60),Z7712,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4679,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),Z6078,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6869,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3385,(R Z7848 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z4867 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1828,Z6392,Z1828,Z1828⟩,⟨(R Z2677 u84 84),(R Z7369 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z292,(R (R (R Z4024 u8 8) u72 72) u106 106),Z292,Z292⟩,⟨(R u29 Z1261 29),Z5418,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6546,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2881,Z7599,Z2881,Z2881⟩⟩,⟨⟨Z574,(R Z4444 u106 106),Z574,Z574⟩,⟨Z1413,Z5779,Z1413,Z1413⟩,⟨Z2273,Z6748,Z2273,Z2273⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7736,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z926,(R (R Z4747 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1557 29),Z6146,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2498 49),Z6956,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,Z4906,Z1147,Z1147⟩,⟨Z1854,Z6428,Z1854,Z1854⟩,⟨Z2764,Z7498,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z4072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R Z5490 u106 106),Z1335,Z1335⟩,⟨Z2156,Z6582,Z2156,Z2156⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7640,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z605,(R Z4527 u106 106),Z605,Z605⟩,⟨Z1442,Z5980,Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,Z7777,Z3261,Z3261⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4801 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1628 u64 64),Z6206,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),Z7095,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,Z5007,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6466,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2821 103),Z7520,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z502,Z4151,Z502,Z502⟩,⟨Z1359,Z5599,Z1359,Z1359⟩,⟨Z2217,(R Z6650 u64 64),Z2217,Z2217⟩,⟨Z3012,Z7676,Z3012,Z3012⟩⟩,⟨⟨Z715,Z4576,Z715,Z715⟩,⟨(R u93 Z1488 93),Z6016,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6832,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3327,(R Z7826 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4821 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6250,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z7183,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R (R Z4849 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1791 u39 39),Z6362,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z7318,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4006 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1229,(R Z5131 u106 106),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6514,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u104 Z2869 104),Z7576,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z560 u79 79),Z4351,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1396,Z5694,Z1396,Z1396⟩,⟨(R u60 Z2248 60),Z6692,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3067 60),Z7718,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4719,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6090,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2411 109),Z6875,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R (R Z4872 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1838,(R Z6400 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R Z7382 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4031 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),Z5437,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2067 104),Z6554,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2885 104),Z7618,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z580,Z4468,Z580,Z580⟩,⟨(R u60 Z1417 60),(R Z5849 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6763 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7751,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4755 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6156,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2508 113),Z6986,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,(R Z4914 u106 106),Z1158,Z1158⟩,⟨Z1858,Z6436,Z1858,Z1858⟩,⟨Z2779,Z7505,Z2779,Z2779⟩⟩,⟨⟨Z472,(R Z4095 u106 106),Z472,Z472⟩,⟨Z1344,(R Z5514 u106 106),Z1344,Z1344⟩,⟨Z2160,Z6596,Z2160,Z2160⟩,⟨(R u62 Z2965 62),Z7645,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z612 u80 80),Z4534,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5988,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z6811,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3300,Z7784,Z3300,Z3300⟩⟩,⟨⟨(R u20 Z991 20),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1643,Z6214,Z1643,Z1643⟩,⟨(R u49 Z2525 49),(R Z7117 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1196,(R Z5041 u106 106),Z1196,Z1196⟩,⟨Z1931,Z6474,Z1931,Z1931⟩,⟨(R u103 Z2830 103),Z7533,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z509 u106 106),Z4165,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1370,Z5608,Z1370,Z1370⟩,⟨Z2223,Z6658,Z2223,Z2223⟩,⟨Z3043,Z7683,Z3043,Z3043⟩⟩,⟨⟨(R Z721 u80 80),Z4599,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),Z6024,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6839,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,(R Z7832 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4827 u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6268,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z7209,Z2574,Z2574⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1117,(R (R Z4854 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u103 Z1809 103),Z6376,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R Z7331 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z267,(R (R Z4010 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1249 u84 84),Z5142,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6522,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2873,Z7581,Z2873,Z2873⟩⟩,⟨⟨(R Z564 u79 79),Z4370,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1404,(R Z5732 u106 106),Z1404,Z1404⟩,⟨(R u60 Z2254 60),(R Z6706 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7724,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4738 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z6102,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z6882 u64 64),Z2435,Z2435⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1138,Z1138⟩,⟨(R u104 Z1845 104),Z6408,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2720 113),Z7390,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4036 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1321,Z5459,Z1321,Z1321⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7625,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z584 16),Z4490,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1423 60),Z5958,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2297 45),(R Z6778 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7756,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z936,(R (R Z4759 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1581 93),Z6182,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z7016,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1170,Z4955,Z1170,Z1170⟩,⟨(R u104 Z1862 104),(R Z6446 u64 64),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2784 u126 126),Z7510,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z483,Z4118,Z483,Z483⟩,⟨Z1350,Z5546,Z1350,Z1350⟩,⟨Z2197,Z6632,Z2197,Z2197⟩,⟨(R (R Z2996 u106 106) u124 124),Z7654,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4550,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),Z5996,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R Z6817 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7790 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4812 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1653 u80 80),Z6226,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),Z7138,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3974 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1200,Z5091,Z1200,Z1200⟩,⟨(R Z1946 u40 40),Z6486,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2840,Z7552,Z2840,Z2840⟩⟩,⟨⟨(R u15 Z518 15),Z4172,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,Z5616,Z1381,Z1381⟩,⟨Z2231,Z6666,Z2231,Z2231⟩,⟨(R Z3047 u124 124),Z7688,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4649 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u93 Z1496 93),Z6038,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R Z6847 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R Z7839 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,Z6278,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z7239,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,(R Z6292 u64 64),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z7259,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z3990 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1206 20),Z5098,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u104 Z1951 104),Z6496,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7559,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z542,Z4318,Z542,Z542⟩,⟨Z1386,(R Z5634 u106 106),Z1386,Z1386⟩,⟨Z2239,Z6676,Z2239,Z2239⟩,⟨(R u60 Z3054 60),Z7698,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4659 u106 106),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1501 29),Z6062,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6863,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3375,(R Z7845 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z1122,(R (R Z4862 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1822,Z6386,Z1822,Z1822⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7351,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z282,(R (R Z4016 u8 8) u72 72),Z282,Z282⟩,⟨Z1254,Z5153,Z1254,Z1254⟩,⟨(R u103 Z2029 103),Z6536,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u104 Z2878 104),(R Z7587 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u16 Z570 16),Z4426,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1410,Z5757,Z1410,Z1410⟩,⟨(R u60 Z2261 60),Z6736,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7732 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z898 20),(R (R (R Z4744 u8 8) u72 72) u106 106),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 Z1554 29),Z6126,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2475 104),Z6949,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R (R Z4894 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u104 Z1851 104),Z6422,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2750,Z7494,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z4052,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5476,Z1330,Z1330⟩,⟨Z2150,Z6576,Z2150,Z2150⟩,⟨Z2942,Z7636,Z2942,Z2942⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5974,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2306 45),Z6800,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3244,(R Z7762 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z981,(R (R Z4767 u8 8) u72 72),Z981,Z981⟩,⟨Z1606,Z6194,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z7030 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,Z5003,Z1180,Z1180⟩,⟨(R u45 Z1880 45),Z6456,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2810 u39 39),Z7516,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,⟨Z1356,Z5592,Z1356,Z1356⟩,⟨Z2211,Z6642,Z2211,Z2211⟩,⟨(R u60 Z3005 60),(R Z7672 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4566,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1485 93),Z6010,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6824,Z2329,Z2329⟩,⟨Z3319,(R Z7822 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4817 u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7169 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R (R Z4844 u8 8) u72 72),Z1096,Z1096⟩,⟨(R Z1787 u39 39),Z6356,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z7285,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3998 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1214 20),Z5126,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u104 Z1966 104),Z6508,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7571,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z554,Z4334,Z554,Z554⟩,⟨Z1392,Z5667,Z1392,Z1392⟩,⟨Z2243,Z6684,Z2243,Z2243⟩,⟨(R u60 Z3061 60),Z7713,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4691,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1506 29),Z6080,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6871,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3412,(R Z7852 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1128,Z1128⟩,⟨Z1832,Z6394,Z1832,Z1832⟩,⟨(R (R Z2678 u84 84) u124 124),Z7377,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z293,(R (R Z4025 u8 8) u72 72),Z293,Z293⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6548,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u104 Z2882 104),Z7612,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u16 Z576 16),Z4447,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1414,Z5782,Z1414,Z1414⟩,⟨Z2275,Z6753,Z2275,Z2275⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7740 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z927,(R (R Z4750 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1564 29),Z6148,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6971,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z1148,Z4908,Z1148,Z1148⟩,⟨(R u104 Z1855 104),Z6430,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2770,Z7499,Z2770,Z2770⟩⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,⟨Z1336,(R Z5493 u106 106),Z1336,Z1336⟩,⟨Z2157,Z6584,Z2157,Z2157⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7641,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z606,(R Z4528 u106 106),Z606,Z606⟩,⟨Z1445,Z5982,Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,Z7779,Z3263,Z3263⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4802 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1637,Z6208,Z1637,Z1637⟩,⟨Z2522,Z7101,Z2522,Z2522⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,Z5011,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6468,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2822,(R Z7521 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z506,Z4155,Z506,Z506⟩,⟨Z1360,(R Z5601 u106 106),Z1360,Z1360⟩,⟨Z2218,(R Z6652 u64 64),Z2218,Z2218⟩,⟨Z3018,(R Z7677 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z718 u80 80),Z4587,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z6018,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6833,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,Z7828,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4822 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7187 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R (R Z4850 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u103 Z1796 103),Z6366,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z7320,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4007 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1231,Z5138,Z1231,Z1231⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6516,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2870,(R Z7577 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R Z561 u79 79),Z4354,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1400,Z5704,Z1400,Z1400⟩,⟨(R u60 Z2250 60),Z6694,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3068 60),Z7720,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4733 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6094,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6876,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1134,(R (R Z4875 u8 8) u72 72),Z1134,Z1134⟩,⟨(R Z1839 u40 40),Z6402,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2708 113),Z7383,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4032 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),Z5438,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2070 104),Z6556,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2886 104),Z7620,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z581,Z4470,Z581,Z581⟩,⟨(R u20 Z1418 20),Z5859,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6772,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3211,(R Z7753 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4756 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1568 29),Z6158,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z6987,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z4916,Z1161,Z1161⟩,⟨Z1859,Z6438,Z1859,Z1859⟩,⟨(R Z2781 u126 126),Z7506,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z475,(R Z4096 u106 106),Z475,Z475⟩,⟨Z1347,Z5522,Z1347,Z1347⟩,⟨Z2161,(R Z6598 u64 64),Z2161,Z2161⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7646,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4535,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5990,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z6812,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,Z7785,Z3310,Z3310⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4807 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1645,Z6218,Z1645,Z1645⟩,⟨(R u49 Z2527 49),Z7128,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1197,Z5042,Z1197,Z1197⟩,⟨Z1934,Z6478,Z1934,Z1934⟩,⟨(R u103 Z2832 103),Z7536,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z510 u106 106),Z4167,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1375,(R Z5610 u106 106),Z1375,Z1375⟩,⟨Z2224,Z6660,Z2224,Z2224⟩,⟨Z3044,(R Z7684 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z722,Z4603,Z722,Z722⟩,⟨(R u93 Z1493 93),(R Z6026 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6841,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3337,Z7834,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z4828 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨Z2575,Z7233,Z2575,Z2575⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R (R Z4855 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1815,Z6378,Z1815,Z1815⟩,⟨(R u60 (R u20 Z2637 20) 60),Z7332,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4011 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5143,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6524,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u104 Z2874 104),Z7582,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z565,Z4374,Z565,Z565⟩,⟨Z1406,(R Z5734 u106 106),Z1406,Z1406⟩,⟨(R u60 Z2256 60),(R Z6708 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7725,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z6106,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6895,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1139,Z1139⟩,⟨Z1847,Z6410,Z1847,Z1847⟩,⟨Z2731,(R Z7397 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4046 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z5463,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6564,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z7628,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z585,Z4494,Z585,Z585⟩,⟨(R u20 Z1424 20),Z5960,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2298 45),Z6793,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7757,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u20 Z941 20),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1583 93),Z6184,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),Z7017,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1173,Z4960,Z1173,Z1173⟩,⟨(R u104 Z1863 104),(R Z6448 u64 64),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2786 u126 126),(R Z7511 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z485,Z4119,Z485,Z485⟩,⟨Z1352,Z5550,Z1352,Z1352⟩,⟨Z2198,Z6634,Z2198,Z2198⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7659 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4552,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z6002,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6818,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3315 u124 124),Z7794,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4813 u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1655 u80 80),Z6228,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z7139,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩,⟨⟨⟨Z176,(R (R Z3976 u8 8) u72 72),Z176,Z176⟩,⟨Z1201,Z5093,Z1201,Z1201⟩,⟨(R Z1947 u40 40),Z6488,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2841,Z7554,Z2841,Z2841⟩⟩,⟨⟨(R u15 Z519 15),Z4175,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,(R Z5618 u106 106),Z1382,Z1382⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,⟨(R Z3048 u124 124),Z7690,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4651 u106 106),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1497 93),Z6046,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z6849,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,Z7840,Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1736,Z6284,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z7241,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30332 ok30332)
