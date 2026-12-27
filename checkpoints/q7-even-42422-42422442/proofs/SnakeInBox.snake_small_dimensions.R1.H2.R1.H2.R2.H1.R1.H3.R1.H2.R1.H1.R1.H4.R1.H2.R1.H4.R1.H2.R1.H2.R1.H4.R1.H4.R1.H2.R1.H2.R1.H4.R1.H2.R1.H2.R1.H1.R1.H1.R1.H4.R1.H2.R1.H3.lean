import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s18904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135023662652096542) (lf 57349) (lf 57349)) (node (lf 31339638579237) (lf 1130531059214909452) (lf 31339638579237) (lf 31339638579237)) (lf 108807751456828358694338600) (lf 3359067)) (node (node (lf 9740205152082650513412) (lf 810742497369554988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8523341871) (lf 138004279394360) (lf 8523341871) (lf 8523341871)) (lf 16175177961) (lf 131952334995486)) (node (node (lf 14429905047) (lf 1080959575597514798) (lf 14429905047) (lf 14429905047)) (node (lf 7852433477) (lf 6124985643284297842702) (lf 7852433477) (lf 7852433477)) (lf 140204310323383) (lf 245776)) (node (node (lf 57728185999369) (lf 16912449632) (lf 57728185999369) (lf 57728185999369)) (node (lf 1827031) (lf 936839987327336486) (lf 1827031) (lf 1827031)) (lf 3375377) (lf 1135024762163740688))) (node (node (node (lf 1335431) (lf 6715389554328785485864) (lf 1335431) (lf 1335431)) (node (lf 134152566636692) (lf 1130531059349127182) (lf 134152566636692) (lf 134152566636692)) (lf 15906726059) (lf 3211625)) (node (node (lf 9887652990688889487364) (lf 138550008840236) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1761481) (lf 1130531063778312272) (lf 1761481) (lf 1761481)) (lf 68727597867061) (lf 11678277678)) (node (node (lf 1288081174635470862) (lf 9150539922645040398388) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16577650839) (lf 7674584203072756809742) (lf 16577650839) (lf 16577650839)) (lf 136905775554793) (lf 783720896249823248)) (node (node (lf 11611234443) (lf 9298276022413756923988) (lf 11611234443) (lf 11611234443)) (node (lf 1892515) (lf 1044949469739221048) (lf 1892515) (lf 1892515)) (lf 3440927) (lf 1080956277062172702))) (node (node (node (lf 11074084997) (lf 9150404808059149271080) (lf 11074084997) (lf 11074084997)) (node (lf 100617260679318) (lf 85222217941014) (lf 100617260679318) (lf 100617260679318)) (lf 9298240007368016167084) (lf 3277175)) (node (node (lf 44531361898509) (lf 9372026947921477763116) (lf 44531361898509) (lf 44531361898509)) (node (lf 7047028745) (lf 1130538762373087342) (lf 7047028745) (lf 7047028745)) (lf 136905641205941) (lf 1117002666804314179)) (node (node (lf 99517145063557) (lf 1080963973644025910) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007711) (lf 8781532962685419290638) (lf 1007711) (lf 1007711)) (lf 139104664527069) (lf 819754091852234768)) (node (node (lf 1062944631225090188) (lf 9298276037806919712880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443580645) (lf 127557308317776) (lf 16443580645) (lf 16443580645)) (lf 3375405) (lf 95663954444318))) (node (node (node (lf 11208302727) (lf 9371900844932887904296) (lf 11208302727) (lf 11208302727)) (node (lf 1466523) (lf 137999849816102) (lf 1466523) (lf 1466523)) (lf 17114734831) (lf 10938990608)) (node (node (lf 117110136283283) (lf 116559910174766) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040730767) (lf 9127264264) (lf 16040730767) (lf 16040730767)) (lf 69826975260727) (lf 1144030862041055299)) (node (node (lf 127005875364007) (lf 9150666034429723279432) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224371956932425629850) (lf 91269531746326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227907) (lf 1117002666804314128)) (node (node (lf 1433769) (lf 1044920334828765192) (lf 1433769) (lf 1433769)) (lf 16040927463) (lf 3473723) (lf 109957605818398)))) (node (node (node (node (lf 286727) (lf 1117010363385823262) (lf 286727) (lf 286727)) (node (lf 64325255864357) (lf 10403020812) (lf 64325255864357) (lf 64325255864357)) (lf 136905372803301) (lf 3539291)) (node (node (lf 13490004101) (lf 9150404810258172526636) (lf 13490004101) (lf 13490004101)) (node (lf 680003) (lf 138005219033144) (lf 680003) (lf 680003)) (lf 1990771) (lf 900812295390167080)) (node (node (lf 1237129) (lf 9298239972726016966702) (lf 1237129) (lf 1237129)) (node (lf 134704470204565) (lf 9076464695083194810382) (lf 134704470204565) (lf 134704470204565)) (lf 9150697582724241866934) (lf 138546786844688)) (node (node (lf 11342766217) (lf 139654083887216) (lf 11342766217) (lf 11342766217)) (node (lf 843877) (lf 107763280150566) (lf 843877) (lf 843877)) (lf 3277077) (lf 1117024657037197328))) (node (node (node (lf 1089541) (lf 9371720700947792756776) (lf 1089541) (lf 1089541)) (node (lf 65424767508519) (lf 16845488142) (lf 65424767508519) (lf 65424767508519)) (lf 68726792478765) (lf 3342697)) (node (node (lf 11543879818) (lf 8855392013067104190508) (lf 11543879818) (lf 11543879818)) (node (lf 1892487) (lf 1130538760359821392) (lf 1892487) (lf 1892487)) (lf 112434676557187077582389300) (lf 95668451147822)) (node (node (lf 352291) (lf 1116991671688233012) (lf 352291) (lf 352291)) (node (lf 8120885333) (lf 7674593210272011567118) (lf 8120885333) (lf 8120885333)) (lf 16712122600) (lf 954857684640038928)) (node (node (lf 1417261) (lf 1117010363385905238) (lf 1417261) (lf 1417261)) (node (lf 1089999768121016482) (lf 1071984262045827128) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195173) (lf 783720896249823262))) (node (node (node (lf 11074183301) (lf 8855337967672552390696) (lf 11074183301) (lf 11074183301)) (node (lf 31339772813353) (lf 1130531059885998102) (lf 31339772813353) (lf 31339772813353)) (lf 1135039063399366828) (lf 3219847)) (node (node (lf 1225023080250851340) (lf 100067235512366) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 15638077641) (lf 16510050422) (lf 15638077641) (lf 15638077641)) (lf 134705544077493) (lf 14362001475)) (node (node (lf 6641602578041397330052) (lf 9150666024534118629430) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1810635) (lf 9076842997451894620174) (lf 1810635) (lf 1810635)) (lf 1139548161054703836) (lf 1080962874132037648)) (node (node (lf 11142112669538808283150) (lf 698136016694919176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906676933) (lf 135255768875116) (lf 15906676933) (lf 15906676933)) (lf 3359023) (lf 819754091852234782))) (node (node (node (lf 1171591) (lf 1116985074618466344) (lf 1171591) (lf 1171591)) (node (lf 2056347) (lf 1044926383417786406) (lf 2056347) (lf 2056347)) (lf 16040943791) (lf 548880)) (node (node (lf 117110136283269) (lf 136351119769646) (lf 117110136283269) (lf 117110136283269)) (node (lf 1071978771065159822) (lf 134149546344456) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 140204444672243) (lf 131948912312355)) (node (node (lf 8486322021408760414342) (lf 117661971955796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 794717) (lf 107762206408726) (lf 794717) (lf 794717)) (lf 3318163) (lf 14362001424)) (node (node (lf 16174653609) (lf 1130537656016338952) (lf 16174653609) (lf 16174653609)) (lf 16577847527) (lf 3547567) (lf 1144024264971190302)))) (node (node (node (node (lf 548883) (lf 138546787385374) (lf 548883) (lf 548883)) (node (lf 93091568025198314593337364) (lf 747682759824424974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 136905372803241) (lf 3473761)) (node (node (lf 9597722763) (lf 900814489917128748) (lf 9597722763) (lf 9597722763)) (node (lf 11953940559313576148996) (lf 1130517868833275972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16443662515) (lf 783720896249823267)) (node (node (lf 1269899) (lf 109963242962996) (lf 1269899) (lf 1269899)) (node (lf 1098995421161226388) (lf 7231799294908138962958) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147509) (lf 900812289282998288)) (node (node (lf 15637749925) (lf 9298122900026426048596) (lf 15637749925) (lf 15637749925)) (node (lf 942187) (lf 9002947947960004640806) (lf 942187) (lf 942187)) (lf 3375389) (lf 1144050653250650128))) (node (node (node (lf 4630585349) (lf 9150368779262130241576) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 1130511268542185492) (lf 65424633159703) (lf 65424633159703)) (lf 13429734148749317144620) (lf 3162479)) (node (node (lf 17043571204103) (lf 963864884700430380) (lf 17043571204103) (lf 17043571204103)) (node (lf 57729796874309) (lf 1130537662458789992) (lf 57729796874309) (lf 57729796874309)) (lf 136905641320629) (lf 963869282075697204)) (node (node (lf 1400995) (lf 9298059833138968330294) (lf 1400995) (lf 1400995)) (node (lf 8120967253) (lf 9076545759876487626766) (lf 8120967253) (lf 8120967253)) (lf 2072827) (lf 1144008871808172048)) (node (node (lf 11068532857727317475340) (lf 9372062999808240975958) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7047258181) (lf 15972810808) (lf 7047258181) (lf 7047258181)) (lf 3211559) (lf 94564442800158))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (node (lf 11511308765289750364200) (lf 16845553686) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 69826572574767) (lf 3506557)) (node (node (lf 12013723795) (lf 8855256906177794457646) (lf 12013723795) (lf 12013723795)) (node (lf 1044949476249731208) (lf 639585917635510280) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9150688575524852891828) (lf 16643981379)) (node (node (lf 8412526040113556504708) (lf 136352864600136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1827019) (lf 747678905762365460) (lf 1827019) (lf 1827019)) (lf 140204511772910) (lf 12214255632)) (node (node (lf 11142328850567594819598) (lf 747682759421771784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15369543845) (lf 3359031) (lf 1116991671687872542))) (node (node (node (lf 1122313) (lf 95669054717996) (lf 1122313) (lf 1122313)) (node (lf 8389107765) (lf 1130537658029604902) (lf 8389107765) (lf 8389107765)) (lf 9372026984762366017710) (lf 138546787147792)) (node (node (lf 47830836371475) (lf 954858784957300782) (lf 47830836371475) (lf 47830836371475)) (node (lf 62127843385361) (lf 90169349013516) (lf 62127843385361) (lf 62127843385361)) (lf 140204444672215) (lf 138546787385411)) (node (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (node (lf 16980353237) (lf 747687701855387684) (lf 16980353237) (lf 16980353237)) (lf 3178761) (lf 16912449552)) (node (node (lf 1466419) (lf 698136016963354636) (lf 1466419) (lf 1466419)) (lf 16577781927) (lf 3260741) (lf 16107044894)))) (node (node (node (node (lf 1204357) (lf 1144046255204073502) (lf 1204357) (lf 1204357)) (node (lf 134702322458773) (lf 1130511268139532302) (lf 134702322458773) (lf 134702322458773)) (lf 9150666052579047833768) (lf 3195235)) (node (node (lf 1140957195) (lf 117659287601196) (lf 1140957195) (lf 1140957195)) (node (lf 125358554284229) (lf 1130534361507938372) (lf 125358554284229) (lf 125358554284229)) (lf 2007157) (lf 94564442800163)) (node (node (lf 1279072875734794252) (lf 131953475846196) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12618104422856248672278) (lf 9002686725987477143566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121131113) (lf 1080956277062172688)) (node (node (lf 1400875) (lf 1144030862041153620) (lf 1400875) (lf 1400875)) (node (lf 1990885) (lf 134151559610406) (lf 1990885) (lf 1990885)) (lf 3490077) (lf 900812289282998302))) (node (node (node (lf 4630683653) (lf 810740298346299432) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730988573316399126) (lf 1130533258775068692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 139104396091621) (lf 3482023)) (node (node (lf 11745222795) (lf 1116987273641721900) (lf 11745222795) (lf 11745222795)) (node (lf 57729259970569) (lf 1130534364192292972) (lf 57729259970569) (lf 57729259970569)) (lf 139104933028069) (lf 963870381587324982)) (node (node (lf 88255274378863047984037892) (lf 8855392018564662329398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1549304248956272712) (lf 1044913185855307790) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 2072701) (lf 954858784151683088)) (node (node (lf 15906218155) (lf 1144046255204073568) (lf 15906218155) (lf 15906218155)) (node (lf 7852564549) (lf 127556503011396) (lf 7852564549) (lf 7852564549)) (lf 3375401) (lf 819750793317302302))) (node (node (node (lf 1543626759) (lf 138549740404776) (lf 1543626759) (lf 1543626759)) (node (lf 516139) (lf 1130517866685792292) (lf 516139) (lf 516139)) (lf 140203907735787) (lf 3408255)) (node (node (lf 3556941829) (lf 7822320302841473335342) (lf 3556941829) (lf 3556941829)) (node (lf 1712331) (lf 7674593206973476683784) (lf 1712331) (lf 1712331)) (lf 69827109511255) (lf 963886874261880899)) (node (node (lf 88859811084653856798556166) (lf 9298113886230101524552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2056403) (lf 9932570644) (lf 2056403) (lf 2056403)) (lf 3162371) (lf 1144014369366392848)) (node (node (lf 16040452263) (lf 882790748243132424) (lf 16040452263) (lf 16040452263)) (lf 7047274535) (lf 3211577) (lf 1116992771199516702))) (node (node (node (lf 40134926016521) (lf 8855220876281263800364) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228309039) (lf 107762541953080) (lf 4228309039) (lf 4228309039)) (lf 62129856913489) (lf 548894)) (node (node (lf 12282159251) (lf 963865984212058158) (lf 12282159251) (lf 12282159251)) (node (lf 14430150867) (lf 9395699724) (lf 14430150867) (lf 14430150867)) (lf 136905775308983) (lf 92361661333520)) (node (node (lf 57727112241161) (lf 138552827412566) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510338079) (lf 107763145932836) (lf 6510338079) (lf 6510338079)) (lf 3326217) (lf 1135023662652096528)) (node (node (lf 16308936883) (lf 137998104985612) (lf 16308936883) (lf 16308936883)) (lf 62129453998121) (lf 3244369) (lf 963886874261880862))))) (node (node (node (node (node (lf 155653) (lf 1144030862041055262) (lf 155653) (lf 155653)) (node (lf 31339638579221) (lf 1130533258238197772) (lf 31339638579221) (lf 31339638579221)) (lf 108807751488355205487591464) (lf 3391835)) (node (node (lf 9740205152083120300038) (lf 7822239236948668891180) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8523341855) (lf 138004547862584) (lf 8523341855) (lf 8523341855)) (lf 16175177937) (lf 136347495456798)) (node (node (lf 963870385950048390) (lf 1116988373153349678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5704818709) (lf 7231790287708884205582) (lf 5704818709) (lf 5704818709)) (lf 140204310192311) (lf 116553869934608)) (node (node (lf 10920940888539839889416) (lf 17046683744) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 17114587351) (lf 1044926379994841126) (lf 17114587351) (lf 17114587351)) (lf 3408145) (lf 131948912312336))) (node (node (node (lf 1204363) (lf 94569274638376) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 1130533258372415502) (lf 1499191) (lf 1499191)) (lf 9224444023324234301610) (lf 3228009)) (node (node (lf 94567463469188) (lf 139649520484396) (lf 94567463469188) (lf 94567463469188)) (node (lf 1892553) (lf 1130533262801600592) (lf 1892553) (lf 1892553)) (lf 66528305913909) (lf 11677491246)) (node (node (lf 10551960982613777367054) (lf 963869282746941492) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1108007568553951382) (lf 8560027918612425900046) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905708437736) (lf 819749693805658128)) (node (node (lf 15772000427) (lf 9372062998708729348180) (lf 15772000427) (lf 15772000427)) (node (lf 1990891) (lf 1071971067906097208) (lf 1990891) (lf 1990891)) (lf 3473695) (lf 1116985074618007582))) (node (node (node (lf 13221568645) (lf 9371765736944066543656) (lf 13221568645) (lf 13221568645)) (node (lf 135252212596902) (lf 137998776074262) (lf 135252212596902) (lf 135252212596902)) (lf 1080994218402152620) (lf 3424633)) (node (node (lf 44531361898505) (lf 9372080991117006307372) (lf 44531361898505) (lf 44531361898505)) (node (lf 14027399365) (lf 16846274670) (lf 14027399365) (lf 14027399365)) (lf 136905641074869) (lf 1135017065582231619)) (node (node (lf 125906229469349) (lf 1116992771199860790) (lf 125906229469349) (lf 125906229469349)) (node (lf 12765696389844770111562) (lf 8560226076996030562318) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 139105000128748) (lf 900818886352863248)) (node (node (lf 1433647) (lf 9372081028500401651824) (lf 1433647) (lf 1433647)) (node (lf 15638241477) (lf 129756331606096) (lf 15638241477) (lf 15638241477)) (lf 3391789) (lf 1080959575597105182))) (node (node (node (lf 1122439) (lf 963862685677174824) (lf 1122439) (lf 1122439)) (node (lf 2056371) (lf 1130511269750145062) (lf 2056371) (lf 2056371)) (lf 140203907735727) (lf 94568939094032)) (node (node (lf 12147925125) (lf 117659421818926) (lf 12147925125) (lf 12147925125)) (node (lf 1663119) (lf 107761266884616) (lf 1663119) (lf 1663119)) (lf 69826975162455) (lf 117658683703382)) (node (node (lf 6715398561535624495238) (lf 9372026963314640552008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1810525) (lf 936831191234314262) (lf 1810525) (lf 1810525)) (lf 3260675) (lf 1135017065582231568)) (node (node (lf 16174669993) (lf 1130531058946473992) (lf 16174669993) (lf 16174669993)) (lf 16577798375) (lf 3506491) (lf 1080973869248479262)))) (node (node (node (node (lf 548871) (lf 1144031961552699422) (lf 548871) (lf 548871)) (node (lf 64325255864341) (lf 16845471756) (lf 64325255864341) (lf 64325255864341)) (lf 136904835899593) (lf 3318163)) (node (node (lf 13490266249) (lf 109962706092076) (lf 13490266249) (lf 13490266249)) (node (lf 1613893) (lf 1269816) (lf 1613893) (lf 1613893)) (lf 7986913395) (lf 11274616867)) (node (node (lf 1220745) (lf 9372026949020989390894) (lf 1220745) (lf 1220745)) (node (lf 1098999269653364932) (lf 6051207674188580175886) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372058511608756486326) (lf 139646432690192)) (node (node (lf 15637749927) (lf 139654620758136) (lf 15637749927) (lf 15637749927)) (node (lf 942181) (lf 8560226090190170095654) (lf 942181) (lf 942181)) (lf 3293461) (lf 1135039055815114768))) (node (node (node (lf 872488965) (lf 95668786282536) (lf 872488965) (lf 872488965)) (node (lf 65424767508503) (lf 738675560972320788) (lf 65424767508503) (lf 65424767508503)) (lf 68727060930661) (lf 3195245)) (node (node (lf 11543879812) (lf 9150539918246993887276) (lf 11543879812) (lf 11543879812)) (node (lf 126458200129670) (lf 16846028880) (lf 126458200129670) (lf 126458200129670)) (lf 112434528969722038816768052) (lf 95663954616366)) (node (node (lf 417827) (lf 1135006070466150452) (lf 417827) (lf 417827)) (node (lf 6510272585) (lf 8560036925811680657422) (lf 6510272585) (lf 6510272585)) (lf 16712106216) (lf 1080958476085461008)) (node (node (lf 59926403964941) (lf 1135024762163822678) (lf 59926403964941) (lf 59926403964941)) (node (lf 1876069) (lf 1099005860212703288) (lf 1876069) (lf 1876069)) (lf 3260709) (lf 900814488306286622))) (node (node (node (lf 13221666949) (lf 9150485872852442087464) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136297) (lf 1130534358420930582) (lf 66524279136297) (lf 66524279136297)) (lf 1957999) (lf 3375485)) (node (node (lf 1225023080250851336) (lf 7822239238048180518958) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 14027399305) (lf 16846340214) (lf 14027399305) (lf 14027399305)) (lf 9298276040563618513108) (lf 1335392)) (node (node (lf 8412526040113757855906) (lf 9372080996614564446262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2056413) (lf 9076870019049658892302) (lf 2056413) (lf 2056413)) (lf 14093884496544902529086) (lf 1116991671687872528)) (node (node (lf 11142328850567594852390) (lf 1130481580922486792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15906676901) (lf 3408175) (lf 900818886352863262))) (node (node (node (lf 11208417415) (lf 1134999473396383784) (lf 11208417415) (lf 11208417415)) (node (lf 137450900242586) (lf 1130531060959739942) (lf 137450900242586) (lf 137450900242586)) (lf 17114718439) (lf 116553870237712)) (node (node (lf 954862087049461892) (lf 138550143057966) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1712209) (lf 8559955859918876213260) (lf 1712209) (lf 1712209)) (lf 136905775538391) (lf 131948912312387)) (node (node (lf 8486322024707295297670) (lf 14227865684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8389369941) (lf 8560226081394077073430) (lf 8389369941) (lf 8389369941)) (lf 3449251) (lf 786448)) (node (node (lf 1974445) (lf 1130538755527983112) (lf 1974445) (lf 1974445)) (lf 1958119) (lf 3178821) (lf 14227767326)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433230878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517816152213) (lf 1130494775464869902) (lf 99517816152213) (lf 99517816152213)) (lf 136904835670185) (lf 3490145)) (node (node (lf 11476787339) (lf 9150485875051465343020) (lf 11476787339) (lf 11476787339)) (node (lf 97926681115941660810297348) (lf 1044942876092203076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577880275) (lf 11544059948)) (node (node (lf 156134677839884) (lf 8855337974269622157364) (lf 156134677839884) (lf 156134677839884)) (node (lf 1098999269653250196) (lf 7674521152677973508110) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121147497) (lf 11274616848)) (node (node (lf 128104447385737) (lf 9371909876321398472788) (lf 128104447385737) (lf 128104447385737)) (node (lf 106994141370981130044981282) (lf 9076734924254977064998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773) (lf 1144052852273938448))) (node (node (node (lf 1409392645) (lf 7379508369780556333096) (lf 1409392645) (lf 1409392645)) (node (lf 93694038668630720082395158) (lf 1130517865612050452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 139104396091627) (lf 3211631)) (node (node (lf 25840603766799) (lf 9150548925446248644652) (lf 25840603766799) (lf 25840603766799)) (node (lf 44535120437257) (lf 1130538761970434152) (lf 44535120437257) (lf 44535120437257)) (lf 139104664576213) (lf 1116991674574110772)) (node (node (lf 1466531) (lf 12214599734) (lf 1466531) (lf 1466531)) (node (lf 8120967241) (lf 91268994875406) (lf 8120967241) (lf 8120967241)) (lf 2089211) (lf 819750793317302288)) (node (node (lf 11068532865973856059404) (lf 9372081014206750490710) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7047258149) (lf 16375513144) (lf 7047258149) (lf 7047258149)) (lf 3260711) (lf 1116987273641295902))) (node (node (node (lf 1006706695) (lf 11275075624) (lf 1006706695) (lf 1006706695)) (node (lf 1405189058262908968) (lf 747687708499165220) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 69826438324271) (lf 3539325)) (node (node (lf 7748434236364146507923) (lf 9297978763947629002798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1486246156182241290) (lf 8559928836122088685576) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 9298262528114529304756) (lf 16912769148)) (node (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (node (lf 2056415) (lf 7674593213570546450452) (lf 2056415) (lf 2056415)) (lf 140204511772894) (lf 954863182198259728)) (node (node (lf 11745452199) (lf 1130494775062216712) (lf 11745452199) (lf 11745452199)) (lf 1892455) (lf 3424567) (lf 1135006070465789982))) (node (node (node (lf 22541129293831) (lf 7822203208151649861676) (lf 22541129293831) (lf 22541129293831)) (node (lf 499757) (lf 1130538757541249062) (lf 499757) (lf 499757)) (lf 1974385) (lf 139648916504592)) (node (node (lf 47830836371463) (lf 8855392014166615818286) (lf 47830836371463) (lf 47830836371463)) (node (lf 62128917192721) (lf 747674507715854348) (lf 62128917192721) (lf 62128917192721)) (lf 140204444672183) (lf 1135039055815114819)) (node (node (lf 57727112241189) (lf 14362083414) (lf 57727112241189) (lf 57727112241189)) (node (lf 1826911) (lf 91270471270436) (lf 1826911) (lf 1826911)) (lf 3211529) (lf 17046683664)) (node (node (lf 3691421747) (lf 1130484879725854732) (lf 3691421747) (lf 3691421747)) (lf 1892519) (lf 3293509) (lf 16643981342)))) (node (node (node (node (lf 1335429) (lf 1135043453861691422) (lf 1335429) (lf 1335429)) (node (lf 99517749035156) (lf 936833944174329870) (lf 99517749035156) (lf 99517749035156)) (lf 9150666052578913616040) (lf 3228003)) (node (node (lf 1140957189) (lf 11543511084) (lf 1140957189) (lf 1140957189)) (node (lf 125357748953220) (lf 1130537660042870852) (lf 125357748953220) (lf 125357748953220)) (lf 68727329415253) (lf 94564442988588)) (node (node (lf 1288063580368977934) (lf 136351522422836) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16577650899) (lf 6125057700878335901710) (lf 16577650899) (lf 16577650899)) (lf 66528306077753) (lf 1116985074618007568)) (node (node (lf 3154485291) (lf 9150666041026793046100) (lf 3154485291) (lf 3154485291)) (node (lf 1876131) (lf 135251071254566) (lf 1876131) (lf 1876131)) (lf 3522845) (lf 11274616862))) (node (node (node (lf 4630814725) (lf 7379517376979811090472) (lf 4630814725) (lf 4630814725)) (node (lf 100617327796375) (lf 1130538756333289492) (lf 100617327796375) (lf 100617327796375)) (lf 132507057823917) (lf 3195253)) (node (node (lf 11745222791) (lf 1135001672419639340) (lf 11745222791) (lf 11745222791)) (node (lf 7047094345) (lf 1130537662727225452) (lf 7047094345) (lf 7047094345)) (lf 139104933028053) (lf 100066497658934)) (node (node (lf 88255274414891845003001860) (lf 9150539923744552026166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1549304248956256328) (lf 1107963581578018830) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 14020088513050675216444) (lf 1116988373152940048)) (node (node (lf 11611185293) (lf 1135043453861691488) (lf 11611185293) (lf 11611185293)) (node (lf 7852564517) (lf 134153572876356) (lf 7852564517) (lf 7852564517)) (lf 3457321) (lf 900815587817930782))) (node (node (node (lf 2617368583) (lf 139649252048936) (lf 2617368583) (lf 2617368583)) (node (lf 417835) (lf 1044925283906158628) (lf 417835) (lf 417835)) (lf 16175194347) (lf 3441023)) (node (node (lf 5704687637) (lf 7896107279136445759534) (lf 5704687637) (lf 5704687637)) (node (lf 14027415695) (lf 91268592222216) (lf 14027415695) (lf 14027415695)) (lf 69827109511223) (lf 1080980466318344259)) (node (node (lf 88859811120682653817520134) (lf 8855401035659521736776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728667) (lf 8781587009179482718228) (lf 1728667) (lf 1728667)) (lf 3187075) (lf 13422362640)) (node (node (lf 16040452239) (lf 1130511267736879112) (lf 16040452239) (lf 16040452239)) (lf 7986864231) (lf 3277113) (lf 13422362654))) (node (node (node (lf 9740061023700435124228) (lf 9297942734051098345516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228309023) (lf 138001863180344) (lf 4228309023) (lf 4228309023)) (lf 62129722695761) (lf 116553870237726)) (node (node (lf 14429642899) (lf 8855401021365870575662) (lf 14429642899) (lf 14429642899)) (node (lf 16309215443) (lf 127552744914956) (lf 16309215443) (lf 16309215443)) (lf 140204310421719) (lf 95660598870032)) (node (node (lf 31338833158153) (lf 139652339056726) (lf 31338833158153) (lf 31338833158153)) (node (lf 8523604055) (lf 8781587017975575740452) (lf 8523604055) (lf 8523604055)) (lf 3178765) (lf 1144030862041055248)) (node (node (lf 12282388627) (lf 936833944040112140) (lf 12282388627) (lf 12282388627)) (lf 108807751488355205487820872) (lf 3424599) (lf 116554675683358))))) (node (node (node (node (node (lf 286725) (lf 117654187327518) (lf 286725) (lf 286725)) (node (lf 29140480991253) (lf 1130537656284774412) (lf 29140480991253) (lf 29140480991253)) (lf 108807751488355205353373736) (lf 3440987)) (node (node (lf 9740205152083120300036) (lf 819749696624312364) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 565315) (lf 138004682096696) (lf 565315) (lf 565315)) (lf 16175145169) (lf 138546787147806)) (node (node (lf 1237141) (lf 1135002771931267118) (lf 1237141) (lf 1237141)) (node (lf 7852433429) (lf 7674512145478718750734) (lf 7852433429) (lf 7852433429)) (lf 9372063017957968363734) (lf 131948911771664)) (node (node (lf 10920940896786378424328) (lf 136355548954736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 2089183) (lf 11140530214) (lf 2089183) (lf 2089183)) (lf 3457297) (lf 136347495694352))) (node (node (node (lf 1335435) (lf 774711501327269928) (lf 1335435) (lf 1335435)) (node (lf 31339772796967) (lf 1130538755930636302) (lf 31339772796967) (lf 31339772796967)) (lf 1941613) (lf 3260777)) (node (node (lf 9463480452) (lf 7896161321232462676012) (lf 9463480452) (lf 9463480452)) (node (lf 1892567) (lf 1130534362313244752) (lf 1892567) (lf 1892567)) (lf 68727329300533) (lf 954858784151683107)) (node (node (lf 303139) (lf 9298122882434240004148) (lf 303139) (lf 303139)) (node (lf 6510272597) (lf 747675607227482126) (lf 6510272597) (lf 6510272597)) (lf 16712122612) (lf 900814488306286608)) (node (node (lf 11745452171) (lf 9372081013107238862932) (lf 11745452171) (lf 11745452171)) (node (lf 1925283) (lf 1107999865461932088) (lf 1925283) (lf 1925283)) (lf 3490079) (lf 1134999473395925022))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (node (lf 135252212596886) (lf 1130511268676403222) (lf 135252212596886) (lf 135252212596886)) (lf 1135039063399415980) (lf 3449251)) (node (node (lf 44531361882121) (lf 98967723868206) (lf 44531361882121) (lf 44531361882121)) (node (lf 15638012101) (lf 1130538762775740532) (lf 15638012101) (lf 15638012101)) (lf 139104664461493) (lf 1144024264971190339)) (node (node (lf 99517413499013) (lf 1135007169977778230) (lf 99517413499013) (lf 99517413499013)) (node (lf 1827037) (lf 8781587005880947834894) (lf 1827037) (lf 1827037)) (lf 139105000128732) (lf 12080021520)) (node (node (lf 61026049810447) (lf 698134917183275016) (lf 61026049810447) (lf 61026049810447)) (node (lf 15638241445) (lf 9076870055333542608976) (lf 15638241445) (lf 15638241445)) (lf 3457325) (lf 1135002771930857502))) (node (node (node (lf 10134610055) (lf 9150548923247225389096) (lf 10134610055) (lf 10134610055)) (node (lf 1400987) (lf 936839992360697894) (lf 1400987) (lf 1400987)) (lf 16175194287) (lf 286736)) (node (node (lf 14295408773) (lf 11677728814) (lf 14295408773) (lf 14295408773)) (node (lf 1826959) (lf 114358336749576) (lf 1826959) (lf 1826959)) (lf 69826975031351) (lf 1117010363385823299)) (node (node (lf 8486322024707362447522) (lf 9298276015816687157320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6510321749) (lf 10066788374) (lf 6510321749) (lf 6510321749)) (lf 3285391) (lf 1144024264971190288)) (node (node (lf 1974447) (lf 1130533257969762312) (lf 1974447) (lf 1974447)) (lf 1908967) (lf 3522875) (lf 1117002666804314142)))) (node (node (node (node (lf 155659) (lf 131948912312350) (lf 155659) (lf 155659)) (node (lf 64324987297813) (lf 698140415144149006) (lf 64324987297813) (lf 64324987297813)) (lf 136904835899561) (lf 3375457)) (node (node (lf 900812293645844612) (lf 7822320301741961707564) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11953940565910847266882) (lf 1007672) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7852679251) (lf 11275624488)) (node (node (lf 10067542152) (lf 9372080992216517935150) (lf 10067542152) (lf 10067542152)) (node (lf 990909030104334484) (lf 6124994650483552600078) (lf 990909030104334484) (lf 990909030104334484)) (lf 2039929) (lf 783718697226534928)) (node (node (lf 128104447402121) (lf 139654889193596) (lf 128104447402121) (lf 128104447402121)) (node (lf 827427) (lf 8707800042780114944038) (lf 827427) (lf 827427)) (lf 3162391) (lf 1144046255204073488))) (node (node (node (lf 1409359877) (lf 7822203205952626606120) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 85222083723284) (lf 30239992635415) (lf 30239992635415)) (lf 68727060930605) (lf 3244397)) (node (node (lf 1171471) (lf 9298113870836938735660) (lf 1171471) (lf 1171471)) (node (lf 1646665) (lf 1130533264412213352) (lf 1646665) (lf 1646665)) (lf 139104933028083) (lf 900818892459933748)) (node (node (lf 1351843) (lf 1144013269855109172) (lf 1351843) (lf 1351843)) (node (lf 8120967255) (lf 8707610878401625505806) (lf 8120967255) (lf 8120967255)) (lf 1024123) (lf 1116987273641295888)) (node (node (lf 59926403915789) (lf 1144031961552781398) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315726437) (lf 15570108472) (lf 7315726437) (lf 7315726437)) (lf 3309861) (lf 11543085086))) (node (node (node (lf 13221798021) (lf 9298059825442386935848) (lf 13221798021) (lf 13221798021)) (node (lf 66524279119913) (lf 1130537656955863062) (lf 66524279119913) (lf 66524279119913)) (lf 69826572574827) (lf 3391869)) (node (node (lf 1225023080250834952) (lf 7896026214343152943150) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 15638012041) (lf 76974940848136) (lf 15638012041) (lf 15638012041)) (lf 9298276040563618513076) (lf 786499)) (node (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1810587) (lf 7674521155976508391444) (lf 1810587) (lf 1810587)) (lf 14093884496544902398014) (lf 1135006070465789968)) (node (node (lf 11142328842320922066958) (lf 1130485978969063432) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 16443547845) (lf 3457327) (lf 12080021534))) (node (node (node (lf 1237127) (lf 1144006672785342504) (lf 1237127) (lf 1237127)) (node (lf 4094074925) (lf 1130533259983028262) (lf 4094074925) (lf 4094074925)) (lf 16040911023) (lf 10939531280)) (node (node (lf 1237015) (lf 139649654702126) (lf 1237015) (lf 1237015)) (node (lf 62128917192777) (lf 81373255860236) (lf 62128917192777) (lf 62128917192777)) (lf 136905775538359) (lf 138546787385379)) (node (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (node (lf 761941) (lf 8781587010278994346006) (lf 761941) (lf 761941)) (lf 3514795) (lf 16107044880)) (node (node (lf 1974441) (lf 10402988040) (lf 1974441) (lf 1974441)) (lf 16040911015) (lf 3195205) (lf 14362001438)))) (node (node (node (node (lf 1106053) (lf 1117024657037197342) (lf 1106053) (lf 1106053)) (node (lf 134702322573477) (lf 85221681070094) (lf 134702322573477) (lf 134702322573477)) (lf 9150666052579048063144) (lf 3514795)) (node (node (lf 7453250302387237781643) (lf 9298059827641410191404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11953940565910645915652) (lf 1130531062973005892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577880243) (lf 11543273516)) (node (node (lf 156136825651220) (lf 9150485879449511854132) (lf 156136825651220) (lf 156136825651220)) (node (lf 1761367) (lf 8559964868217642598414) (lf 1761367) (lf 1761367)) (lf 66528440295481) (lf 954855485616750608)) (node (node (lf 15637749897) (lf 1080980466318442580) (lf 15637749897) (lf 15637749897)) (node (lf 1892581) (lf 114360350015526) (lf 1892581) (lf 1892581)) (lf 3440925) (lf 774711497837576222))) (node (node (node (lf 4630618117) (lf 98967321215016) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855654) (lf 1044920335634071572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 132507057873069) (lf 3285391)) (node (node (lf 25840603750411) (lf 9371909854331165917228) (lf 25840603750411) (lf 25840603750411)) (node (lf 7047028805) (lf 15570526312) (lf 7047028805) (lf 7047028805)) (lf 139104664576181) (lf 1135006070465912884)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 1549304248956272724) (lf 882783596854050830) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 2056435) (lf 900815587817930768)) (node (node (lf 11068532865973856010252) (lf 1117024657037197408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7852630117) (lf 16509747256) (lf 7852630117) (lf 7852630117)) (lf 3309863) (lf 1135001672419213342))) (node (node (node (lf 1543577607) (lf 131952670539816) (lf 1543577607) (lf 1543577607)) (node (lf 516157) (lf 90170355810340) (lf 516157) (lf 516157)) (lf 110621361578709332567834670) (lf 3359103)) (node (node (lf 1220629) (lf 9371765740242601426990) (lf 1220629) (lf 1220629)) (node (lf 1925323) (lf 82472499068936) (lf 1925323) (lf 1925323)) (lf 9298276040562678857908) (lf 16912449603)) (node (node (lf 30239724216359) (lf 139651399532616) (lf 30239724216359) (lf 30239724216359)) (node (lf 1826971) (lf 91269397528596) (lf 1826971) (lf 1826971)) (lf 140204511707358) (lf 1116992771199516688)) (node (node (lf 11745452175) (lf 85221278416904) (lf 11745452175) (lf 11745452175)) (lf 7449944167) (lf 3473719) (lf 1144013269854748702))) (node (node (node (lf 40133315338247) (lf 7895990184446622285868) (lf 40133315338247) (lf 40133315338247)) (node (lf 8389107757) (lf 11141341222) (lf 8389107757) (lf 8389107757)) (lf 62129856946281) (lf 100060054863902)) (node (node (lf 47832447049751) (lf 9298113871936450363438) (lf 47832447049751) (lf 47832447049751)) (node (lf 1513271052884049936) (lf 91268860657676) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 136905775440087) (lf 1144046257687216240)) (node (node (lf 31338833174537) (lf 131955757547606) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510338135) (lf 1044925280483213348) (lf 6510338135) (lf 6510338135)) (lf 3260681) (lf 1080980466318344208)) (node (node (lf 12282405043) (lf 1130494775330652172) (lf 12282405043) (lf 12282405043)) (lf 62129454243881) (lf 3342661) (lf 16912449566)))) (node (node (node (node (lf 1138823) (lf 1144050653250650142) (lf 1138823) (lf 1138823)) (node (lf 134152566751396) (lf 1130517865209397262) (lf 134152566751396) (lf 134152566751396)) (lf 7449976939) (lf 3342691)) (node (node (lf 3020038157) (lf 131952938975276) (lf 3020038157) (lf 3020038157)) (node (lf 1026937276696404100) (lf 1130538759554515012) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 68727329415221) (lf 1080958479508570156)) (node (node (lf 1288081172555022350) (lf 139650057355316) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14430134423) (lf 738668407972724750) (lf 14430134423) (lf 14430134423)) (lf 8121032761) (lf 1134999473395925008)) (node (node (lf 90068884478223274941366282) (lf 9298239993616737894484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925351) (lf 1044942872669356088) (lf 1925351) (lf 1925351)) (lf 3359007) (lf 954855485616750622))) (node (node (node (lf 9463472261) (lf 7822239234749645635624) (lf 9463472261) (lf 9463472261)) (node (lf 135801968418983) (lf 16845537300) (lf 135801968418983) (lf 135801968418983)) (lf 139104127590573) (lf 3277173)) (node (node (lf 95667109314694) (lf 1144008871808598060) (lf 95667109314694) (lf 95667109314694)) (node (lf 5436416009) (lf 15838961772) (lf 5436416009) (lf 5436416009)) (lf 139104933028021) (lf 13423108168)) (node (node (lf 88255274414894044026257412) (lf 963870382258569270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 778333) (lf 9529917454) (lf 778333) (lf 778333)) (lf 14020088513050138345532) (lf 1135002771930857488)) (node (node (lf 15906218149) (lf 1144050653250650208) (lf 15906218149) (lf 15906218149)) (node (lf 6778560549) (lf 8781695128555888640080) (lf 6778560549) (lf 6778560549)) (lf 3244331) (lf 11677319198))) (node (node (node (lf 2617434119) (lf 7896161319033439420456) (lf 2617434119) (lf 2617434119)) (node (lf 11585104751533025017898) (lf 16845668388) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 140203907735783) (lf 3506559)) (node (node (lf 10182981059645083369476) (lf 9298059828740921819182) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1958097) (lf 936823494652919816) (lf 1958097) (lf 1958097)) (lf 66528440148023) (lf 1117009263874179139)) (node (node (lf 100617059377319) (lf 9298122893429356281928) (lf 100617059377319) (lf 100617059377319)) (node (lf 2056395) (lf 7674584207470803320854) (lf 2056395) (lf 2056395)) (lf 3195139) (lf 954873077803057168)) (node (node (lf 1071952929991475342) (lf 936833943771676680) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7449927719) (lf 3359035) (lf 954873077803057182))) (node (node (node (lf 9740205138888510980100) (lf 9371729710346070769708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8523341879) (lf 138002668585016) (lf 8523341879) (lf 8523341879)) (lf 1657386792662138960) (lf 117653516083230)) (node (node (lf 12282159239) (lf 9150548926545760272430) (lf 12282159239) (lf 12282159239)) (node (lf 14430134419) (lf 129751768203276) (lf 14430134419) (lf 14430134419)) (lf 140204310421687) (lf 98959536406544)) (node (node (lf 57728185999397) (lf 16107044960) (lf 57728185999397) (lf 57728185999397)) (node (lf 6376054815) (lf 114360215797796) (lf 6376054815) (lf 6376054815)) (lf 3162383) (lf 1080981565829988368)) (node (node (lf 8929043885775664726162) (lf 1130517865075179532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 108807751488355205487820840) (lf 3211609) (lf 1080980466318344222))))) (node (node (node (node (node (lf 155655) (lf 1080981565829988382) (lf 155655) (lf 155655)) (node (lf 31339638464533) (lf 1130538755796418572) (lf 31339638464533) (lf 31339638464533)) (lf 136905372803303) (lf 3490139)) (node (node (lf 13490004103) (lf 8855256905078282829868) (lf 13490004103) (lf 13490004103)) (node (lf 614467) (lf 138005084799032) (lf 614467) (lf 614467)) (lf 1085498367919587536) (lf 774711505823563816)) (node (node (lf 10134659209) (lf 1144009971320225838) (lf 10134659209) (lf 10134659209)) (node (lf 134705007206597) (lf 8781316789903305113614) (lf 134705007206597) (lf 134705007206597)) (lf 9372063017957968363702) (lf 136347495153680)) (node (node (lf 11342766245) (lf 138554572243056) (lf 11342766245) (lf 11342766245)) (node (lf 1585320401457348688) (lf 7674728331454972461094) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195157) (lf 138546787385360))) (node (node (node (lf 729663413244969092) (lf 9150359772062875484200) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 31339772698647) (lf 10403037198) (lf 31339772698647) (lf 31339772698647)) (lf 68727060930667) (lf 3309929)) (node (node (lf 94567463469188) (lf 954857685445673004) (lf 94567463469188) (lf 94567463469188)) (node (lf 1761415) (lf 1130537660848177232) (lf 1761415) (lf 1761415)) (lf 68727329169461) (lf 95663954444323)) (node (node (lf 319523) (lf 1080962874132398132) (lf 319523) (lf 319523)) (node (lf 5839167561) (lf 7231871352502177021966) (lf 5839167561) (lf 5839167561)) (lf 136905708437736) (lf 11543085072)) (node (node (lf 15772016811) (lf 1080981565830070358) (lf 15772016811) (lf 15772016811)) (node (lf 1990819) (lf 13959299128) (lf 1990819) (lf 1990819)) (lf 3522847) (lf 1144006672784883742))) (node (node (node (lf 13221601413) (lf 7822320299542938452008) (lf 13221601413) (lf 13221601413)) (node (lf 135252212498582) (lf 1044920335768289302) (lf 135252212498582) (lf 135252212498582)) (lf 1135037413930598572) (lf 3187075)) (node (node (lf 1224988445433233416) (lf 810743596881182766) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 13490495625) (lf 16846323828) (lf 13490495625) (lf 13490495625)) (lf 139104664330421) (lf 14227767363)) (node (node (lf 125906229502117) (lf 1144014369366736950) (lf 125906229502117) (lf 125906229502117)) (node (lf 1810643) (lf 9076734911060837531662) (lf 1810643) (lf 1810643)) (lf 139105000063196) (lf 954862082686615568)) (node (node (lf 61026049777679) (lf 1130480481410842632) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443613413) (lf 134154378182736) (lf 16443613413) (lf 16443613413)) (lf 3506477) (lf 1144009971319816222))) (node (node (node (lf 11208351879) (lf 1080956277062631464) (lf 11208351879) (lf 11208351879)) (node (lf 2056363) (lf 1130517866820010022) (lf 2056363) (lf 2056363)) (lf 17114718443) (lf 1335312)) (node (node (lf 14295670933) (lf 131953073193006) (lf 14295670933) (lf 14295670933)) (node (lf 1958031) (lf 127552476479496) (lf 1958031) (lf 1958031)) (lf 113038991888536552793096246) (lf 1135024762163740739)) (node (node (lf 8486285992611741450374) (lf 9372081006510169096264) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8389402717) (lf 7674728322658879438870) (lf 8389402717) (lf 8389402717)) (lf 3293443) (lf 14227767312)) (node (node (lf 1417385) (lf 1130534357481406472) (lf 1417385) (lf 1417385)) (lf 15638257831) (lf 3350935) (lf 1135017065582231582)))) (node (node (node (node (lf 548875) (lf 136347495694366) (lf 548875) (lf 548875)) (node (lf 93091568025198314593337380) (lf 1130485979371716622) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 136905372803273) (lf 3408225)) (node (node (lf 1006739467) (lf 7896107278036934131756) (lf 1006739467) (lf 1006739467)) (node (lf 11953868501719538221060) (lf 2056248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16577896691) (lf 92369916264488)) (node (node (lf 1269907) (lf 819754094670823476) (lf 1269907) (lf 1269907)) (node (lf 1098999269653364884) (lf 675618013189423118) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528440393833) (lf 819747494782369808)) (node (node (lf 11342749833) (lf 8855401042256591503444) (lf 11342749833) (lf 11342749833)) (node (lf 942183) (lf 8781587019075087368230) (lf 942183) (lf 942183)) (lf 3227927) (lf 1135043453861691408))) (node (node (node (lf 2483101701) (lf 783718700582027304) (lf 2483101701) (lf 2483101701)) (node (lf 65424633258007) (lf 137998641856532) (lf 65424633258007) (lf 65424633258007)) (lf 13429788193594314408036) (lf 3309933)) (node (node (lf 17043571204107) (lf 9371900847131911159852) (lf 17043571204107) (lf 17043571204107)) (node (lf 5436416069) (lf 1130534363923857512) (lf 5436416069) (lf 5436416069)) (lf 136905641320661) (lf 12080144436)) (node (node (lf 1368227) (lf 9372080995515052818484) (lf 1368227) (lf 1368227)) (node (lf 6510256201) (lf 8781397854696597929998) (lf 6510256201) (lf 6510256201)) (lf 1040507) (lf 1135001672419213328)) (node (node (lf 11068316684945203691532) (lf 9150666042126304673878) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7852597349) (lf 15838576696) (lf 7852597349) (lf 7852597349)) (lf 3162407) (lf 954857684640038942))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1405154423445291048) (lf 1130538756467507222) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 69826572574823) (lf 3416479)) (node (node (lf 1543675923) (lf 819750796135940142) (lf 1543675923) (lf 1543675923)) (node (lf 114912455598217) (lf 6051171642093026263048) (lf 114912455598217) (lf 114912455598217)) (lf 9298276040563618382004) (lf 16107044899)) (node (node (lf 8412526037914533249156) (lf 131954818023496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1827027) (lf 738671706507608084) (lf 1827027) (lf 1827027)) (lf 14093884496544365527102) (lf 1144013269854748688)) (node (node (lf 11142328850567594852366) (lf 738675560167014408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16443547813) (lf 3424565) (lf 98962489376798))) (node (node (node (lf 1368199) (lf 6715398563727063498796) (lf 1368199) (lf 1368199)) (node (lf 499765) (lf 1130534359494672422) (lf 499765) (lf 499765)) (lf 17114718383) (lf 131952334995472)) (node (node (lf 30238650327059) (lf 7896161322331974303790) (lf 30238650327059) (lf 30238650327059)) (node (lf 53331750363153) (lf 82472767504396) (lf 53331750363153) (lf 53331750363153)) (lf 140204444672231) (lf 138549404860512)) (node (node (lf 31338833174565) (lf 136353669906516) (lf 31338833174565) (lf 31338833174565)) (node (lf 1024093) (lf 9002947939163911618582) (lf 1024093) (lf 1024093)) (lf 3383707) (lf 16643981328)) (node (node (lf 131953073684648) (lf 16845438984) (lf 131953073684648) (lf 131953073684648)) (lf 2023655) (lf 3227973) (lf 786462)))) (node (node (node (node (lf 1138821) (lf 1135039055815114782) (lf 1138821) (lf 1138821)) (node (lf 134702322573461) (lf 882790748645785614) (lf 134702322573461) (lf 134702322573461)) (lf 8855486620552901755048) (lf 3162467)) (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (node (lf 117111478853765) (lf 1130533261996294212) (lf 117111478853765) (lf 117111478853765)) (lf 9224480056519836713138) (lf 954857684640038947)) (node (node (lf 156136825651212) (lf 12080382004) (lf 156136825651212) (lf 156136825651212)) (node (lf 7986667543) (lf 8781325797102559870990) (lf 7986667543) (lf 7986667543)) (lf 8121147449) (lf 963862685005709328)) (node (node (lf 1044928033423917192) (lf 1135023662652194900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925349) (lf 127554489745446) (lf 1925349) (lf 1925349)) (lf 3473693) (lf 783718697226534942))) (node (node (node (lf 2483200005) (lf 7822230227550390878248) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855638) (lf 1130531059751780372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 139104127639725) (lf 3375473)) (node (node (lf 9961448974183116652550) (lf 1080958476085887020) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4899512329) (lf 16846225512) (lf 4899512329) (lf 4899512329)) (lf 134706483601589) (lf 900819991971561526)) (node (node (lf 29140078370853) (lf 954863183003811894) (lf 29140078370853) (lf 29140078370853)) (node (lf 1549304248285167688) (lf 936826793187803150) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 2056427) (lf 11677319184)) (node (node (lf 11611234469) (lf 1135039055815114848) (lf 11611234469) (lf 11611234469)) (node (lf 7315693637) (lf 114362363281476) (lf 7315693637) (lf 7315693637)) (lf 3326247) (lf 1144008871808172062))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (node (lf 499755) (lf 882795697320525860) (lf 499755) (lf 499755)) (lf 13503521126143666995246) (lf 3383707)) (node (node (lf 3556941843) (lf 109962840309806) (lf 3556941843) (lf 3556941843)) (node (lf 1663115) (lf 90169080578056) (lf 1663115) (lf 1663115)) (lf 2023543) (lf 17046683715)) (node (node (lf 30239321546759) (lf 8855392028460266979400) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728715) (lf 1044916484390191124) (lf 1728715) (lf 1728715)) (lf 1148555360443678942) (lf 1135007169977434128)) (node (node (lf 11745419407) (lf 137997836550152) (lf 11745419407) (lf 11745419407)) (lf 7986815079) (lf 3178809) (lf 100062001020958))) (node (node (node (lf 22541129293829) (lf 783720899605282860) (lf 22541129293829) (lf 22541129293829)) (node (lf 1024061) (lf 16845684774) (lf 1024061) (lf 1024061)) (lf 62129856946257) (lf 1335326)) (node (node (lf 10256777044238822162438) (lf 9371900848231422787630) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16107839688) (lf 1044912086343680012) (lf 16107839688) (lf 16107839688)) (lf 136905775440055) (lf 1135043453861691459)) (node (node (lf 57728185999399) (lf 136353804124246) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523620447) (lf 11006312484) (lf 8523620447) (lf 8523620447)) (lf 3293449) (lf 1117009263874179088)) (node (node (lf 12148170899) (lf 85221546852364) (lf 12148170899) (lf 12148170899)) (lf 66528037642281) (lf 3162443) (lf 17046683678)))) (node (node (node (node (lf 1204359) (lf 1144052852273938462) (lf 1204359) (lf 1204359)) (node (lf 134152566751380) (lf 1044920335231418382) (lf 134152566751380) (lf 134152566751380)) (lf 16040960235) (lf 3178857)) (node (node (lf 3020005381) (lf 136350985551916) (lf 3020005381) (lf 3020005381)) (node (lf 125358554259588) (lf 16845930564) (lf 125358554259588) (lf 125358554259588)) (lf 68727597867093) (lf 819750794189783086)) (node (node (lf 1288081174635470870) (lf 8855392017465150701620) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 16577716439) (lf 7231862345302922264590) (lf 16577716439) (lf 16577716439)) (lf 13872496543863466164280) (lf 1144006672784883728)) (node (node (lf 11745468587) (lf 9372026969911710318676) (lf 11745468587) (lf 11745468587)) (node (lf 1990887) (lf 13153894456) (lf 1990887) (lf 1990887)) (lf 3408159) (lf 92365419511838))) (node (node (node (lf 10000343173) (lf 819747497601056808) (lf 10000343173) (lf 10000343173)) (node (lf 135801968320663) (lf 1130494776001740822) (lf 135801968320663) (lf 135801968320663)) (lf 1135039063399416036) (lf 3252619)) (node (node (lf 9346855575561) (lf 9150666019036560490540) (lf 9346855575561) (lf 9346855575561)) (node (lf 57729796874249) (lf 16846258284) (lf 57729796874249) (lf 57729796874249)) (lf 136905641205973) (lf 954873077803057219)) (node (node (lf 99517413531813) (lf 9298122883533751631926) (lf 99517413531813) (lf 99517413531813)) (node (lf 1007709) (lf 8560172033800502018062) (lf 1007709) (lf 1007709)) (lf 114852565098911132447113276) (lf 1144009971319816208)) (node (node (lf 130303739076749) (lf 1144052852273938528) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906709733) (lf 9076843033735778336848) (lf 15906709733) (lf 15906709733)) (lf 3326251) (lf 963865983540641822))) (node (node (node (lf 9597689991) (lf 8855392010868080934952) (lf 9597689991) (lf 9597689991)) (node (lf 1466539) (lf 91269867438118) (lf 1466539) (lf 1466539)) (lf 16175194343) (lf 3539327)) (node (node (lf 12147925139) (lf 9371846805035894243374) (lf 12147925139) (lf 12147925139)) (node (lf 1712271) (lf 1044909887320424456) (lf 1712271) (lf 1712271)) (lf 69826975260759) (lf 1135023662652096579)) (node (node (lf 100617059360903) (lf 1135017065582428232) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663131) (lf 7674593214670058078230) (lf 1663131) (lf 1663131)) (lf 3219847) (lf 1080973869248479248)) (node (node (lf 1433773) (lf 1130517864806744072) (lf 1433773) (lf 1433773)) (lf 7986798631) (lf 3391803) (lf 963880277192015902))) (node (node (node (lf 79791760605864921497911300) (lf 98967589650476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243487) (lf 127553751547960) (lf 4228243487) (lf 4228243487)) (lf 132507192107241) (lf 10939531294)) (node (node (lf 14429642887) (lf 9298122879135705120814) (lf 14429642887) (lf 14429642887)) (node (lf 1744981) (lf 134149814779916) (lf 1744981) (lf 1744981)) (lf 140204310323415) (lf 109955994861584)) (node (node (lf 57727112224777) (lf 16643981408) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523603999) (lf 127554355527716) (lf 8523603999) (lf 8523603999)) (lf 3244303) (lf 1117010363385823248)) (node (node (lf 1482805) (lf 1044920335097200652) (lf 1482805) (lf 1482805)) (lf 108807456308923179341512744) (lf 3277145) (lf 1117009263874179102))))))
set_option maxRecDepth 524288 in
private def p18904 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154029805103ae025428681db02ba039424282c90831076e1f9812f02d2062c072cb150a3a2c3a04ac1d703b605740ea805300aa283450781d307e604bc0398075012e01c402882d9012a04340fd855b004e2c5402580e5090a0b245888847082e0c041e08b188ab70754029805503ae283404b81d3012a283c097807300ea01440fd802700962fb458841fb83f6304a0edc3f3025e0754039807500aa014c02881db02d2062c5f68b148a4f15bc08e430787ce05a211dc12f07ce062c0b341d58476031402b8b950476015c029805105be2c940ea85170a3a2cc45958321142d075611d805300ae0b7c5928105160201cc03a8051060e0b745978a171656156c0ea8c1516362c9c09682c3009a0f44155884b053e053c1f784c30a4d285e164861787ca0aaa2adc05300ae0b745978b2500e22cac0cb8c15164e115616184e0860f08ec029805705be0414580807300ea01c418a8bf3060e2c9a18ec1f5048508ee22a823b047e0c741f9812f018a01cc03a805300a2002400081050ab62cdc5a38b050a2e285c0b3818b030e2d0c30b8b20942f014c50e8a1b0476304a2adc3f3025e0144004800103ae0b9c0b380bd0316061c0888093142e156c5e28b7b16b62e8c5de861787ae185a50bca171742144c5d24a178a3a145c5df455b8ab629f4135455b84d628cc52c81d51541155e60e85d888ab0c741f9812f018a01cc03a805300a2300c0b481d703b2062c0c38b37168a2d0c590810503aa2c1218ec3f3025e01cc03a805300a20b7c18e84551806059c0c5818700a2041408082ab05ba0b0c5a08b35167e2c7c0ea8b0288ab0c740298051184608ec16f83f302020aac1618a19142e304a18ec2df07e604bc028845505560b6416e82c90ab6300c0b3823f030e0a2c0398075012e014c0388051020a03e42ab804f063a009c0888095034230422adc3f300a2115415582c905ba0b7c611823b047e01cc03a8053001600040828557063a156c1d88bed07ae100458386210606157c2f682928ab7287c5108c128aaf2d2459d8b4b182a2c2222ac09700a211540808c0288ab0a840808c18863b145c2898b3885cb14cc2ab42e38c6a176a003c0c5180e001c111805500ae014c02882e316be302460142e38446015402b8053161a076e02a805300a204bc1f98c0302d2303416181e305ed0756103800900020f5428e83b30ab5001e6038223018a01cc03a805700a601c402881d51806076c5c38a651652299c05e82e305ca041400b802316a62e04081831506420c741508b9306c2145c003829d079a0f0c1e88527032e212a0edc22318060b7c59382c3164a0c1c15583ef07ca2cc428b84e103b50c1e59282c306422cc428b82f709c212140edc197183d07566128c070446031402b805300a22cb45328b2914ce07540ed810301a209aa0edc057018a014c6128c07165a2ca403a807303862e1c0828b531702076c5c782e505c6299c532831506420c741508b9306c2145c0038307171a11545c583c305310c1e1e48298800f0bfc183800704162e42596c1c300e601d402b805300a20b7c5938b2505860b745978c2705560fbc1f28b311656145c22a8b2d09060bda613c2c3164a0c84598851705ee078c2428c1f8a52212a003c0070002307a318c6470c6130961118c2380a204bc1f981e102d1308615082f6982314a45e546178766081c2adc4010276307431044e187a2013414d445587b6002c00483ad08ea1074200861f0ab6185c318839309c211522f9c60b0be5301e6038223018a015402b8051182230846018b5e98430414062807500ae014c0288c0316522d4c5c080bd0046040c18a832117e6145c5c94c118446301c608805500ae014c0288c03161b0b7c5864c11820a30425f9c30317e5307e06e8587066d307632485a8982301cc03a805700a6014460182df05ba2c045928b2f06063044595848505920bda60dc48f0a113066082828b00e601d402b805300e2014416c82df05ba30645928b01165e0c0c6088b2b090a0bda60cc12f03a60fcc0b482ab030e03ec0278027182f044404a4c1586063042609c1d304d53046005800107620f5428e840117ce0a4a2ffc6350bfd302658981d716bd301e60480c500e602740298055180d302e1b7836911751676605859c980f077c60381e1104a046c1b483790adf16742b78c0f8c1a0e1a606c1d71621125624a83a89817195c3064c0980e6027413d82790f7a09ec6034bf797ee0e1a603c1df03c21e52602c533070a11bc2aa4c03825e0fcc0b54bed87aa2fa22c4c6350b1118b631f862c8b0f2fb42c34c018a62151a5ffc6490bd92ff61f9816897f718b431f85ee97f3164c30745c38c9e170a5fbc64d0c1d2fd62f9860b0b592fce0058001051e2fc619b8bef8bda2fb632485fc97d7173c32285948aa314cc2a84be9801600041d8829108022f9e2f686490c41106e25082710a75106620c839508352f962b6865097c70fa42834bdd84e62f725f0c131026609aa5ecc52d17b1164e327859297bf10b40d94bdd86de10b429e4bdb86de04525ecc36f0a752f5e1e6829c97ab191c2d74bd38ab6185c1c945cd8c7217322e4c6570b910c3e17c830e8c9b193c3264bd18cae16725e7c65d0b4b18542d246558cae19522b6c56d0b31032604e811701922f362c9864f0b052f2e44f809d0edd) (ReplayFast.packedGroup 6 0x2dbe1e8814e96db121420b4b6787a205325afc1bb02991e1603182cd0119029e04881bb014d1dfe3bf8785064a1dda31cc6390c9d0a3e047828e96bb171412e4b4583ea086a595c3f102cd2c260d383a889cf0c5c273447f8a3a0fea1f0c3e1077e11fc20a4b05875a11ec1fd4b0180ba2c022f0c5e10b21178e1d885e28fb30eb423d83fe8fa32fbc14647c9876214740ad428f816e2d7c1474657875e146c200464f806a157a202c405016d191e0c68b6e8c8b0f8c2908b44880b15fc2b044038312018430e4389880a0e24201464180c22db2184c30917ad185628a86148c2f018c30b463f8c7e092c12487d08c7f1f6412687c88c732f9c31ac3b107fd18760ec83ed02cd004e2c480128c370fcc15542d986d20b6230ac3d91611032613980c885230a14148461387b22d720cfc057033d182e0bb8b048c1309d45ef438d80ba0e32303c3bf165502ae29880aa8a7f14b429f413d824a04f209dc12502750a36142828c851f0a141474295850a0a520acc12702b1152e297854a8a9b14bc2a646038a5a2f7220dc52d083514ee296853a8a7b14b429e454f8a5e153a2f4c2b516cd169e2f485a68b3717a42cd45df8c2a177a2f3c6150c25158e2f385628af3179c2bc45678c16159a2ddc6390b75161631c85848b9f19142e745bf8c9e16fa2dec64f0b79178632b85e08ba3195c2e846018c6a19020cec63f033917e631f85f885a7191c16945598c8e15621c9c61d072517de30d8392868718241a145e18c020d0a2efc607068516fe301834285a717dc169425d8bc209722dec5df04b906762de819c8ac716fc0ce40138ac6004a2b0c561002515662ac80128acf159c0094a65825a299201bc17d006d034e08780d2892f14d424b45538a66154a2aac5330aa9059e097816682cb04bc0b24151825a05420a7c12d029d052e096814a829b04b40a64163825e058a211c5370845151629885448a8714c42a141fd826607f20a4c12d029115262988548971709dc5ec446f870a11ba30cc3ef0c312e1e0378c029703097c1214b5f8afa17aa5adc2b516bd056e1ec812716b6056a5bdc21704d52dbe030808c96db06240464b6b88ea0fea588c2b516212d9e01c8b108bc70f5c5ad8b0a8b33166412e86150bc52c060bb8b00852300d4148449389260ffa5b1c3e9083e0ea25afc0390aba2f9c5884b5d82ee14540428b5b892610025a9c1c3016d2c4614283b116210a4e14282929683049c0ad4b01824e0f645a04649805a0202302c0b9004d08fe097823f160117ee1a185fb0c8a1812237c46f05c917b62f680808c3301b419082aa88af115c1c986330c92186203ac37700e908ee037823a8c5719243154b4d8786010c14d419f82ea08a40cf80848afb191c2be45dd8cae177412e4b4b819e2d26181803901b92d1e1828336968b123c2824b43877e107c23f8442862704bc580424789f2091a183c12f060d0c46188834706251636323858c871b0e341c48b41844e056a023c04705352cfe0e18456810b049c0424b3b883a10c259bc0cf01ed08ee0eb823a966b0e840134b3180ae0202597c3c3058a0a6a596c4e907512cae0c58481082908f611e826a9653192430c839282d304bc0b44b278bda01f2001c00301ed28360938057010b0f7c5064083810600040424b21850a00c41494b1f8b26167a321c1a704d517b632185ec963700c458b4629809604322dbc6290b6d2c161ec82270a3a2c142498b19875a100258bc28507720c041494b1585f20c8a589c48f079a0ea2588c30305252c3e02a80f700060202586c03101012c2e1188b048c53179c31483fc8aef182c2bb4037824a00da1ccc4cb03f20e62582c12716092c26093822902ee056c24984028aff18fc2bf4b07874e0e7c0eb806702cd2c161ec805d02b503a60a080e904412c0e5e7811e960301bc5fe44d586960d142a944cf89e61542224c12d008a05221ccc4d50732133a222c449072e11122e2c6390b8929961e8815094b3024405e4a1d8122029a50cc48f09a116be12e85af0c9505ae09783f102d5197e32f85e584ba17a42f245d38c8a174a50bc111014918ee324863a941f04c40d08026941b08a40ad45ab8b5618f631a863c909707d4135483b825e0fb41d445a98b52190e324857289272f5430f4361875214d424983608bb70f8420a45af8cae17722c5c12517ea04f22b5c56b0c8515a614282908acb08a441d4139824a04e22afc28507620ac41484037840e0ecc01b813a8abb0ec415a8400833f09442d786470bad024e0cf8093017902ae2638544815302a400b80aa8ab714cc1c185030aa5151e29984e90aa50d3e20f825285b30c1408a429f8a6e0e14233855484a714c42a28547091e0f1c1d441fb8026157c2ae41d58a6613a42a9834f092d01d61c3854f00131954306400783aa0314039807500aa015c0298051000e2c4c5af8c09025e0fcc11d816716d6061c5ae8b630a3a00241738b6c81cb15a42c5400996d60f541d98b63001200045f6840116ce18842af85a90276081c1048b4d16de02560258309079a0a7a003c1d500aa015c0298b0d000e075402a805305be0b7458b400783aa01540298051012a08ec00382df01c9001e028812f07e602540b3818704760754003807300ea015402982df162a2c2c58783d50766100431281db8aca176c129409583aa)) (q (ReplayFast.packedGroup 6 0x116e22d845f07510dae24c84c30a7e0dac4cc4a9387020ba228fc27d0a3d29e602680a280eb14bc03a49dd87b22772534c05718a518e6158863889770ad425d457185023032249c3d50ae10ebe1d7849294cb05dc5ee4139807604e201cc03917190676094819c85a70a1c1694a2d86fe28b21bdc27d06f5278613b89e089df0e14277413d831604f252fc36b184d296e15b8b1a8c0f0f9c3034a55809a2d9a529c19317e9186e037861a948f01345324a418aaa2d8c2a94a3585062f4432a837f145a047c26b80ed064528b6141854c945709dc1b785930c9a045460c8b8a89cb0574120437b86f6139250fc36d188d28561bf8bd10caa047c115854c819704845f880ca8027023c019801293ff00242a649f7897a150a4f0c36f022d13be23584ef05c9276608b859b0ca614f24eac467075127462b781208f9301a452c457d89de2cb2112c225039115ee020818f186d15c61d68b6a8a1f0b345a644bb82ee1f22130c26107521054258821e89270f5c2878400888b124c0ac43e1844e056a1cec4bb0a890b0e032810285270ec42b441bf97ee14f2087c045021d052e55e81bf0586052c07289ce82970b0c0b68c3700920a4c1df81bd0902052c1afc39d0885052e1df81bd0296120420a84bd08890b0e0b6835f06aa0b0c09e857107ce18740ec806b07c205922b8c2c905d10a4e072816d04c2273c10f81bd17f906fe55e80e50ae20a4c0df89d88527275414989e08ae303941de816d186e06f40248045005201342bd8483177e27b407283bd02da285402989d113fe2a4c15b808f017e01f42b8857d16a627124e8c0530582060451689f714f217a405f8b268af70ef40b680150c3a15ea1dec3bd13c227440bb89d4942b287c0c08a14939f28ac4e789d102de27522bdc35506be286c17443bd877a15ea515ca2b02f605d45294a2b94be05c452a49d994fe05fc52a41bf830206fa2bdca7f02f2297a1dec18102ea29a2149c17d0302273a0dfc9e102f6296a09ec48107ce3162087c3cb037e0532072c10902160394166816d021e018c046410f82da02245d040e5821e0104072813d14fe296c0b78a68827b04f40be817714a504f652a817314bd039601e8041008600a40b680e5027a29045168015008629e40148b110bd616342bd831318ca075c1118315142a016459b413d802a0104038816d02fa28ac4ec83b10a3a0ad4149831518c90396130821b148e28d453f8a5b13fe033c1038a93077a28d41a6835b061a2d2418180e50e8e16b404e813c821f05b4087811118d229fc6318a5b02de319c5344c6982da043c0888c6318d205f40b98c6714bd31a6087811114aa05dc5298c67825e01840134c6588060d7c1aa857b0c36075c16582e898c7010461b4c6189020efc2214ba189020efc5d04c5f821e04441d28026986f06f461b4c5d878a12140c8841698b700f404642c38222019c1614a1b83ae27124fdc1d9138927c61bf812093bb0eb40bc83fe93930dbc13b853c938b01bc2bd483b9076271405f80c113b927164e280c313f520ee4e489f1018a286a009c01301b90f8620f8261077e0f8441d84ed048931661df8416859f0f2402182cf0535158e1bf856298af18640864c4b8092312a003c02b000d31560bd808098a705d40404b35821e044459a4a57857215a24ecc9d9009a010c4e749d993b2010452b40ab86e202aa3b0c32f06621d82628c77506621e22627c3c9078e0c2a626c3770a5e0da42df4c4b8432310a624c43908660ea2604c4b5098a0ea25fcc369188d0d5e13e8c0886a30da46238bf9070d06d61ab8351064506c60da82570361311e139809d022d311615982b115cd2ee65db8ae3057e2ee21ccc3990435310e1e78150988313c41c1855288df13c4237446388c6155260bc4d70485140e2818c16987f0fc40b24c3d80ce058a61dc6190c36090a61cc4510b9d305e08082448b9f0a0c1bf854e841f173c10742d785ae305a61bc3cb0299306606a8c18986b0e142aa4c338796052a618c52f0a5a259a617c4510a9530b60a583cf07961522604c377181110ee25e854482bf057c1204435887610d41d44c2386f6308a615c49917152ea61fb8ba89853194c24f4ba9844605541258b830ad62ea2613c271094e14ea606c4510a9d13760fa821e846f0dfc606412384f60df407a84dd024608dc612c5d30b4115ae1f681648a3f136c2a6856b0a3d308e26c854c983f0a941d44c198932087a60ac155046917560e885cd0ba909760f9815504ba17340e5465b85020a0c3dd4563850615345e781208727158c1c9449f893e2e2a2b5c56b0cb530462ef865c89cb13942a64c0d84fa302626d854c980f0f3c0a54c0381da135c1224bfd878a052a5f8c5850b450a4e181803917e20a4a5fac3c517e701040a64617859a185a2abcbbd0412155a5f7c84b09a1001e003808097db172c0e74bdf8b9a09722f6c0310bda2c5a5eec3d90a3a15725ecc04502992f5e24881fc978b01241e78219029d2efe0eb81ee800f001c04142c383ae02f2053c045014d011e16180468613012c1844bbd84120eec09d4ba5840e20ca5d1c0e7043d2e861f284168aaf155c128457b87e6059a050c5590af602825c9c05d044e2d025c8c3cf029d0c3e0fa824481f7039c18740d381f6034a5c7c3c502992e36181829282730ef409c8bf50525) (ReplayFast.packedGroup 6 0x1542161c38505850df60aa8b8504962d7c599838505ce1552170c2e11202241c48187c10506136c1bf824b07ee31ec5da8bad03f20c9e1f1850685c3338c13c8b85049626d44078ccf13790b6e13b8bdb0b3630a2161c27b0236168c2d085cd0ba60744638844b195d08e60f3885283ab3374467415783d6079c130886302ae075462082e11882075416d82c31882075413c8239064e02cc07a86e304ee0e14277855518f2112c1be43279882075433f8805070a13bc2a9839718f22d3407387e1064e1fea1bec1d101aa31aa11cc279047202cc08d85a30b4217342e981d118e20cd622584d70aa108e613c81d50cfe0e14277855309ae08e2170c6a9119e23e43e0827b01ea0df413b8ce5023d0b6e62081d502aa0b0e35d87d7127a2d2413b8ce4845b27845e680c682af0b0c18a81ff05b60cd435386ab119e241c3e0828304ee055c5b08b85045628545cd859109da0b820abc2770506055c2118231044e08b40778563046a164432589e117162f6c182801288470dfc1418b65023e08a42d2865d14590cd666e8ce316c229dc5c28a7504562e6c170810b19ae3222170ca7514ee14340ff8b5518fe033c0dd81b715ea09ac019821517320c1406e858706690b6e16180ed0212041463c82db19c6241c3e0828306fe047c2cf85a50c9a19746158c9b14590b6e53b8a7515b632245f081bb036e06f457a826b017e03140fc821516662e5429282e105b613d421142c38586338466e8ce316c22e1453a822b1736339c644864504260432673ca7514ee042c63f81b704d607e410a850b07c614aa161c109058528465098a1104d50b0e6708ce315b629dc6448a75037606dc57a826b017e07dc1618b3290c709840f381eb0d1e09dc66c81d51882218c672c59f0b262f6c06a8c7909df0e1427789d50aa9338e0aa8cdc99c3233c47c89070f82337e1be828306f603d45814cdd92821f5c4a38cdb84fe333a66cc82f10ce20fc3cf886d04f2333a322ccd904d606dc10e8c890c8a05dc0ba8ae699b327bc0ba8a7699af06dc66ac21304d508e613b8c79190a03540f88bdb047217442c84cd1891e2902652c0d5021932265c28adb02f62dca63fcb8516e608840be8521172d31ee2a68a2b0cb1317e0fa84f30485305622585548bab02cc5b1845118fe168a091c0b304f6048c4dd85d50b4617340e88ab5889630d22eac0b3169204844d583731911048e13d824b024626ac1c185530aaa135c22585d51829098666881f51022079c0ef81eb120a26dc13f8ccf137e098427984cf048a090c035861c84c309844dd4a0f84d631ec0718a0e84c320440ef890504fe07ac4db8ccf137e32940598cd103ea079c2ad89ab1692168c2e6826102a607440e4844b033215541aa826a84c321ac4db83f703ea1bbc12182410a02041407c80fd043631ec0a38145156a317c1304cd380ca024a668c811128a09ec0f381df03d624144db8ccf137e204448280b3193e25144358cad049626ec668856b8ad630fc2a84cd19022241405986ef16660e142a9855505c2119c5ca8b4d05e2257a667c45116c62f3c2e74ccd86022e7a650cb631021327e650894490d321a464f883e999717142d14cc9830e077265fc7b116c621da11ac5d10caa28b465f8234998f311c44d4cc58f62287c3fd4cc38b260452660cb1f16c530be26d8c2e997f1f040aa879e997b0e0430d4cbb8986316265cc4c3196f039c1104997943e265a65acb430a55135627984d50a8932ce2608143044132c606a80e7022a0db44cb42a98552009a5d0c8b106fa2e825eec21b04d604d40cc81ae834f069c5ee4caf89ae0b92656cb3d187a2e12655cbd101660d065df8341024126a6481880f169226a2431c863105d32a626b8234994f0354073811502260db404e88a6932b22dc50f8994926f23c40aa8936994b14cc29889be88c3118461a4ca3980a26fa650c86b02aa241264fc2370f3d327641780b30f3d326e26b8524993332543d84c9789ee26e264ac4f71019324e209852a992313dc4a04c8399062212647c31303b932365818a2c980728b4601811e991706bc09a8220991313c42a94c87907e28543cf4c27984e24020d1c537034609aa642c147098208725dfcbd10b922efc2ee4c83917208dc3d84b6386fe2d8a640c4f3181931fe2e681d098a7314c4804c7d8216088263dc26b043605145074c79828e13041104c77957a1ec263acabd10ed31ce55e888490c71e7c5a488628c0b09fc09040bb81761812638c1c904b608e25a6cb4d0af92d26059827f169131be5f28b8a98db17142cb4c6b8b96164c5ed4c699456167a633c06b02cd3196265821e97f72fec2184c6389e614a262cc22114aa0c42211c4230751314e059880c986f2af445b4c2789ee21da60cc1f5145530361c2855297ef26d427b88b8974322144588ba10f612fd612f82651611125e0fc849697e3087410f8049029907560fc84b103a92d362608b4c97bb0b542114bbf839208b408d4b538a022d4a5d0c0f5023d2e3612f81f703ba01a40134b0997c22c241354b6b808a2e3a5b3c1f904d52d8e059812096bf240c059880e96a713f41d44b4d8a561494205857c96930df40904b37808a2d7a596c0f506fa047a593c0e706212c4645e8abd86de311a27bc60306de2f94623449b89362ca2276c0d517b5117e27684f70751))) (q (q (ReplayFast.packedGroup 6 0xc1c648827501f209ec0fd89ed162221b44dc85910b2e166c21685d10b8a194c30481b106d6096c0bd8171195214920fdc0f909ee0dfc13e850d0dd21bac4338c3700e601dc03c859117a227c4077c11f015e03bc07a81fb0bfa0ce2183c0f90f6222144128079174222420c1c0c9180a060c06481e103ca03e411b894510d626ec40889bf136e092c1fb837f15c2147c5d6810b0932294c110423781f207fc59a8b0317ee0b3413d84db06fe08dc2b186590cba195405885930c9a169408f80ef18061a6c34c827717b6278424f80128307032460280c903c2079407c8183117625145078811137e26dc2e4827b06fe16442cb8bd10b0a047c06680f505e226ac150895e830703240f280f903060b3664b88bc830703e406481e5166a2c0c13d81e106fe0b340c18c0317a2195450a811f145a2b8426b82310a522e14030830683070dfc07c8b3504f6209445b889107f20bc431180ad03062f4432a8a15023e28b411883131709060e13b80c901f216442dc86370c96329c23e8c2b043e0884225825f026a07740a98182859b03e459a8b0304f62e846018655142a28b457084d7059a14a2601c59115792e8613d80f91816300c5e882a11741300e07c8591198d148e203852285af069416b4233984a08ca5ecc21b13320532321c5370c8511b6234846d0751172613980f90b9232c465d4b998caa173a16dc1f50f620b6c50f8b99043d08be13e837f145a08bc08f4b678a6a2d9a5e6c825173621aa5dfc09d11352d862c98c4685ab0ba416a8c1e96ab26645ec821a969b192c29d4a1f86fe0a0c5e886551805266610d83cf043d19fe10e83cb17e1032607c88e50cfe03240558543084a226c139809d033630bc4cacc6d0365229e04e880f833606ba2a5c4d70a951aa627982448cff03e433f899501922c0c13f8bef04e6066c40786a903ea32ac4538944932f02cc0e748a7977e325216dc0d501ce0b6c4534995984e241233fc4610cfd1a9e207852a8cff239433f86a68d53027413980f90b2217046538c8a8d4f032407c8acf0d4e09cc0cd880f03e207d43544947833609cc29785dd0b7a16442cf8abd1941203e04e827301f2087410f813516aa329a353c0f9169a07d45b0467f91ca032407c867f159e07c40fa86a704e6066c354c6a9137e2c4440989470b211aa6139852f0bba164455e89808d4f2b3c60588bd185232fa33fc21d043e038c2958411171d172655e899686e70fbc28342258a5e0892064cbcd17de1aa406483730cfe1b8a1b9c19b098e02cc0e78591185d073e13f8bd10b9204840e78373182903265f786a90336131c25e80f9159e31a435381f50192204c662880d0b22114432a85c90396152c0a98c16819302cc0cd8273013a203c4dc899906da287c06485910b2e17242e281cf08ee06ca407cb630b3e164c66d89948d4f2b3c635880f1026331440687d70b2219543534c6b833609cc4a38591143e265466d899898d307b4567819b04e6027461785910b2e2f442e485850b8a06bc3f780b316c60724063817110d9251e5e88cab16c6251a617ca1f12d51aa65f784c7097a1aa44788c2f0dc71b8c61a4c2f943e164432a8bd112061f04483837f0506047c0768a2d09ae136c18788ce9853167c2c98cc697df03e444d450383ea140a5e7c49917352efe13a852d04fe02cc0cd809d157a16442cb8bbf0b8a18244a04bcd89322f345cd8980979b126407c8bb59176302c5c586510ada331a5cdcc6f15792e663258c2a96c322f465f8bcf190508961128b6296ab31b40d742258b3e168c2de85cd04492d3607c88bb117a31a465f4b3599222212170c59b05c12c0e64c881095a702741164ad199822af2567c27f0502204a53ac1551911283e04e88ba93db027445e49d9813a1ec24dec35906960c324dac09d127b165c2e281b09203251463989470fae16441408bd116c5218e059881118ee1ec413b87e18b2e02740cd85c5035d148e1f885228dc7119c3f046bb979a0332311c27b0195057e316862281fb03f40af40f983ce03e2353c279185d03e60ef80f88c8b26f41258946877b0fbc28240f990a61a9c07c81eb0dc61aec32284ed015614c449983bd025e218a1dec1f5048614fc27e81050212086c10f83bd036e2fba431c3850aaa154c2338b528d771a9c0f582230ad603e437186bb09da23944be815512fe092c1fb8b828fc311ac60446e3898a10f42a146bb8c8a03e2353c7ef03d623944c1827f199e25f2322c6a702661912355c3e708291a9e25e89f7037a0872322c4bd13ee10f421b81bd043a07e429583a907c614922edc37f050607d4121853f0ac3135c0768c8c8963194c29d449784ee2f6a17dc2fb09d612c424b419d833a15822c3c28306fe154658185ce81f3077c07c453f83ea090222fc27706de27621becc6f13c10b86329853e84c302cc3f7415781da32920a3cacf15a205f45694145944e27b405f8a0882372a3c55b817d14b903e60f389c503d6079c0ab811b04c207d4120824301fa03e40808109020a087c10d848f028e05140db82e10a6613b41de826a85c3141459a8a0f0c8a2a3a130c1f5048632141208109020a087c10d8521025a0ef40d1845e8237055c0fa824101da079c130882f193a1e7c13f8c69023508e60aa8b8482af08e40ab81eb04c224cc170837d11c913b620a85db07c6) (ReplayFast.packedGroup 6 0x9ec5964165809e245a068c24d1285008e42980d1009e077c011892b128a22ec5078249026e2be42248b76804703440ef81e5004605940998c050341072604e893d15790686138804f16060b345d984a117ee149429584d717fa28b45bb865906de08346614133809e04ca0b2c165009e243c4a0888518e610b409b89b482cb013c1248133910213dc493412382fe2eb2026c04d16dd034602780d1125624144a281f3049209e4137812303d622ec50781c9026e066c2b581af137e170429785dc824725144828279024604ca068c04f01a205944878885119e31cc138821082cb034401181ef08c207bc0d081ef03aa2ecc250821702aa32b40b28b84842f12840278877120604dc2958bfd16ed03460688932841f167c0d9c5930c9a2f6c1058b8a81a303444728155170e2e120b2cb5f0a460592068c04f0492092c46387cf1252055405981eb0462310449180f50585008e24c8023179a03440118499041e22144a2809d036610b40f28940841f013c0118c0701a212640f282170492083c11288ba841f12640f2820e844b04dc5bb420f842e09c412481f3176a04dc1078abc842f013c49589271102027421681b281a3008c068804f10722094417886b107e07cc0cd8275157a09e4296859881a3008c0f78461004607bc0d080d0842304dc3f041c99176283c64f813715e611245b840d18046013c0e480d103aa07cc10888bb120a26fc5678946842307cc24c823904e221dc63a8137041f083c2ca41d5809e24ac46387cf110224b45678ad08343118402781c90342092413c88c68393240446741a1809e092446387cf110224b413980b3033608920b1c3c10999034661f816507ce0e7c1ca85290999008e0ef8022807b2fac108402383d612640278023033200f441c882f10d61e7c64e8cd904e2073c1b78b4c807b06640f58499007a15ac0688123120903460cc8499009e03440b1890f0fae09c41b780b3039e2d320b1c1a10332058c03480bc82c709e4296816304e22ad412e416382aa013c3e780b3166503462968499009e231c46787c104e207cc1b7827b0bca12c201ec04f04ca14b40ea803d159e055406887cf10262034138845104b9034629680b30462072413881f317bd00f629688c7120e09c40f9827d0b5e2e2a011c1eb042e00f40e083c700461a3c66c838519a2154a011c3c7084a013c0a580230a662f8413584910531008e027826503aa0c1c0b180d102aa0b84059823104922984592826b017a008c5eb4231809e24b466d892681a3126446389070f820df412481f304fa2e2c1358b850c962f5c0688423046208d2183c1d5009e007c5eb826b06fa0c1c0aa805f187a32221bec8c704922a3a01ec499009e025c01e883907f221aa01ec21706fa025c23e803d0247013c4958945193e20440f98122807b0df42b580970932013c01e8a7507f2243a01ec37d0a66013c01e8a1704d62f5c01180a488fb126402788c7120a0fe6138836f13c2166c25843bd897e0ea21bec09709320df4132430783aa013c00f8bd7170e0c1a10bc04f025a0f3c5c880170032005405e8bd7042d0c1e0aa82e101662842170c7cf04922e1210bc163009e085c299826b06aa154c247829989de133210bc21719b1099648289bf050204ca10bc1d511ca05541308a1083670dbc13b82e113c104ce4828c9f137e20442ea89b681f3009400d80a4819319fc2a1407781522efc57c404f8192301406481e101f2032403b8531009e06cc0fa8307026619fc2628216847b0dfc141811e842f2efc2218a090c8506ce0fa8b5501c604140518241048a04440d2823c826701dc0278133019207d42988543180212d41a68c130a7e090c08083bc8307131c1b88548809f04cc13280f901522efc027886d0c8a2be2027c0f9177e02a403b80ab0306013c2128af904e630bc2c885970b8a06cc0d8825902f6321a027c0f901522efc0c1807718020d3457c80f9177e02a403b80ab04e630bc2c885970caa17140278199035e05ec434404f80ee14c45f0854300e202ac1358215042e01dc26284b5019211b40d38c8f0172075c5c68c09009e0a8c14c436b82160b6a19cc03d0c810aa614189f084cb03e4183813301522efc0c18077015609cc61785970b0a1714132854306d62b32132c077098a12d407c8bbf019214c419c825f04ca04c40d28bdd01c6037c1548b08867301dc26284b501f22efc06480c7015a323c234844318021b2c1b183390b0a031c056846d191d060e44288251172092c57c413397de03e403b84bd0a8a2efc0c181f703ea097c099836313ee109406483390b8a06c409a822101c602ec65a8c8e86d7042c2bd82208673165c623430783ca032216dcbd90082086a0fdc06b03b903be27b88b080ef03bc40880ef0192328c07c80ef117609cc06481e100ee1bbc0fa85db143e075c2c88cb1043626645ec804103f601140a2423782ee2b6a0fdc1f50c8605840e98b67075103be06481e103ca01dc07c8b0301de301407c8bf703ea0b3416d8a1f180503be06481f501f2060c077849903ea03e41668a1f0c962e2a0c1cbf1043a0f1429540ef98be07642674077830603240f281e100ee26040648c05046d01de06480f90a1a07ec37686f11176251443588110b9201cc03b807904f616446028bd1137e27c41bf80ee83f7032460280f91606)) (q (ReplayFast.packedGroup 6 0xba61a9835d05d1007600e801501450c1e116822506f20a0c2a84303946a303a0e4c1c9070d0bf61f983a885c323d419288fe85572a4c15542cd92aa0bbc3b942c393fe0e1a14cc36710b1038600c81f701c22f62135c3cb088d034e17e80d284cb0ccc445425785de2534198895083330664422425387820f1410e424d988e1eda116c22d065a0cc43fc422d8ffe0c944044225844a0cb41988992844b26c419289a284330274349420386f2149a0fec3cb17e5034e0fb80d2839f0d9c3b840bd94aa0c3410c830a802f005c00a80bc8397018c020808c8393167408f41b7813a1c020d7c53310950666177871282ff0d9c3fa416585de254a0a7c2a102971d843bb83330eb901963b783310ecd017e032805f0219051e40d83311001044e38b832d0e3503ae3f580e586621fca068c21f091e031e4cc8c64814b0bbc4a84093842e2c7c0d04067895e0ef2030c34d0396052a01ec01f0ed5008e11c83a8803f03940b28265003e06f4089816d009e008c6008543068a0dc41e78a190aa5007e1328c0d04ca0594089816d0046077c072804f00c2007c01e83e9186900f6132816d0ad606bc299803d0aaa112c052806706e2024c0a7846718a62d7c0bf83f717062eac2518936812709240684067980210dc112403d868a0e0c60d8544803f09940b281df022605b403080e5004606bc027853304720e142aa844b07d2119c112834d014a007c2a1843d03721254135401f86e2080c2c887c9015a044c02784990a8207040cc8093003e0054075803d0c7e09240e788ce807b044c0b6856b009e06dc033803c814b05b4493890f12522ea446340678406036c2c881cf11e100f63e787d7007a1fea030c26501ca044c0b68023009e13f40528061072e107c60081c90a8501861328165022605b401185010a6608941a68be100c208b42a1406184ca044c0b68165004614cc28080e503be06bc0308067044a0dc41b1804f02fe15040fe8113009e051c03881090482097c0e08097018e16042c18593022e080c12b87cf039e231a112cc0104a610940a58be082ff0994299814f18a62d7c1fb8b75170629fc0b88be104a62b7c589837102162e740db830311e202cc3fd40a5986a0992033c2390f92019c11681c080cf097c669824080c3044c0b6804f02ce007400a806100ce02940bf814703fb2d7c12687cf0166231a0a3c147030208920bfc17f18a62d7c1fb8af7017e2b7a0bfcb1d167205fc0a341b796a22d5c0b98b4e829f2c9458e8173167103960b28265022605b4027853300460a6407c80e5037a06dc0a78c010a8600641a684ad03fa09aa072c265181a0594132811302da008c07c81df053215ac29984e901ca273c5f084ef04c9039613284e902ca044c0b6802301ca03e621e84b90a85039629980f909de04c45f080e5038103e607c84ee8533320413241af89da0f041df85428267130c5d14119826606bc08c4265930605940ef897d0fde336c472426185022d8a0b2c165113609840118113026e013c14c809d04c90a666038c330a8509960548af0807b07cc01e426182da044a12cc0ad04b109761c08a3484b70fbc1b0425998422a4a0aec15d05060dfc2728561048508361068bda84970f2c21f403d84de00f410b4239804a008405e422d886e10f45a9411390a6079c089420f9716135c1324205842e2f9452f4203842e25aa100c371073900f606d803c83ab2f4432a82a90b9e02b422581dc8227044c0f088528397109460041139136072c472804f08c2245c0cd8acf0226167c11c41cb809e245c0e588e483a30f941d441cb83960e142aa844b04c2074413f87ee8397260c0cd8acf0226172c2cf865904e62d8c40684510396054c0ea8c47067a15c20eac52f0b2217740f881f30fae152c12141d183362fb4089c09d0b26044c19f8c46835f081c1018b5d035d04ce136813283930dc4268411384e6164c2e185bd022608140d741b389e6154a0cec2770365058e3268b8b093214aa099c5910b2e17742e2825b040206ba06cc1910a55008e011885281630f140a740238046260203bc1d31701008e107816303be30140118b03038601dc05881d102f6072445e81d517a20aa2058c36f01622af42c8859b0caa194c09982cd173628b420d849909ae14945fb40b1815e02c413b852d009e22dc440869b0d3222f40ea822d04960a0c50f844d17b607c406b80d9033a17720e4cabd039216442168bd1055226e20e8c1d117a20752116c1d517320b32107c1e502c5075613b804f0b22192c55e8bdb1716082c44041d183a20aa456988bc83a3276411641639302008c0ea816504ba0744640897d02ca013c1c2855309fa25fc25083f71766058c5d641d18ab609c41268c81041e26a20e6c1d104b2073212ec1d511ca25f43f78cdb1305092e141836f04e214b42c8859b0caa287c32985cf03e214f429d844f089a1774215849d0725084623b853c83ab013c0f581d51256241445d826f026e092c2e085c717a215b4623833d1022218c30241d583d611840ea827711ca0844567827706de097445e422582f62c8a108c2111579075602788c7110207543e782251579099624c852484bb331c2c8859717a2171465f824b826e229a11cc7ef16c6260a11acbdb16ee08361068b8a846312fc29542258336265c2c8421784de0db406d81148343) (q (ReplayFast.packedGroup 6 0xb629b835d04d20d4c1a5812d005a29ac51f8a7300aa0fbc12d8299079e298c538831b063100b602b82f107a60fbc5598a4f160216d45ea85770c3e0b04016431985722c32178c0570a6e14d4299812d05320ea41d583cf05e20c7c19183190a150c8e5278ac50a360f8218cc3d900ae14d41a9853306b20c8c283850d07c210045228a4d0632188218fc2f1152a17b4558431b8ae60c665ff8a5a85e30b0415b8a94805b001c0408657140e00b456281bb189628ea169c3ad08ea0ff2164c2dd15210b16289851d15110af61f783210a150a6e163829a853314dc29a812d07a20ea211fc3b504770c0414642138eda10b43b841a786020ee425541a387b210020c9c3d908890636228807481630bcc05980b082b309d421681be81630de41b389d080bb106400483e3082d012e2c9864d002f0b645c54003801a148428682ad002e1044025800300ba02c40c682f7172902c6025805d002e02c40c582b715b502c60c58b8880f316a45de405d8a1a148400680170096000c0b682ad07c601745dd8bb7032a31745718b79005e18642ab822716d101761568619002e01e40c8805c80f3148400b82b7032a2ba202ec50d001a005c18082b702da01741048079032a2b5202ec017032a2b5a001c16d055a0bac0588193031a185c30c831502b20abc5dd8b7905e22da42eb822700ba1634001855682b30abc5c4404b855a18640254079844e09442eb807917aa0e3203cc5d90bae18ec5ea829880972cbc02580430219005e03c80170096010c1568c56827332240ba816f15ad005e03c801b00120f8c1568417027202c430b84eb063e116c16a83a90902069c00b413980120f8c1568b6c81bb0c1441b407980120f8c15684170f0a01e424280b181622b8c1578ae481630af415b8bb680f30024156829a801b003403c850f15c101e603c8071001a18a45974079801a0b1430c400d973e14845d9833715c2296c2fa857900620c6c0ac8ba7001a2d9402a808100fa05b406180c5167a2be411d8b8502e22ddc0dd8b6a801b05645d38b9f0a422ecc19b8ae114b617d42bc8031063600241f184d70a1a03b430c840f082608fc5c28057001a2ec41738b3d018601f2006c057173e2ecc52d85f10c7a17fc2c485eb17aa00c41dc8079151a2a2c1ee813916ee04b405881ff09560e44244848d075200345ac80490426068c0a6400d968e037419d8369001a0dd416985fb063102c65d3807901622ff402481bd06222ebc23b896c82b32e7c2908bb3066e2b8452d85f50af200c418d800907c61214164841702da062c5988b84827305c409c81590352070c0f743378636148403c8b9f1766143419b83150c2d0cde19b83b90fa10c6e5cf800907c60ab415b82af15c22e9c0ca8b6c85e32e7c5dd8b7916d22e24113820904a10a66255838f172504ee2d5813a80f333345d94009801201e429083bf0a8610244c3400985e20024290840b08120efc14c80790636150c3c382ed07c90bc6004852108160f141df829900f20c6c2a18787065e0cac3bc8781197213e43a682490ead0026290840b078a10241df829900f20c6c1788543003e002427984f107ee0cac1b0893f1972092449243f78812102c1f2400988160f1420483bf00f2148414c831b05e2007c00483e50a860cbc19589a5136632e427c892f0492252a004c4090a42102c1df829900f20c6c178800907cb0bdc5d340098a42102c1e283bf00f2102414c831b05e2002417b8b7c8013148420583c5081a0efc03c840905320c6c178816f07ca002417b83f687cb087463e81f506263222004c52108160efc2a1807908120a6418d801f05e2135c3e9836900110c6e2a1876309ae257c3f382f306d200244b384f309e224c44ae827b01ea06842cf85a30b42164c2e685d317f222540ef88dd01660554638400986f20e1c0048a2c819706b443f407988120f9403c80cb065e10f2065c40b08120f944a7407987ca0a6420683c308120f14205852101960fe418880d5197210f41b38079122609c408a85930c1e10fc1c3837706ea258c278895a80f310f41b38cb906220354195841f00f21d243be8705063e0c6c138811509e2164451a878c883f107c56b84f905ee10fc1898ad902de2b7220fc41f15ae05bc570441f8c3632221fcc95709ae10f4195898f09f213c41fc40cb87ca102421e83e50532103420483c50816148463e80cb0846247c0ef87751152107c09b809d15e1032e20580710812108c4ab88f30eea1ff4177827f01660de4065443f8eda0bbc4a743f992ae1dd41778367133e0fe449c443d803e1e0a211c3c30a42042c188441f803a316a1fcc27d05870ddc16143e5878610241e2840b075614841f2842d05ee00f41de8b7d176e2f1c1fb803b0602162c14a43f796fa2f1c1048ba687cb102420582f708160efc204803d17860ef617982ed0eb50c0e27c8312853310341e183bf0812102c29083bd0a86211442a8853109e0a64176832b10a213c417c83630f360c0c42d43bd908a0cbc429430386160d14181439f892e2c7c08f439d83ea2e8a1cbc52f0336197c2b842d784de045205cc0b905ad069e23481a6851f030414741bf86ce06fa1c9c06d18750dfe13a853a86fb09cc08b436d81ce32ea1b1c37706f21e9a1b0c32b065e2642069c0df01a50cfe1bb837906ea202a186c0b30c09) (ReplayFast.packedGroup 6 0xa42164c151154229f415f82b1154e14640ad83890c422a9c5488bff15420ec411d42c58c422ffc14881bb13f90ac60a88aa11522000429b835d0a6a09a41a9834b025a0f3c5e2813f04b60ea451983d31552299c53e81770a2a2d6a145ca9102a22a841d8815b000214c4131812d015227f41358aa305222ffc310828b154e0f3c5e282b1180e04fc42c882305b6299c21689dd13bd0a2e54883b105222ffc31084990a3229f42498aa505160afe0c0817713be100c533426b8a6e14c413542bd904610a43458bd285172a9c548834b06b20c2c14542b397f60a42158c3cf000205340208a7d0302277a156c0c105e900a629b8531079600a2087c0011576043c502428b8602213a128ca39021e27ca0d1c3cf0345093e0dd80a88457213442384a7106507a6541818113c907460408aac837b05d450641a3800214d42988bc5137a132a0b6ca9f16362b1a0adc2ad0002056c0e5816c82b7056c0a882ad0582138454a41938a2a29ea0c7c41d08ea10c20c3c229108105b60ad82ad09c2276a0adc2b502a20ab400082b70396278a0a8c12d078a001a0a0c0310abd04fe29b853505f9049e28e8a86812318ac24d842e8003061c00040838a6a14cc1f88504808f14d42998372808b14642ae402d97ce068a014c1bd088d00060008191156d001e29b853503a100065478029031e05b4003802d13a6276c1ec83b1008a000402d89cb008e27ac28a808307fa0bc417389e6810718845ff818f05be157c4ef404782da14d4299832107de186428282ad0a1a2fa2022c18f07b205b429a853314ca187c5ea8085168227ac11182bc805b020c0038a8f005205b4096802d14c6015c1ec8045141a2f5430f8047057e2a4416e8a9905a62a5c040c4830495011e1ec8615163211cc1258a96808b14d42998a9d00560c841f786190756142c156822302b500b6041816d07620ae40168bff0c420e2420081a308e60f541258a6f14da0b7423d8a66805b05b45478083005a0ae41d880450aee189c0d18046808b05b45478083005a0114023ca5b14e100b615c83b1006205b429b85350a620f3c02383d70802188430f862717fe2f542bb8b21141a0bfc2698141027e111c536802d010227d40298a1d1425011e1e782b9076214dc1ae853504d20d4c1a5812d0752096c1e984010c4e15dc02340838a3a2a3a023ca73008b015c18c402b8a6e0d7413483530696096c54e4007831e27bc003816d151e00ac1e8853706ba09a41a9834b025a096c02281bd148e07fc1628a77033e2b2a022ca6d06462f22003c16d151e00ac014829907d60d4c1e8812d069614dc1ae826904b601b41d683d30122145402283fd14de187c313841d058218c42bb8007010627d40238a670186284c59f8a5881230eb414c83d314e62b0402b82c1058a2c640c98627038e15dc5128007140e06ec0488a78808b14542db8a0c805711cc125829907a214dc1ae826906a60d2c096825b07d600ac5608475179100ae14c83eb00562ae453783ad00ae0b04309402b87a20a2c23a847904a22a8c50680470b6a280c2bb802b058229a2014c18f02da098c12081910052275c5308a8100ae0f640938a8903d2054453d822b076214d42998635080211cc286824b17c60114541422b8c4e15dc18c41e9857229ec0a8c3ef0531049e0c7802913ae298402b8a4303222a040b68b0b0b6a2f542bb861f024e0b041d78a87189619245174127832200a45408a6102da290c5858bd50c3e0f640c789d7037a049c54182bf0fb1049e0c88029150229840b68a43161616c45ff818f13ae06f40dd8a8313f200b416083ad14c2290c5858bd50c3e0f641ff82c9008b11d4542402d80560eb452b4029832205b401682b1005229ac02b8a0d0b6216d42bb822b152a0a14018808100f60acc550824f03fe01140f483df024e310c0a88ab107560f2c2458aad1652107416e8aae808b011450080bf05be2882127ca0d0b660b8c114824e845705b40c88a6b141a16d42bb81e9148e07fc28b819e83d30644535805702da06ec500802b00f602fc0628a2105be2a82014c02d056205b401481e9049608ac53683ad08ea0b0418d422b83d2092c28a83d7056205b402b8a0d0b6a2f542bb861f05a6067c0ff822b06322a5a115c24b02da291c0dd8a030056001c03d82bf017e2a8c16f8a2283d31454158816d08e607a41158389057e0ae41288a9f063e291a128ca6708aa298a115c5150c3e18943138bd505c615dc5068a3f00aa08ac128831903fe291c5314029805a0ac40b68a7700520c8e02b82c10c290c7e0ff819e86370f5c28a83fd0636015c309431b8c4e15dc30f858d147e08ac18b8b0e805314541eb8473049600a45368a3f14de0eb423d805506361004313857706320b2218dc2b90591092e29b8531049500a602b808517aa187c2da85770a2a0f5c0cf81ff0582184c040800716320eac0148151037a06ec50142c987d60a6416442b18322063c4f189d3139a1454158831b05e20fac4f3431b82da2c2c5ea861f0b661804114851507b20ff41c584e685e314dc298847308ea092c4f242b182da2c2c5ea861f07b2063c29b8535025a0a644ed83b10bc60ff415889df07520f2c4f2847505ba279a016c19104c609040c7816d0a6a14cc01689e313a627344f583d916020fbc5ea82990a0e187c4ed850d0ab9))))) (q (q (q (ReplayFast.packedGroup 6 0x624320803f807e28f410d82071069032e547800114ba099c1318109023605bc51e821b14ee081c19c813d14162afc0e080ca820f2a3c0008a5d020e046c0b7812714ed041e547800114ba098c0838a770312190401f8a3d04362e92083c0dd151e054c0838ab7032a121409d805d1595041e0838a8e81bb2a3c000810f0282046c55b80dd15960f5c0a640dd955614dc29a810714ee04bc19c840307e20ea450580dd15860f241ea84790c722a7a083c00114ba0ecc1ec851d080200de310861f183a2f5401b8b01147a041c528414d800229741d9851d0802188460e8037021628f20a0c10f151e000452e85370a6a0d2c298826306b206540938a7702de1a2409d8acb07c60ea41e0825307862b1c185822a8277098c26b82430ac9049e19c813d01b9043e555810f055e2a7a087caab0a1e0aec55b410980022974547811b02f605bc4f78a77007e191a06ecabf000229741338a0b038206b444540c585e602fe140818c816306040be8ad6814f103c294409185020e5a040cc45177101fe1de843e80fb07d425e821e80b707d4354405789862c9a029c37904f60722022c27f016101061ca835e80770eec01d813b034d00e602a802f18a900d6263839c806309d421683670a7900b628d855680532a3c28e8ab6800b0b1c270400180020a6415184e10003000401682eb000a27140378052800b00a40a8800502b600d454a8a6b00620edc02b85690bea15e401c807f02ea2a0201cc151000a00b406180c51442029c5004035800a00d4531817902a20014038802d05d6056c0008044806b056c0028029005a11ec0a08bff0c42277453b4029800a01c40a8802d05d60b440a88005005a0bac0ad800106ba21140148aad02f229b44e283f300de18740eb82aa805711dc59d400582a2001401580350052279201ac029006a093c501403581020244014812d0a6a14dc55c83eb07520f3c55d830100fa00e41d88063005a056c0008533006a193c5ff8621008211cc23882e7038618745118a6d00b60a3a020c15b07f60f640208a6c812314dc29a812d152e2a641e583eb075102060408029152d02061ea802d08f2056c00083b100fa0fec3108bff0c9e17a4040810f178a0942040c15b07aa00b423c83b100fa0fec3108bff047501f629a812d0a1a068c28c851315762b14125826b07de10d201cc00106960d644de8bc5061500ae0028029155900160ad85370a6a04b4015800500722a5455783eb07520f3c558823f0be21624084810b149228dc540820b169500e601c8a99025a14d429b83eb07520f3c54d815b00020d2c1ac830b0806298c53d81770c1629140838a7b04c628c44cc820b01b900e6016806305d6000401c89c500a718740eb82e8808300044e2846512d900e60ad803914de0424525860b150900e6016847b075a29dc09685350a6e0fac1d483cf00020d2c1ac83d9007205dc185852b109e214c1988856807304b429a853707d60ea41e7815b00722ffc310812707f500e60ad828d06020a2a002c02b005a056c00085370a6a04b44f189e713b60eb423d83eb050a0ea41e789e90a3201044e38039160a188430f8bff0c76157c146800501220e444fd89d3037611240ff84a913ae05dc15e40398072278a022c2d11089010623d83ad0c9e2ffc31083fb00730f644fd89d2805700b40ad800108ee00ac4f189db07aa00e44e386390c9e17bc2fc80411396011450d89d2808b05dc4eb404188ee0ab201cc02d08960bac05382e880572a7c0ad802d00560f3c01c83d5008218840938b048083056c0168041075a11dc3158bff1676193c0d480a9140901060e5823e805700e40208001029a06ec0208001029a06a41d6815b025a011401581930926057c0c74045808200040a681a906a604b41a5853706ba09a412d83d5075a00b40ad818f0c5e18ac2f986210c9e2c142898a06807301040168477083a056c0008a95076e00e40a68b3703520acc5004039879e2ac40168a9508ee112c21282eb06960d641858301090e25b2016c02d02da00e40a8808113c500e60b68151152a00e4540817514d6054400089c503ae2884029812d027e0f3c558803102b6296c2fa857900fa02fc1278a00807305b40a88a95005a011401883b702a2056c0008a81037a29ac02b8a690bda15cc5588bff079e2f141488039166e2baa0dec15102b6000409689c5027e075c1e78a211562014c2f6416d82da00b416e8ac2824f1464093416d805a02041ea804508ea07a40e88bff02da01141d6815b025a0a2c0c083ff0c3e2f541498a9b079e04fc01581bd14c50a4e0ad803105250a2e0008a7b150e17a45e28a2e82db00b4022847507aa02040f481d102b612645ff816c83a30f5423a841d075a056c00086210c660ffc4ee818103a229820f4c045075a056c4eb81e90c4211fa0f4c9db008a0eb40ad800117fe0a444e38b37079e08ec4f441d1967e27120e5cbff0a32188424940818002072a022c15103a20b740008081152e2ae41ea81cb13ca00c40f48a9702b600040228abb178a068c51c850d16b5011658b8be7008907a6040800103d2072e16581ca805b00b40148aa2805b0a2c548815115420ec40ad82b1154e14640168aa5058a124a016ca7d02a22a841588aa70a320a2c54883b102b614dc29983eb057e0b242398471037607644fe8a67005a) (ReplayFast.packedGroup 6 0xa2414386cd189a19641bb84d7145a15340c7827d02e1070e0c481bd0b36149425e81c8802f0a1c14486cd06d20ddc29785df0ca2005c4e481890dbe0c9419786e705421b0a00bc1890d9a0ddc1b48289050e313430783870a5e177c3288659002e12645c581cb038e1b7c12a832f0a9a153c36184d708ee029c0e141cb884a06240de859b13ee072635782170d8d005e212854303121b341b48289050e14bc1bb85df0ca206f42cd81c903861a9c09f86bf002e1b0a0e4c6cd06ee0da41448287189a183c1c3852f0bbe19440de859b0cb20bcc23b854f04aa19c45c582d90cd5070e14382890d9a0da41bb852f0bbe19440de859b0db61bcc00bc277002d062633c86cd06ee070c10081c7050606220e3c68505061b341b4837705120a1c626860f070e14bc0608670838708043668289050e0ddc626865904aa09bc13b854d0d6a135c2618524838302b407684d7034d06fe23086da837b1b341b48289050e14bc1bb834280a30e14028812f0282154a0ddc2fb13ee12f407d84f50a49010e29889f7097a10e42198042836b0be412e414d8202091c65e814c830f0a241438186835f12f4292408d88b202320d6c2eb034f06d45494195832a19ea0d1c6e7065a1bda0cfc3250d91065619886828327064c37283310db1064e19683250db905d6144828718220a0c0ba418f8cfa0c9433d402d88ba00b200dc371003506361c2801a831314bc144828706de16fc2ef86590ca2083c2a64187892e0dbc2f0417582de05ce18b8a2c82e313e433a416f85120a1c1a185a7023d030614482870686169c2cd81210182045a0b6c4bd09a905ae5d68ae702ea2e5a0b2c1651301057e14382890b7d056e13b81be82a70ddc1bc880282730e1c1bb8379103a0cc4401406f85e60d4200dc01b00dd019e00d8066808f006c02340638036018a01dc01b007504c600d846c824f006c093412f803613ba096c01b0dc502ee00d80ba8213006c2be41078036290207dc01b189103c600d8c088187006c1d440278036009a057c3550aa902065dc808117820ae457240a382722e145bb817115c101560b78b9680472eb45c2817316ed006e01181e5020e006c369402586f20d4200dc055004604bc09880f10212006c339866103be0754331864b0061006e02a810902a60bcc083836700460e941cd812f003604b401281df0186110405180af027201c413b80fa821301540788023025e04c433786f50d02077c0ea85910211054e0f0802281e3301401140c39516030a011c3a707360e941d0802301e2289c5148be082a30bcc0ac40af8d0e02bc2168afc820f041c333414d86062c52024ca5500920c42047cb9b0fcd01e602c808f080900e601c817b00f105060048230827f1494001852a80cf133c279845908ba019c292411984e6046209ec27918e104ee137820c824f0e0416a412584ce2fd208dc2ef05e62122037c06f0aa9041e298810717c2079c030868c820f006c01280a3020d043e1bb835082132fe434e41078a620e941cd810717c20d3460084430906079411c883a820f041c03882190212033436582ef01161af2084c2190b06164c365869306d20df2083c68d0a6201845f040fb84321aec08b40f18d4219dc059866681bb09d421682ed037d032e1248b76819319342c98271033a08d2061ca8f17c102be04e8686811b10cc2aa83451801022626380fa810b084c393407b80ae138465c406f8076154a036c379061901a604e899517f1018e23589d480ab007c3364051870a151a023c089010e009a021c545068a0d342a98be10af900fe25e80c880770fa41a78c008027125c00989e0806f14240d78504805b0e0c27882e48053010c14d402199be2102003c00114ba2a3c01b89ef02f600840168029000e2adc1d9803b0c322944160805500720f842bb8a770c4e05ac20083d503b22b0a01dc007159614a40038ab7005a00a401b89ef007600fc097813f06262e1c1e381d903c60b0455f8ac308ea258201fc029151e000452e89ef02f629dc0cb81868077001c55b802d00522a3c0008a5d006e27bc1318ac7043a08241608914800f00b40148a8f0002297401b89ef02f6098c01f8acb000e2b1c10e85250412122c359819f007629dc54f83c3027d001e1e08007007e2b2c01b89ef151e00b4014800114ba04bc53b8229033e1adc10382b7147a0c2454f403f805a2a3c0008a5d0a6e14d413183e3007e0024290800307522b1c10e82090d5900a6547850d005200fc28b8aca805b0144014803713de014455b8047025e04fc0008a5d151e00bc0bd8223005a2b1c1e68a9f0572186c0808a510072076c2ba4051808e04bc09f8a8f0002297401b89ef02f600bc1e083c3158e2a7c5de85ad0be6296a023c26304861864120402184c60084037806d04810086037805100422a3c29b835d04d20d4c1a58a7700c62b2c036804704b62944004852b079a089c55b84bb153d018e0368a8f0002297401b89ef02f600bc53b8051010a16d42bb822900f60a9c5288a7700a2000452e802f024a099c0348a2901862aac16e8ac303ba071c34f87b9119a03c40578566807f14d42998326806f2a3c0008a5d01ba041c065810914ee00fc0ca8ab707b2147415a8a9f05ba0b3c5618abf006e0b4a01fc06301962a3c0008a5d04c600fc046410981962a3c0008a5d04c6)) (q (ReplayFast.packedGroup 6 0x224119423586622382119c8e1066223a2118cc190c1d08be37d82f30f8508ae39f887d1216054448641d183a20dd40e683870c1a1954476837b1191089e196822684530ddc0374227864a2482111c32d11d1087e196832512dd08761988896843722ac197889284330cb43b74213865a041a0f9cbf90b26183c1ba8369039a0e1a034c19b00d105564618bf90f2502be2618133073a149429581f9080e142a00cc1f302aa068407a8232802b006400a810280770d341aa803b015d037e0fa8253082a1aac1f1831c807700ec2a9402781be038c013412b97a20d02084c9f7097a10dc0848524825304a409585dc842304dc5784013819e004a107c1cd0e6d0836179870084170ddc2c885930b36195430786530b9e08441c341c79142311c3b8405b899e317c0e3805a834b0694425420984be087a103c8ff11de080447e41db83b60d420f4c2eb029d078e3b68c471139076e17581d98b26053a0ebc3c9079a150a0eac38308c507262cc8c46832713e4053417f832608040bf41c787da319a01cc1c30edd00be0178038820f000c083406984e601a20b8c0030e4d053e32c859f02e103c6078854280ab1db43b984510e6d000e0ef81eb03ce27140f380030392075a001c05503b2053c1b481e703aa0a8403f82f70006071a0ebc1d900aa0da40f382a103ad0766620805503ce271438981c98542106403f82f717822e540bb8ba6829f0a8402a81c9188201540a741c986d207220ebc7110e321c3438f81c585da02fa061c78b0e1230e43c9405583be07ac0f3805502f207ac0f3805505420bdc03f89c5018505f60588ae681872e545e08ba702ee0da40614179854210620b5c27b0389030e28e883102921e8a02ac1df054201540f581e700ba14840ea40558542030a011c02300aa05dc0be8b7282bb05ac0ae8ae102f22e12061c1e70a5213e45c381eb18820bdc03f8ba7172a030c0bb8bc080ab01545bf40c38186075a025c04b0b3d075e1b481d7029220aa0eac5250a520f040ea41d78f4e1e5c05f87a083ab14a415082a5082d07461b388ea839b0bcc47340c385e62152046c2f310bd00b6016808d0185072e13b804b0cb102261b88088837f1304004852a82830a8403f4029854206fa001c00317820ad41608bb715ca050401441c980fe071c197877b0eea02fc39c41c78e6a1d9405f875e838b0de44e841c385e626120e0c75506621d4a0dfc767065e1d6a0dec6ff065e1c0a0d6c79106621dea0d3c77906621e3a0aec15d02d5068e0008cd4833f04041874195933e0cbc4b1419386ca1faa083c1eb0ed2064c0ef8106832730140c98769025e03041b48017045a0de41c3860d17a201b447e833111dd064e0ef876906d206540608192832b04bc07cc0f90141041e08380c106d2064e4ba897b017e238a0c7c2f305de256a083c9ad134e23e466d88048183041c06089a68313332c130410981f204220c3c2f306d20522097c0cb12f103be1e6839880bb149402e852a812b025416840cb825e07943b480cb134e077c07740cb8ed2077c0608367180a0cfc1c3860f0b26032a0c0cbcf0d4d05d61778350827b05540e68335027905be58f8bf882bb060411b412f82ba04ba0afc06d0166158c2cf864d031d05763b481eb12e6238c3f6806d163e032a0a4c3790ade01b2097c9750ed225cc47180450fd9041e179897280f318b40834005800a01e2009c0050025045e0028558820f00142fb40f7800a2f4a065cabd113100de5b3803681830bcc4ba4075800a09d41418367070e01d4306860f0caa1934516837f0a7a122c1ed83b50852115a05ac137019502861c2855309d204ba019c0b50b26001413b836f092e045c067803301410126141852f17a2195411785dc803707d4515800a802305246038048801f07d40ae400b8b3e1964516823d09ae03b418740058cf20044366837906d20a241438005001614b413b83430bbe057c2cd86510c1e2e2c1c382d9037e1b34179866a800b0014296800b80161b52002c00b050e0a24366836906f2177c328800f000a12645c586d4801f1b341bc8369050e0a241a1859b001603540c382d701ce1ad2002c6cd06d20de40058311001e0954137827702de1ad4076810d000a32da007c6cd06d20de414382890686166c00586d5001e09fc35181df0d2a2af4334400f8d9a0da41bc815f0c1e0e1c06086688017003c00582f906e200441c1801b189e1514259810680370dc4600400b801e1b34005801b0dba0cbc15086c080371b34199833105421afa005c00b0d9a310400d40b78542095a00dc6e1065e0a84362400f801e1b340cf86c6801f080400786d0802f0e1400d401180161b5a007c6c9065a1b32005c6cd06d20044007800b05120a1c2978377189a06f432c859f0c1e0e1c00b8189032619e42e7817505060aa411e8a2d01da135c0ca86e506ae1ae407b8035048a163c35881f10afe09bc2f280c1038a02da0cac289050e1b3462686590cf228b426b859f047a03b42e7837706d2183c1c382a9015a112c0d641938cf2005c366837706d20a241438c4d0c1e0e1c175852f0bbe19442cf86590b9e0aa411e8a2d089602b407684d7034e05d40d186e5031f14445c54189802e1b341bb836905120a1c626860f070e0bac2cf8659032606540b8c5cf055208f4516844b0381005e00b81c30312) (q (ReplayFast.packedGroup 6 0x42988c0503ca005407380e301fa017c010805301020a840eb829c80a70da41b181390c1a183c32a8593034a065c1a881f280430894010885d06622192010c32519be20f200ac001180a079408683630042005404480ed00be0da402982eb0102075c52a8221096a04c409380ad023a167c2d285930cba0694198808d032d014e09c80530c1a210c5e8823c80bf1e7419887a2802b03b400a8bd9015607dc02f844b060d0086086853103ea13745a2810113322d5425a8a5501be0e4c168802116120b7c0a28112804305841f7831c80030004010807701c60c4c0514083844a08b4192832d19be24ea03bc00103ca00840868027062601ae0bc815c804f00545ec80a303ee01ac0814021980a0794000807701ce008415381d1004d01de6028363021a03b404180e118b2132425b80b700be0c4c03b81dd054a049203bc0ad017601dc04082970331017e00a810317b2097c02f408386c6043407683690042020c04083870c1a183c5e885930c9a06940958331047a2182040c2a108320202041ca5501de0882040c2eb01020b4408d871080ef0da41c382030c1e19340954021825e0894116832d0041001e003817d15c1001e003812316ed001e0bd80b116fd00060fa8001020a03f41878241000e0a84041400183ea13745a2810d13322d54000810100ee0344063831d160e304c56481451516145c3bf4077800207d425b80bd10962c241f78076817b0d6c1a680bc81fb07d407e8111004d017e02f81fa83e720a41ab8820834b07cc4134111822206920f9cbf90e3507a6609815c83a302a405c41978e3e0d5c387417f849a1c2a0b8c2f305da1d8a0afc379006205440ac864d03d21d620a0c36704ee05fa096c2ed070d04ae3d081f30f29028e0ae8b8f014504561398369022902de26484b70261019601881d08053041c032802900921da4034c36908c20cfc3f6830d0b3e2d8444c4065809200a43f6897506d201d43b4406386f20c342cf859317f2078c06288a28053018c02480690006118403283690052015c05b876f06660a843ad40b786f20c342cf8593038e2fe4451815f113d00a60328369000600a41bc830d0b3e164c0e38bf90096225a032c0ab03760da403280b702910216199888c80c701a4024806306d2000c0cb876d0ee6050405f40638092000c13f83791882140c0318369025a0bfc0cb808502e219943b887511392066c139864b0ca22f44095856d0026047a0cbc379061a01d42cf859303c504b61b4800300ca01d4105896c80c7140c1c180030aaa07bc2a984ff09f6018c096846700b2050c630822102162e1c0cb420b86f20c342cf83310b262fe445f417f84160452034c04900d23104001817f0e021fdc06287f100ae1fac19782a10fb5084e40c870b09ee1eda034c00300d21c043d680eb015608ec3fa406980d21c043f8820d86d20312034c0030fee1c043d687f109ee01a43fa8425025a150a103c8170e12031440f41f380621e920e8c81506621ff20e5c33112d106ae0d58331065e25420d5c96f066625320b6c3770fed012e13b804a82af1ca4198872c81e31ecc19887ae819708341c340c18f6a0274384407b8c9619445e8856d023e055c24b407585e6052202cc29f01e1012646280438426010c02481eb00f601d402c8049020e006c29c8cdf03a21cca057c1f5026501ee03a805900920ddc1b38107045e0e1c306860f0caa0dec60c87b880eb016402487c712160de41b381070e7e0bcc1c3860d04622f440d088d480b301241b488ed0f7a041c02c80c1039a0a0c1bb8cdf05860e1c26b860d17a208f4076830f11a608044654059864a041a024c07b009211cc02c8379015e015c39c887311ee1a9403a8b9b05de126435388d880af32e411c8056815f21c403d804900b20de405782830396153419784d7014e14945e78734815f01ec024805906f21cfc1a88b9b05de126435388de80b31ea402c86fb06a22e6c17784990d4e1eea024c07b015e0de429c822b10e2083c13b837906ce0e1c0ac860d0c1e08c42c9864d11a227844e481ab009102be03d87a90f8e1f0c1bb81510df501ee3de80cb02da21ec0f988f5015e0a8403d41f3921a1cf417f8369188e164c1bc835105d6053c170416d8a1a12f410081bb0d4e0424103832b11b10426192832f11b5032e3de873706f207341a888708087084c02181eb03ce04240b6805b020e23241ba827b01ea032c1cf416d86ce041c1ba822f070e183c2c984970197035406541098426010c0848c4105c2039c065cc790141010e021821281831cf410087388087310402180cb06ea030423081ef02da07cc2798c5f031614a20f9c86f0e6613dc468416d86ea09ec07a839f01aa32cc05040c18f521bec1a88461045d010e620804306f211840f980c1046a05b439e887b00de24220b6c20102da232a11ac36901ea083c02941f380860de4620832501831da443a80c106a1010e62087c50f521efc37d804303e508ce19288e0842723a41098233046e21c411a87370477039c5cd8499196e0c4411cc1ed14a908de11987bd06f20d9c11b82ff047221e4348872104ee0bcc1c3860d0c1e2f442c98a2b03ea21bc13d80530026048211cc8e702a21cda11bc237066221ca11bc33111e6054439c405986ee11843e3401380b2004c08a42338466088c471423391d6) (ReplayFast.packedGroup 6 0x1ba040c64d185604fa03ec0bf000901ee010864a80ef0c5c2b14071864a0cb44cd406b864a1ff2032c1cb12ed01763e981370f49016e40c8031103d015e44f832d1131014e132889e808304b4002c60d17a208f4307859306d209cc08a837d013e033c5e8852f050604a4002403f865a2612010cbd10caa05cc11e401b80021f32009c0a50edd003e4c4806f1145002e177870080030da400d800b03fe003c000802906ea0c540108013064a0104381880102a211843fe402183fe0004021801b0336002c007802906ea00fc01080570266081c0f8852d04ea084c048828103921c12010c1ff000200a4192832b007e006c005800f00861c0c40187dd100203140c087fc80371eb4005c369003607fc000802906560c9401f81ff0002010c13f800f00520dd4010827300a6002c5c58603093214ac02d8cb903220db202dc75d0d4e1dd2029c77900a61d8a020c4c300ca0db200dc001001e010400d8c5f00b6062c631401b80360102029c4c319260db200dc1f5007e07fc007800100520c54099832500ba006c45640418082118402081ff001e0004014804303de0c9402984c300cb036465c405380a601d4454404183fe0004007802900ca015c020406583fe0004014804300ca337c3918cdb110d01963988075118101864b6857112e1010618a806500b900fe0ff800f000200a418a801388760d341a289f7097a14c4292852b00122d0c2aa84810082110c1d184211096142a007c00f00261fca007c1ff000200a4021832d001e00843b7402f80720e1a010c16f1691004e0ff8001065a00a2006c32d0fe5002e325865117a215b408f8bd10a5a048409480128003002c000836d1972050c07384c3041203a409981f903ee0032007c32d113d003609880bb1991002e00687ad00160084007800b0042018425e800d005e06ec02e813f0d4e0194447402f80160084017803e80cb0c9466f888280bb22bc19288b4807f01844fb804103c206bc01f81f90a1500be0058021097a0784150805c8043003410e889e801b002c03284bd00420da44fb80a9084a06bc09f852b001a1c0404e8c4715fe165c2e281b1026a0884082810b15de00bc566406581d600860f2802080c314c407e807c804300844b6837900de1d9a010c0210016000419280610eda0da4623859108760d1c1a28989146a25d2030c00b00420004192837900de1da425e89f708760d24292852b0ee6135c5a182590ac5017e198876e8043002c000800f897a10ec4fb8345196a1552000c1e10001002e00787ad03ca002c007802100be1ca4398872b00960c94197823d02821da439280ed01aa034c032810c80bf003c00580538e52055c1928c410ed10086007800b0e5d003e007800b0e06002c0078325008e06f2007c1e50016003c602877106f200843bd8775003603743a9875d19be011e150876880430de4192832f0ed2034c02f876d0c0610b40ac815f0c9a117c175827b012e053c03d80b9008e1d9200ac32512e9003e00a802100a6003c0d64015802a140c029c37902960704010808b04f6069c03d860318a1009e0d0812e8017009c1b4800b180a014c0978325115e22b466f801b1105014e0f281ff00a622b419782a11129014e1bc8277113a0bcc1c3860d0c1e2f442c9864d092e2e2c1828697115e08f400982a88017301401381e506d2311c2c9859117a20de41a882f300a604bc0d08325133e002c49c4053804e07941b4837906a20bcc1758c470b26053c1508194804f1eb407581e500c2205c179835100a6009a030c1e509ee1fc202fc4f9033d014e400832508de04ba000c0010042014c0738183098e07f411040538002014c0a5805f00ee1dfa02fc0530002052c19680770ed1001611e80050551014e00080210a62014c02f837903ca0184069807100d60d4417782f300ca2582038c001004214c4029805f03ca0184069833100d60ccc1bc835105e601944ab406b80ca01aa030c37900e201841bc8bf906a216441798bd1135e06844a4406180c222ca038c32d06622294037898e80bf0004038822d01e2034c04e8bf90b2e07942c280cd05de0bcc03287e2804300840008083025e034c02f878f066601943b1405f8002017c0738021010604bc62c849901021c041bc80d306d20dfc32586510bce0e1c0328381036a01fc23182cc8107008410c408180be0084000872d06660384032872480bf0084000814b00ee005600a812e8043017c0738001004202041bc80e118b212645cd806502ca0d42040c02100be039c00080e118b21264040833300ca023a040cb9b1035008602f80e70002020401080e118b20b6c12f8369016e019464780ad11160ccc177816b1111020602f80010f660ccc07080650f55017e000805f01022684192832f025e01dc4b24081865a0cc4199812f00ee256202fc00100be0084040837902a2020c06980650355020e0978325065a020c230899a81030184097806b00ef034c032406b84360cc4042406583a2011a030c325065a22aa010c0210001017e0a380f117f2166c32981e500c9014e0fa80fd05b5009e1bb881e804307d41b54015865a1dfa000c0010a62005401080e300c2028c0e981a316f6001c3038542804304340f2801500020084030802701fe01ac298816907ce304c00382150082150a010c53103ea037c03081e8802b)))) (q (q (ReplayFast.packedGroup 6 0x11840068c810142079c02885530012006403582f3070e058c307401988c20114059806d0b46168402585cd0ba60062006c461001a011401f401380460004001812f00260c9400e80510e05004e0008003025e004c196876f1902014400d87410e8e012c0d04013864a086464081e700a2004a011c8eb00020094001812f00460da403a87f4804b000438480250e9a009c00d878e804f0004001832d025d00961c28003025e00940d981e700a21d5c0498012804b000c097832d0f1d008e230832d064a2704028899c803b0cb4383401b870a02840df85528033217c49c80f50279004e39c875300261c5200bc8e90652238200ac76f06521d9a009c24904fe0062007c049040a23ca002c1a90009002e0ff8028800f07fc0214001801e0014003836900021c9c450887f0f5a0de4005889f065a106c097864b0ca219345e885e7061a0e1c43882eb03aa00b2005c00b000a1eb41bc800711421c9c00786a709322e2c3258bd1061a0794438400b800a1eb41bc800711420da4005888b00a60e1c040860e801f001400980070f5a0de41b480010e4e2274450887f05e60e1c30785930c9a0b5c5c580d509320c4452380c8800f00140098201000e002c150805680171c9c177888a800f00140098371031a1eb41bc88a304020da41c3860d036a015a002c00706f20014005800f002e01bc5fc859117a201b400a898503ca23a200bc005001e002c3b78015865a0092007c013000e002c0028371031a003c2a28c0109660a8c07d4011865a1da2007c379001e01bc1a881c3065a0a844ba400f85421da4196803906d20de41c3898b00fa2612005c013000a001c100836900161a9c053849909ae003c5cd837f0c962f4432a8a2d0ee6019c62080270ea1003e0058461000a002c05384d700260804003800f17f2164432a8a2d1319003e002800b014e135c0038369002608043c98a2d002a1962005c01300a2001c0098201000a0de40088bf90b22002c0074011800e004c002820100221dcc150812f0eda01ec018401186f21dc40378bf913861644005c2a100150016002800706f21d6c1a8807f17f216445e8806d03ca235a005c021025d0016003800506660de40ba876e800b0014003800b03da001429c800706d2004c000813f09320dfc195812f18820de43258175002205340da874f0e3e02d43ac400b86f203740ba876c800b00140f6800706f205d43b8800b000e0de40ba801300020dc461680a906661d2c38d8bcb0421002e00281ed001500562c981c68017001c1bc81750002004c100874d0e3a004405a8757065605340974005800e0de40ba80050ee2004c1b8818d000e0ccc1bc817506d21e243c881c506f205d41b4878900821e42002c00706f205d400982010016001c1b483790f1605c41c3860f0b26183432a815501860012005c13f097e0282003c01503da006c1b480070016106c328856d17f21c02005c0170fe9001e00b87f300260054005800100220074353840f014e12645c586510ada2fe437c8023000e0fc404381e502cd0076060881b0f4a01742078af1014e008c00e81e51655005e00a81ed002606dc054801b06e200046168af1026e1e6a005c7db0666005400b81ed0015005e23080148017002c38387e500be2072005c001002600441008369002a005c0f2800b0dfe30c43cc87e90f76027409b865b033604645bb400b8002004c00b801503ca08041b4826d027e126400586510b8e0dfc060805d101e1f12005c3690ada179c032800b070d005e3ea87cb00be1bf200ac7f1002a1c0427b87f4802b00540098201002e20541968088802f004c1b8818d02da01bc38040158fe2005c00a805b025e310402383330fce13dc37f405b86ea01bc19586fe808f1c1c27b881a802f005400b8012802b011c03182ed002a0da402d806517f20374384405b8b26166c3078653070e0ddc02d40158026011c03182010029019619e837702fd018e382881900bf0bbc0874047811a1bfa00ac333103a0ddc03787068027004c00a8896805b053c451401580260cbc19288990542222a009c02d00261fac00a837906a2095c10f82a112d100b60098015005a07943f58bf90b222f4403688e0805b004c00a802d06f201bc4b6402d8ffa01bc1ba815318821fe200ac7670027004c00a8325004b0a840974015802a004c0168047064a00941508064804b0de401280a90d4e103c04e80db06a22bb4175810b0129011e0238012805b004c00a870106621fcc19280a9013a103c0f28af915f600b40c98b8703da2bd40bb879a805b01a43df40258002006c3a2833100020c9448d8001014e1a9c0f284d7091e12e40248069005a02cc2b1891c802b009400a805f00c60cc41bc81c306a1018e198881480bf0094041801501c9009602f801580260d94023808501060054012808b1882018c0e6408b86ca311c2c8832517a201b447d4015810630141bc8365004a0bac00a81e303b2003a042c013008e021419280898542201a042c06f06ea05b462087ec808f0c940234013810a1d8419783310fca0de40098350810b0004042832f03ca1d6c0448c410fb60de4488808f059a0d42044c32500d20422042c32f010a0c943ad8089188202341bc808b06f2023e0ed8216811b1fa411487e2811701bc0ca4089831e00943ef408592261d0c3e5808386f2) (ReplayFast.packedGroup 4 0x4e01a8750800b004c005400386f2000c0088005041e006429c8367025e0e1c3068021002d006600188e311d60cb447482010465005e00488ec800b000c004806d0166167c2d2864d0cba005c29c8367008a04bc0a4898912321b3c2b185cf04e2001426f84e308a614ec29e84a500f200aa00bc06d0b4a197405983790012005c66d8563130e25d426c8325130a080403040178012061c4c440118e6e0de4008801500061da400480050eda015433285710b0e196403b80f30065004600880030ed21dc43b782010025005600487728023000c0084013864a1d9a001c00300010026004800f83be0002006c375065a00ba004c00f001a00240008107000606341b88227070a154c61a846b007601640dc8036801f003c004400d80120034007c0f9000100360068107000100361ba8369001200340c68371002e003c065860f0b26085c3f5400f86d201d400a400d801211840c6837100e1002600080230012000c097800d00920c94003836706ea079c00782f3070e056c3078611084e10ac2c9864d033a03242dd89e1092e2e2c09d804d0136026406a80d7093212745cf8311052a20b435285eb01ee045c1fa80730309003e009846100a2003a009c003044604ba006c325065a1cec02887388013004c1c2802306ce0004001812f06ea)) (q (ReplayFast.packedGroup 2 0x448b40058002214a001c04f0003003c00181eb0001000e00187f10012001400187f7041a1ef2002c70100070de40018007001609fc002801100da169432e8325001a337c6118009126a01840578984801b00244c440058006001c0c3800700160de4002801519be15c432e85e70026073c3a880af0019) (q (ReplayFast.packedGroup 1 0x3400580090312203a005c09d001d000600581e5000200f2009c001003d0046000876a801f000444d400d8002260a005c00111c9002600087ee800f) (ReplayFast.packedGroup 0 0x22004c008800103d607b4001800f000a001c09b826d08c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18904 : (runProg 6 (evenMask 217) (s18904,get4 s18904 0) p18904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h72 h76 h80 h88 h92 h96 h99 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s18904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5296 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1309,Z6080,Z1309,Z1309⟩,Z2652,Z3733⟩,⟨⟨(R Z165 u12 12),(R Z5438 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1568 29),(R Z6512 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u88 Z2879 88),(R Z4238 u79 79)⟩,⟨⟨(R u76 Z548 76),(R Z5577 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u44 Z2150 44),Z7040,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3043,(R (R (R (R Z4775 u38 38) u72 72) u79 79) u102 102)⟩,⟨⟨Z1009,(R (R (R Z5809 u38 38) u102 102) u112 112),Z1009,Z1009⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7580 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3392,(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5315,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1359 u92 92) u94 94),Z6148,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u113 Z2714 113),Z3794⟩,⟨⟨(R Z270 u38 38),(R (R Z5479 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6608,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,Z2959,(R (R Z4386 u38 38) u102 102)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5635,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u99 Z2235 99),Z7087,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3080,(R Z4799 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z5850,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 Z2514 113),(R Z7706 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3463,(R Z5204 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5360,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z6250 u92 92),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,Z2782,Z3855⟩,⟨⟨Z357,Z5505,Z357,Z357⟩,⟨(R u44 Z1838 44),Z6696,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2987,Z4579⟩,⟨⟨Z923,(R Z5698 u112 112),Z923,Z923⟩,⟨(R u45 Z2304 45),Z7133,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3201,(R Z4826 u72 72)⟩,⟨⟨(R Z1146 u94 94),Z5869,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u113 Z2550 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3527,(R (R Z5230 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5402,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1494 93),(R Z6408 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u103 Z2821 103),(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z495,(R (R Z5552 u38 38) u102 102),Z495,Z495⟩,⟨(R u103 Z2013 103),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3012,Z4671⟩,⟨⟨Z980,Z5783,Z980,Z980⟩,⟨(R u109 Z2328 109),(R (R Z7331 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3321,(R Z4865 u72 72)⟩,⟨⟨(R u96 (R u88 Z1232 88) 96),Z6006,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u113 Z2602 113),Z3594,(R (R Z5272 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5300 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1322,(R (R Z6098 u64 64) u128 128),Z1322,Z1322⟩,Z2665,Z3741⟩,⟨⟨(R u76 Z182 76),Z5451,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6528 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2893,Z4274⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5582,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z2182,Z7051,Z2182,Z2182⟩,Z3049,(R (R Z4782 u72 72) u79 79)⟩,⟨⟨(R u88 Z1021 88),(R (R Z5813 u38 38) u102 102),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u49 Z2490 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3417,(R Z4898 u72 72)⟩⟩,⟨⟨⟨Z35,Z5326,Z35,Z35⟩,⟨Z1369,(R (R Z6168 u64 64) u128 128),Z1369,Z1369⟩,Z2743,Z3800⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z5490,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6624,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,Z2968,(R Z4402 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5644 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z2245 44),Z7099,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z4806 u72 72)⟩,⟨⟨Z1095,(R Z5854 u112 112),Z1095,Z1095⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7719 u92 92),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3489,(R Z5208 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5378,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1415,Z6272,Z1415,Z1415⟩,(R Z2786 u102 102),Z3868⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5523 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u99 Z1850 99),(R (R Z6710 u64 64) u128 128),(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2992,(R (R Z4599 u38 38) u102 102)⟩,⟨⟨Z930,Z5702,Z930,Z930⟩,⟨(R u109 Z2315 109),Z7161,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3209 u94 94),(R Z4834 u72 72)⟩,⟨⟨(R Z1169 u24 24),Z5958,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u113 Z2554 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536,(R Z5235 u79 79)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5409 u112 112),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1498 93),Z6426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u103 Z2829 103),(R (R (R Z4015 u38 38) u72 72) u102 102)⟩,⟨⟨Z505,(R (R Z5556 u38 38) u102 102),Z505,Z505⟩,⟨(R u103 Z2027 103),(R (R Z6882 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3026,(R Z4693 u112 112)⟩,⟨⟨Z986,(R (R Z5796 u38 38) u102 102),Z986,Z986⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7361 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3326,(R (R (R Z4870 u38 38) u72 72) u102 102)⟩,⟨⟨(R u88 Z1240 88),Z6020,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u113 Z2612 113),Z3620,(R Z5276 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5305 u79 79) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1330,Z6118,Z1330,Z1330⟩,Z2672,Z3761⟩,⟨⟨(R u65 Z221 65),(R Z5468 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1735 u38 38),Z6540,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2928 113),Z4313⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5608 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z2186 u108 108),Z7058,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u44 Z3055 44),(R Z4789 u72 72)⟩,⟨⟨(R u88 Z1028 88),Z5841,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u49 Z2499 49),Z7609,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3451,(R Z4902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5337,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,Z6196,Z1380,Z1380⟩,(R Z2757 u38 38),Z3818⟩,⟨⟨Z305,(R Z5494 u112 112),Z305,Z305⟩,⟨Z1830,Z6664,Z1830,Z1830⟩,Z2976,Z4447⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5670,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z2254 44),Z7105,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4812 u72 72)⟩,⟨⟨(R Z1118 u24 24),Z5861,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u49 Z2525 49),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500,(R (R Z5217 u79 79) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5384 u38 38) u102 102),Z88,Z88⟩,⟨(R Z1437 u12 12),(R (R Z6292 u64 64) u128 128),(R Z1437 u12 12),(R Z1437 u12 12)⟩,Z2796,Z3878⟩,⟨⟨(R u65 Z446 65),Z5528,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1870 u108 108),(R Z6737 u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2996,(R (R Z4611 u38 38) u102 102)⟩,⟨⟨Z934,(R (R Z5758 u38 38) u102 102),Z934,Z934⟩,⟨(R u109 Z2319 109),(R Z7216 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3259 u95 95) u128 128),(R (R (R Z4840 u38 38) u72 72) u102 102)⟩,⟨⟨(R Z1173 u24 24),Z5978,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u113 Z2558 113),Z3572,(R Z5244 u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z5422 u38 38) u102 102),Z141,Z141⟩,⟨(R u29 Z1507 29),Z6440,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2835,(R Z4043 u72 72)⟩,⟨⟨Z525,(R Z5567 u112 112),Z525,Z525⟩,⟨Z2049,(R (R Z6958 u64 64) u128 128),Z2049,Z2049⟩,Z3031,(R Z4703 u112 112)⟩,⟨⟨Z992,(R (R Z5801 u38 38) u102 102),Z992,Z992⟩,⟨(R u109 Z2361 109),(R Z7490 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3351,(R (R (R Z4874 u38 38) u72 72) u102 102)⟩,⟨⟨Z1254,Z6030,Z1254,Z1254⟩,(R u113 Z2616 113),Z3637,(R (R (R Z5281 u38 38) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5309 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1353,Z6132,Z1353,Z1353⟩,Z2679,Z3767⟩,⟨⟨(R u14 Z249 14),(R (R Z5475 u38 38) u102 102),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6556,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2946,(R Z4349 u112 112)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5621 u38 38) u102 102),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z2215 u35 35),Z7065,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u44 Z3066 44),(R Z4795 u72 72)⟩,⟨⟨Z1042,(R Z5846 u112 112),Z1042,Z1042⟩,⟨(R u113 Z2508 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3456,(R Z5198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5347 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1386,Z6216,Z1386,Z1386⟩,Z2771,Z3830⟩,⟨⟨(R u103 Z342 103),(R Z5500 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1834,Z6676,Z1834,Z1834⟩,Z2983,Z4491⟩,⟨⟨Z906,Z5689,Z906,Z906⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7122 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3158,(R Z4819 u72 72)⟩,⟨⟨(R u88 Z1125 88),(R Z5865 u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u49 Z2530 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3508,(R Z5223 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5388 u38 38) u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1474 29),Z6372,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2815,Z3882⟩,⟨⟨(R u14 Z476 14),Z5544,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6810,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z3005,Z4651⟩,⟨⟨Z959,Z5772,Z959,Z959⟩,⟨(R u109 Z2323 109),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317,(R Z4848 u72 72)⟩,⟨⟨(R u88 Z1181 88),Z5990,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u49 Z2579 49),Z3582,(R Z5255 u79 79)⟩⟩,⟨⟨⟨Z160,Z5427,Z160,Z160⟩,⟨(R u29 Z1564 29),(R Z6494 u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2846,(R (R (R Z4219 u38 38) u79 79) u102 102)⟩,⟨⟨(R u76 Z541 76),(R Z5572 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u109 Z2110 109),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3035,(R (R Z4768 u72 72) u79 79)⟩,⟨⟨Z999,(R (R Z5805 u38 38) u102 102),Z999,Z999⟩,⟨(R u45 Z2386 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3359,(R Z4887 u72 72)⟩,⟨⟨(R u93 Z1287 93),(R Z6060 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2647,Z3691,(R Z5292 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5297 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1310,Z6084,Z1310,Z1310⟩,Z2653,Z3735⟩,⟨⟨(R Z166 u12 12),Z5447,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1569 29),(R Z6516 u92 92),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u88 Z2882 88),(R Z4243 u79 79)⟩,⟨⟨(R Z564 u79 79),(R Z5578 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u44 Z2151 44),Z7043,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3044,(R (R Z4777 u72 72) u79 79)⟩,⟨⟨(R Z1012 u24 24),(R (R (R Z5810 u38 38) u102 102) u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u109 Z2420 109),(R Z7582 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3393,(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5318 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1360,Z6152,Z1360,Z1360⟩,Z2731,Z3795⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5480 u38 38) u102 102),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6612,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z2962,(R (R Z4387 u38 38) u102 102)⟩,⟨⟨(R Z750 u13 13),(R Z5638 u112 112),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z2238 u108 108),Z7089,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3100 u92 92) u128 128),(R Z4801 u72 72)⟩,⟨⟨(R u93 Z1077 93),Z5851,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 Z2515 113),(R Z7708 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3464,(R Z5205 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5362,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z6252 u92 92),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R Z2783 u102 102),Z3860⟩,⟨⟨Z360,Z5508,Z360,Z360⟩,⟨(R u99 Z1845 99),(R (R Z6700 u64 64) u128 128),(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2988,Z4583⟩,⟨⟨Z924,(R Z5699 u112 112),Z924,Z924⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7146,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R (R Z3206 u94 94) u128 128),(R Z4828 u72 72)⟩,⟨⟨Z1148,Z5871,Z1148,Z1148⟩,⟨(R u113 Z2551 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3528,(R Z5231 u79 79)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5403 u112 112),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1495 93),Z6412,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2822,(R Z3990 u72 72)⟩,⟨⟨(R u76 Z499 76),(R (R Z5553 u38 38) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z6847 u64 64) u128 128),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z3016,(R Z4674 u112 112)⟩,⟨⟨Z983,Z5785,Z983,Z983⟩,⟨Z2329,(R Z7345 u92 92),Z2329,Z2329⟩,Z3323,(R Z4866 u72 72)⟩,⟨⟨(R u88 Z1234 88),Z6008,(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u113 Z2603 113),Z3595,(R Z5273 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5302 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1323,(R (R Z6100 u64 64) u128 128),Z1323,Z1323⟩,Z2668,Z3756⟩,⟨⟨(R u76 Z187 76),(R (R Z5464 u38 38) u102 102),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1712,(R (R (R Z6530 u64 64) u92 92) u128 128),Z1712,Z1712⟩,(R u49 Z2895 49),(R (R Z4277 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5583,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z2183 u108 108),Z7054,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3051,(R (R Z4783 u72 72) u79 79)⟩,⟨⟨(R u88 Z1022 88),(R (R Z5815 u38 38) u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 Z2492 49),Z7606,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3418,(R Z4899 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5331 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,Z6178,Z1370,Z1370⟩,Z2745,Z3811⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z5491,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6628 u64 64) u128 128),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2970,(R Z4403 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5645 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z2247 44),Z7101,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128),(R Z4809 u72 72)⟩,⟨⟨Z1105,(R Z5855 u112 112),Z1105,Z1105⟩,⟨Z2522,(R Z7720 u92 92),Z2522,Z2522⟩,Z3493,(R Z5212 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5379,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1422,Z6280,Z1422,Z1422⟩,Z2787,Z3873⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5525,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u99 Z1851 99),(R (R Z6712 u64 64) u128 128),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2993,(R (R (R Z4602 u38 38) u102 102) u112 112)⟩,⟨⟨Z931,Z5707,Z931,Z931⟩,⟨(R u109 Z2316 109),Z7168,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3233 u64 64),(R Z4835 u72 72)⟩,⟨⟨(R Z1170 u24 24),Z5960,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u113 Z2555 113),Z3538,(R Z5237 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5410 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z6428,(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,(R u103 Z2830 103),(R Z4023 u72 72)⟩,⟨⟨(R Z510 u78 78),(R (R Z5557 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z2030,Z6911,Z2030,Z2030⟩,Z3028,(R Z4695 u112 112)⟩,⟨⟨Z988,(R (R (R Z5797 u38 38) u102 102) u112 112),Z988,Z988⟩,⟨(R u45 Z2335 45),Z7371,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333,(R (R (R (R Z4871 u38 38) u72 72) u102 102) u112 112)⟩,⟨⟨(R u96 (R u88 Z1242 88) 96),Z6024,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u113 (R u99 Z2613 99) 113),Z3632,(R (R (R Z5278 u38 38) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5306 u79 79) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,Z6120,Z1341,Z1341⟩,Z2674,Z3762⟩,⟨⟨(R u65 Z232 65),Z5470,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1736,Z6546,Z1736,Z1736⟩,(R u113 Z2933 113),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5613,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z2188 u108 108),Z7060,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u44 Z3060 44),(R (R (R Z4790 u38 38) u72 72) u102 102)⟩,⟨⟨Z1031,Z5842,Z1031,Z1031⟩,⟨(R u49 Z2505 49),Z7610,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3452,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1381,Z6204,Z1381,Z1381⟩,Z2762,Z3820⟩,⟨⟨Z308,Z5496,Z308,Z308⟩,⟨Z1831,Z6668,Z1831,Z1831⟩,Z2978,Z4458⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5675 u38 38) u102 102) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z2259 44),(R (R Z7106 u64 64) u128 128),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4814 u72 72)⟩,⟨⟨(R Z1119 u24 24),Z5862,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u49 Z2526 49),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3503,(R Z5219 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5385 u38 38) u102 102) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1438 u12 12) u32 32),Z6350,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,Z2802,Z3879⟩,⟨⟨Z455,Z5530,Z455,Z455⟩,⟨(R (R Z1894 u38 38) u39 39),Z6742,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2997,(R (R Z4614 u38 38) u102 102)⟩,⟨⟨Z936,(R (R Z5759 u38 38) u102 102),Z936,Z936⟩,⟨(R u109 Z2320 109),Z7219,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3260 u95 95) u128 128),(R Z4842 u72 72)⟩,⟨⟨(R u88 Z1175 88),Z5980,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2575,Z3575,(R Z5245 u79 79)⟩⟩,⟨⟨⟨Z147,Z5424,Z147,Z147⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6444,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2840,(R Z4046 u72 72)⟩,⟨⟨Z530,Z5568,Z530,Z530⟩,⟨Z2050,(R Z6960 u92 92),Z2050,Z2050⟩,Z3032,Z4715⟩,⟨⟨Z993,(R (R (R Z5802 u38 38) u102 102) u112 112),Z993,Z993⟩,⟨Z2382,(R (R Z7500 u64 64) u128 128),Z2382,Z2382⟩,Z3352,(R (R (R Z4875 u38 38) u72 72) u102 102)⟩,⟨⟨(R u29 Z1255 29),Z6036,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 (R u99 Z2617 99) 113),Z3639,(R (R (R Z5282 u38 38) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5310 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z6138,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,Z2680,Z3769⟩,⟨⟨(R u14 Z258 14),(R (R (R Z5476 u38 38) u102 102) u112 112),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6560,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2952,(R Z4351 u112 112)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5622 u38 38) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u99 Z2229 99),Z7082,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3067,(R Z4796 u72 72)⟩,⟨⟨(R u29 Z1044 29),Z5847,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 Z2510 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458,(R (R (R Z5199 u38 38) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5353,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1400,Z6228,Z1400,Z1400⟩,Z2773,Z3843⟩,⟨⟨(R u103 Z345 103),(R Z5501 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u44 Z1835 44),Z6680,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2984,(R Z4494 u112 112)⟩,⟨⟨Z907,Z5690,Z907,Z907⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z7126 u92 92),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R Z3181 u64 64),(R Z4823 u72 72)⟩,⟨⟨(R u88 Z1133 88),(R Z5866 u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u49 Z2531 49),(R (R Z7767 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3512,(R Z5225 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5389 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1477 29),Z6378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u103 Z2816 103),Z3883⟩,⟨⟨(R u14 Z478 14),Z5545,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u103 Z2007 103),(R (R Z6817 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z3006,Z4659⟩,⟨⟨Z960,Z5775,Z960,Z960⟩,⟨(R u109 Z2324 109),Z7268,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318,(R (R (R Z4859 u38 38) u72 72) u102 102)⟩,⟨⟨(R u88 Z1184 88),Z5992,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u49 Z2586 49),Z3585,(R (R (R Z5268 u38 38) u79 79) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5429,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1565 29),(R Z6496 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2852,(R Z4227 u79 79)⟩,⟨⟨(R u76 Z542 76),Z5573,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u109 Z2121 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3037,(R (R Z4770 u72 72) u79 79)⟩,⟨⟨Z1003,(R (R Z5806 u38 38) u102 102),Z1003,Z1003⟩,⟨(R u45 Z2394 45),Z7542,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3372,(R Z4888 u72 72)⟩,⟨⟨(R u93 Z1292 93),Z6070,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2649,Z3719,(R (R Z5293 u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5298 u79 79) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1315,Z6092,Z1315,Z1315⟩,Z2654,Z3737⟩,⟨⟨(R Z167 u12 12),(R Z5449 u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6520 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u88 Z2885 88),(R Z4247 u79 79)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5579 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u44 Z2152 44),Z7045,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3046,(R (R Z4780 u72 72) u79 79)⟩,⟨⟨(R Z1015 u24 24),(R (R Z5811 u38 38) u102 102),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3395,(R (R Z4895 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5322 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1362,Z6164,Z1362,Z1362⟩,Z2734,Z3797⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5488,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6616,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,Z2964,Z4393⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5641,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z2243 44),(R Z7096 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z4803 u72 72)⟩,⟨⟨(R u93 Z1082 93),Z5852,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 Z2517 113),(R Z7710 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465,(R Z5206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5373 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1409 u92 92) u95 95),Z6256,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R Z2784 u102 102),Z3861⟩,⟨⟨Z366,(R (R Z5512 u38 38) u102 102),Z366,Z366⟩,⟨(R u99 Z1847 99),Z6704,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2990,Z4587⟩,⟨⟨Z926,(R Z5700 u112 112),Z926,Z926⟩,⟨(R u109 Z2313 109),Z7148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3207 u94 94) u128 128),(R (R (R Z4829 u38 38) u72 72) u102 102)⟩,⟨⟨Z1164,Z5954,Z1164,Z1164⟩,⟨(R u113 Z2552 113),Z7813,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531,(R Z5233 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5405,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1496 93),Z6418,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u103 Z2823 103),(R (R (R Z4013 u38 38) u72 72) u102 102)⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5554 u38 38) u102 102) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z6862 u64 64) u128 128),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z3018,Z4683⟩,⟨⟨Z984,Z5786,Z984,Z984⟩,⟨(R u45 Z2330 45),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3324,(R Z4867 u72 72)⟩,⟨⟨(R u96 (R u88 Z1236 88) 96),Z6012,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u113 (R u99 Z2604 99) 113),Z3596,(R Z5274 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5303 u79 79) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1327,Z6106,Z1327,Z1327⟩,Z2669,Z3758⟩,⟨⟨(R Z190 u72 72),Z5466,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1733 u38 38),(R (R (R Z6531 u64 64) u92 92) u128 128),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u49 Z2901 49),(R (R Z4278 u38 38) u102 102)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5586,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z2184 u108 108),Z7055,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3052,(R Z4785 u72 72)⟩,⟨⟨Z1025,(R (R Z5816 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u49 Z2494 49),Z7607,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3422,(R Z4900 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5333,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1374,(R Z6190 u92 92),Z1374,Z1374⟩,Z2749,Z3813⟩,⟨⟨Z300,Z5492,Z300,Z300⟩,⟨Z1818,Z6656,Z1818,Z1818⟩,Z2973,Z4430⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z2248 44),Z7102,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4810 u72 72)⟩,⟨⟨Z1114,(R Z5856 u112 112),Z1114,Z1114⟩,⟨(R u49 Z2523 49),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3495,(R (R (R Z5213 u38 38) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1428,Z6284,Z1428,Z1428⟩,Z2789,Z3874⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5526,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u99 Z1854 99),(R (R Z6730 u64 64) u128 128),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2994,(R (R (R Z4603 u38 38) u102 102) u112 112)⟩,⟨⟨Z932,(R (R Z5754 u38 38) u102 102),Z932,Z932⟩,⟨(R u109 Z2317 109),Z7180,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3234 u64 64),(R Z4836 u72 72)⟩,⟨⟨(R Z1171 u24 24),Z5968,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u113 Z2556 113),Z3540,(R (R (R Z5238 u38 38) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z5411 u112 112),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u29 Z1505 29),Z6432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u103 Z2832 103),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z512,(R (R Z5558 u38 38) u102 102),Z512,Z512⟩,⟨Z2047,(R (R Z6916 u64 64) u128 128),Z2047,Z2047⟩,Z3029,(R Z4701 u112 112)⟩,⟨⟨Z989,(R (R Z5798 u38 38) u102 102),Z989,Z989⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7373,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3337,(R (R (R Z4872 u38 38) u72 72) u102 102)⟩,⟨⟨(R u96 (R u88 Z1245 88) 96),(R (R Z6026 u64 64) u128 128),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,(R u113 Z2614 113),Z3633,(R (R (R Z5279 u38 38) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5307 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1342,(R Z6126 u92 92),Z1342,Z1342⟩,Z2676,Z3763⟩,⟨⟨Z244,Z5471,Z244,Z244⟩,⟨(R Z1737 u38 38),Z6548,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2934 113),(R (R Z4335 u38 38) u102 102)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5614,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z2189,Z7062,Z2189,Z2189⟩,Z3061,(R Z4792 u72 72)⟩,⟨⟨(R u88 Z1034 88),(R Z5843 u112 112),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 Z2506 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3454,(R Z5193 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5343 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1382,Z6210,Z1382,Z1382⟩,Z2764,Z3823⟩,⟨⟨Z314,Z5498,Z314,Z314⟩,⟨(R u44 Z1832 44),(R (R Z6670 u64 64) u128 128),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2979,Z4463⟩,⟨⟨Z883,(R (R Z5676 u38 38) u102 102),Z883,Z883⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z7118 u92 92),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4816 u72 72)⟩,⟨⟨(R Z1121 u24 24),(R Z5863 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u49 Z2527 49),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505,(R Z5220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5386 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1468 29),(R Z6358 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2809,Z3880⟩,⟨⟨Z459,Z5531,Z459,Z459⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6778 u64 64) u128 128),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2998,(R (R Z4615 u38 38) u102 102)⟩,⟨⟨Z941,(R (R Z5760 u38 38) u102 102),Z941,Z941⟩,⟨(R u109 Z2321 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3261 u95 95) u128 128),(R Z4846 u72 72)⟩,⟨⟨(R u88 Z1177 88),(R Z5986 u92 92),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u49 Z2576 49),Z3577,(R Z5246 u79 79)⟩⟩,⟨⟨⟨Z148,Z5425,Z148,Z148⟩,⟨(R u29 Z1509 29),(R (R Z6446 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2841,(R Z4207 u79 79)⟩,⟨⟨Z531,Z5570,Z531,Z531⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6970 u64 64) u128 128),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,Z3033,Z4718⟩,⟨⟨Z997,(R (R Z5803 u38 38) u102 102),Z997,Z997⟩,⟨(R u45 Z2383 45),(R Z7516 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3355,(R Z4885 u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6052,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2635,Z3641,(R (R (R Z5283 u38 38) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5311 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1355 u92 92) u94 94),Z6140,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u49 Z2682 49),Z3774⟩,⟨⟨(R u14 Z261 14),(R (R Z5477 u38 38) u102 102),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1762 u97 97),Z6564,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2953,Z4354⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5624 u38 38) u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u99 Z2230 99),(R Z7084 u92 92),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u44 Z3072 44),(R Z4797 u72 72)⟩,⟨⟨Z1065,Z5848,Z1065,Z1065⟩,⟨(R u113 Z2511 113),(R Z7691 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460,(R Z5201 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5356,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1401,(R (R Z6232 u64 64) u128 128),Z1401,Z1401⟩,Z2778,Z3847⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5502 u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u44 Z1836 44),(R (R Z6686 u64 64) u128 128),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2985,(R (R Z4554 u38 38) u102 102)⟩,⟨⟨Z908,(R Z5693 u112 112),Z908,Z908⟩,⟨(R u45 Z2297 45),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3182 u64 64),(R Z4824 u72 72)⟩,⟨⟨(R u88 Z1134 88),(R Z5867 u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u49 Z2532 49),Z7804,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521,(R (R (R Z5226 u38 38) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5397,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6400 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,Z2818,Z3885⟩,⟨⟨(R Z483 u12 12),Z5549,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z6831 u92 92),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z3009,Z4663⟩,⟨⟨Z967,Z5777,Z967,Z967⟩,⟨(R u109 Z2325 109),Z7312,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319,(R Z4861 u72 72)⟩,⟨⟨(R Z1200 u95 95),Z5998,(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u49 Z2588 49),Z3589,(R Z5270 u79 79)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5430,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1566 29),(R Z6504 u92 92),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2865 u24 24) u64 64),(R Z4231 u79 79)⟩,⟨⟨(R u76 Z546 76),Z5574,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u109 Z2122 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3038,(R (R Z4771 u72 72) u79 79)⟩,⟨⟨Z1004,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1004,Z1004⟩,⟨(R u45 Z2395 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3382,(R Z4890 u72 72)⟩,⟨⟨Z1304,Z6072,Z1304,Z1304⟩,Z2650,Z3726,(R Z5294 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5299 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1321,Z6096,Z1321,Z1321⟩,Z2659,Z3739⟩,⟨⟨(R u76 Z176 76),Z5450,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6524 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2887 u128 128),Z4254⟩,⟨⟨(R u76 Z593 76),(R Z5580 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z2179,Z7049,Z2179,Z2179⟩,Z3047,(R (R Z4781 u72 72) u79 79)⟩,⟨⟨(R u88 Z1016 88),(R (R Z5812 u38 38) u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7589,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3413,(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5324,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1368,(R (R Z6166 u64 64) u128 128),Z1368,Z1368⟩,Z2736,Z3799⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5489 u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6620,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2965,(R Z4401 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5643 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z2244 44),Z7097,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R (R Z3102 u92 92) u108 108),(R (R (R Z4804 u38 38) u72 72) u102 102)⟩,⟨⟨(R u93 Z1083 93),(R Z5853 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3467,(R Z5207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1411 u92 92) u95 95),Z6270,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R Z2785 u102 102),Z3866⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z5516 u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u99 Z1848 99),(R (R Z6708 u64 64) u128 128),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2991,(R (R Z4595 u38 38) u102 102)⟩,⟨⟨Z927,(R Z5701 u112 112),Z927,Z927⟩,⟨(R u109 Z2314 109),Z7150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3208 u94 94) u128 128),(R Z4831 u72 72)⟩,⟨⟨Z1167,Z5956,Z1167,Z1167⟩,⟨(R u113 Z2553 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3533,(R Z5234 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5408 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1497 93),Z6420,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u103 Z2827 103),(R (R (R Z4014 u38 38) u72 72) u102 102)⟩,⟨⟨(R u76 Z501 76),(R (R Z5555 u38 38) u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z6873 u64 64) u128 128),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z3023,Z4687⟩,⟨⟨Z985,Z5788,Z985,Z985⟩,⟨(R u45 Z2332 45),Z7354,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3325,(R (R (R Z4869 u38 38) u72 72) u102 102)⟩,⟨⟨(R u96 (R u88 Z1238 88) 96),Z6016,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u113 Z2605 113),Z3613,(R Z5275 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5304 u79 79) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1329,Z6108,Z1329,Z1329⟩,Z2671,Z3759⟩,⟨⟨(R u1 Z195 1),Z5467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1734 u38 38),(R (R (R Z6532 u64 64) u92 92) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2921 113),(R Z4294 u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5593 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z2185 u108 108),(R Z7057 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3054,(R Z4787 u72 72)⟩,⟨⟨(R u88 Z1027 88),Z5839,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u49 Z2496 49),Z7608,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3425,(R Z4901 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5335 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1376,(R Z6192 u92 92),Z1376,Z1376⟩,(R Z2755 u38 38),Z3816⟩,⟨⟨Z302,Z5493,Z302,Z302⟩,⟨(R u44 Z1829 44),Z6660,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2975,(R (R Z4435 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5652,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z2253 44),Z7103,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4811 u72 72)⟩,⟨⟨(R Z1116 u24 24),Z5857,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u49 Z2524 49),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498,(R Z5215 u79 79)⟩⟩,⟨⟨⟨Z87,(R (R Z5383 u38 38) u102 102),Z87,Z87⟩,⟨(R (R Z1434 u12 12) u32 32),Z6288,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,Z2792,Z3875⟩,⟨⟨(R u1 Z408 1),(R Z5527 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,Z2995,(R (R Z4605 u38 38) u102 102)⟩,⟨⟨Z933,(R (R Z5757 u38 38) u102 102),Z933,Z933⟩,⟨(R u109 Z2318 109),(R Z7204 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3235 u64 64),(R Z4837 u72 72)⟩,⟨⟨(R Z1172 u24 24),Z5974,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u113 Z2557 113),Z3566,(R (R Z5242 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5419,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6436,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u103 Z2833 103),(R Z4034 u72 72)⟩,⟨⟨Z524,Z5566,Z524,Z524⟩,⟨Z2048,(R (R Z6931 u64 64) u128 128),Z2048,Z2048⟩,Z3030,(R Z4702 u112 112)⟩,⟨⟨Z991,(R (R Z5799 u38 38) u102 102),Z991,Z991⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7374,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3341,(R (R (R Z4873 u38 38) u72 72) u102 102)⟩,⟨⟨(R u88 (R Z1250 u72 72) 88),(R (R Z6028 u64 64) u128 128),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,(R u113 (R u99 Z2615 99) 113),Z3635,(R (R (R (R Z5280 u38 38) u79 79) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5308 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1343,Z6130,Z1343,Z1343⟩,Z2677,Z3765⟩,⟨⟨Z247,(R (R Z5474 u38 38) u102 102),Z247,Z247⟩,⟨Z1753,Z6552,Z1753,Z1753⟩,Z2942,Z4341⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z5620 u38 38) u102 102) u112 112),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u44 Z2199 44),Z7064,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u44 Z3062 44),(R Z4793 u72 72)⟩,⟨⟨(R Z1039 u92 92),(R Z5845 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u113 Z2507 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3455,(R Z5194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5345,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1383,Z6212,Z1383,Z1383⟩,Z2769,Z3826⟩,⟨⟨(R Z323 u39 39),(R Z5499 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u44 Z1833 44),(R (R Z6672 u64 64) u128 128),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2982,Z4474⟩,⟨⟨Z894,(R Z5688 u112 112),Z894,Z894⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7120 u92 92),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4817 u38 38) u72 72) u102 102)⟩,⟨⟨(R u88 Z1122 88),(R Z5864 u112 112),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u49 Z2528 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506,(R Z5221 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5387 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1470 29),Z6362,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2810 u39 39),Z3881⟩,⟨⟨(R u14 Z465 14),(R (R Z5542 u38 38) u102 102),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2999,(R (R Z4619 u38 38) u102 102)⟩,⟨⟨Z944,Z5770,Z944,Z944⟩,⟨(R u109 Z2322 109),(R Z7242 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3263 u95 95),(R Z4847 u72 72)⟩,⟨⟨(R u88 Z1180 88),(R Z5988 u92 92),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u49 Z2577 49),Z3581,(R (R Z5253 u79 79) u112 112)⟩⟩,⟨⟨⟨Z153,(R Z5426 u112 112),Z153,Z153⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6448 u64 64) u128 128),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2843,(R (R (R Z4218 u38 38) u79 79) u102 102)⟩,⟨⟨(R Z536 u12 12),Z5571,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z6986 u92 92),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,Z3034,Z4723⟩,⟨⟨Z998,(R (R Z5804 u38 38) u102 102),Z998,Z998⟩,⟨(R u45 Z2385 45),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3357,(R Z4886 u72 72)⟩,⟨⟨(R u93 Z1286 93),(R Z6058 u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2646,Z3661,(R (R (R Z5284 u38 38) u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5312 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1356 u92 92) u94 94),Z6146,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨(R u14 Z264 14),(R (R Z5478 u38 38) u102 102),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6568 u64 64) u128 128),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2958,Z4375⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5634,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u99 Z2232 99),Z7085,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R Z3074 u64 64),(R Z4798 u72 72)⟩,⟨⟨(R u93 Z1070 93),Z5849,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462,(R (R Z5203 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5358 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1406,Z6244,Z1406,Z1406⟩,(R Z2781 u102 102),Z3854⟩,⟨⟨Z354,Z5503,Z354,Z354⟩,⟨Z1837,(R (R Z6688 u64 64) u128 128),Z1837,Z1837⟩,Z2986,Z4563⟩,⟨⟨Z920,Z5696,Z920,Z920⟩,⟨(R u45 Z2300 45),Z7131,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3183,(R Z4825 u72 72)⟩,⟨⟨Z1140,(R Z5868 u112 112),Z1140,Z1140⟩,⟨(R u113 Z2549 113),Z7806,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3525,(R Z5229 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5399,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1493 93),(R Z6406 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u103 Z2819 103),Z3886⟩,⟨⟨(R u76 Z488 76),Z5550,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z6833 u92 92),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z3011,Z4667⟩,⟨⟨Z979,(R Z5781 u112 112),Z979,Z979⟩,⟨(R u109 Z2326 109),Z7324,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3320,(R Z4864 u72 72)⟩,⟨⟨(R u96 (R u88 Z1229 88) 96),Z6000,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u49 Z2590 49),Z3591,(R Z5271 u79 79)⟩⟩,⟨⟨⟨Z164,(R (R Z5434 u38 38) u102 102),Z164,Z164⟩,⟨(R u29 Z1567 29),(R Z6510 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2867,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨(R u76 Z547 76),Z5575,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z2136,(R (R Z7035 u64 64) u128 128),Z2136,Z2136⟩,Z3042,(R (R Z4774 u72 72) u79 79)⟩,⟨⟨Z1005,(R (R (R Z5808 u38 38) u102 102) u112 112),Z1005,Z1005⟩,⟨(R u45 Z2398 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3385,(R Z4891 u72 72)⟩,⟨⟨Z1307,Z6078,Z1307,Z1307⟩,Z2651,Z3729,(R Z5295 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18904 ok18904)
