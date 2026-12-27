import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s22673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109964249628744) (lf 90117) (lf 90117)) (node (lf 51129237020685) (lf 14362001484) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 90169885884436) (lf 680003) (lf 680003)) (lf 128108541542600)) (node (node (lf 1677860873) (lf 5829873772398985314328) (lf 1677860873) (lf 1677860873)) (node (lf 3825606665) (lf 738675560972320788) (lf 3825606665) (lf 3825606665)) (node (lf 51132727140421) (lf 129757942218856) (lf 51132727140421) (lf 51132727140421)) (lf 958521)) (node (node (lf 783713206245908614) (lf 954848888547278876) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 792729753094504590) (lf 882806692436803640) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1108007568553951382) (lf 8560226100085774745656) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473695)) (node (node (lf 117110136348821) (lf 1135001672419491884) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 8560117987306438590472) (lf 135801968418967) (lf 135801968418967)) (lf 1843297) (lf 3244399))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 138553498501216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276495052932) (lf 9076536757075279380502) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135037413930598572)) (node (node (lf 1006739467) (lf 95667712540696) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 891797948437413910) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 8560036937906308562980) (lf 1712209) (lf 1712209)) (lf 17249001695)) (node (node (lf 10035389090457605734408) (lf 9297933719155262193694) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 1062963871671484496) (lf 1466419) (lf 1466419)) (lf 794649) (lf 3506485)) (node (node (lf 87421443301523) (lf 11677581358) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 107761535320076) (lf 12416639157) (lf 12416639157)) (lf 1876163) (lf 3383707))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 1098963530357309448) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 127554489745446) (lf 57729796874311) (lf 57729796874311)) (lf 16309182643)) (node (node (lf 86321394720907) (lf 8265105198911463276568) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577741) (lf 16375570548) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 8781532974780047196196) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 936845489248239752) (lf 1134993975838097438) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 99517816152213) (lf 6124958618387998687240) (lf 99517816152213) (lf 99517816152213)) (lf 1663131) (lf 3260741)) (node (node (lf 7896026205551489900690) (lf 12080234548) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 103366039781530) (lf 8560172032700990390284) (lf 103366039781530) (lf 103366039781530)) (lf 6778560549) (lf 900827138327379996))) (node (node (node (lf 4764852231) (lf 100065222246416) (lf 4764852231) (lf 4764852231)) (node (lf 3288653861) (lf 1098963530625744908) (lf 3288653861) (lf 3288653861)) (node (lf 114912455614601) (lf 108864805060676) (lf 114912455614601) (lf 114912455614601)) (lf 1135041811574325428)) (node (node (lf 43433863553039) (lf 8264916049926136627228) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 828753601303609382) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 8707800042780114944038) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3457297)) (node (node (lf 83418980840616371656237074) (lf 8264961094718503436332) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772698647) (lf 6789140484234552836104) (lf 31339772698647) (lf 31339772698647)) (lf 16980353237) (lf 3277145)) (node (node (lf 101715094462613) (lf 123157516910646) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 6789140487533087719438) (lf 16980091053) (lf 16980091053)) (lf 7986798631) (lf 107213927055404)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086867532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 14227767374) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 17181081620) (lf 1728707) (lf 1728707)) (lf 7449976939)) (node (node (lf 110510650499207) (lf 711652309242986520) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940896786848186376) (lf 891797948303196180) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 59928551661581) (lf 134156257230956) (lf 59928551661581) (lf 59928551661581)) (lf 2072701)) (node (node (lf 26939175854093) (lf 10469621788) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071952929991475342) (lf 1071957876786708536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510272597) (lf 9076843020541638803512) (lf 6510272597) (lf 6510272597)) (lf 3326245)) (node (node (lf 7822230220957885309074) (lf 123156845821996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107986675685277846) (lf 1153049057083326472) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1153045214564942032) (lf 3277175))) (node (node (node (lf 872488965) (lf 684626313432203280) (lf 872488965) (lf 872488965)) (node (lf 122056462254222) (lf 698140414741495816) (lf 122056462254222) (lf 122056462254222)) (node (lf 98531217821732469624815622) (lf 107763145932836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1957999)) (node (node (lf 13624270987) (lf 8264961083723387158552) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 11007123492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412305) (lf 1153012775078117412) (lf 53331750412305) (lf 53331750412305)) (lf 17181884638)) (node (node (lf 97316511015049) (lf 9297942726354516951070) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308936883) (lf 1062977065811017832) (lf 16308936883) (lf 16308936883)) (lf 761931) (lf 3473719)) (node (node (lf 100615985504407) (lf 116559910174766) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717040857240) (lf 134149814779916) (lf 101717040857240) (lf 101717040857240)) (lf 1892547) (lf 107212048023568))) (node (node (node (lf 13221601413) (lf 774698305979777040) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682161262724) (lf 698139315498287116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 114361021104176) (lf 57729259986953) (lf 57729259986953)) (lf 8389566549)) (node (node (lf 95117487743109) (lf 138548666662936) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 792723704772952100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 8781695104366632828964) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 10134659219) (lf 123155906297886) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 90169080578056) (lf 101716973625493) (lf 101716973625493)) (lf 6510321741) (lf 3211591)) (node (node (lf 1253401) (lf 9298113875234985246772) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 90169483231246) (lf 8389107765) (lf 8389107765)) (lf 15638241445) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 954842291477512208) (lf 9597689991) (lf 9597689991)) (node (lf 3825606695) (lf 738675560569667598) (lf 3825606695) (lf 3825606695)) (node (lf 128106595131529) (lf 135253084520516) (lf 128106595131529) (lf 128106595131529)) (lf 16577880279)) (node (node (lf 81605370723245044590043142) (lf 95667980976156) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169870) (lf 1044926383417786406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 9003056034351061729318) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277079)) (node (node (lf 99516071190675) (lf 7896107278036934131756) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 1153011673687425032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1826911) (lf 3318163)) (node (node (lf 84122707067016) (lf 13422395464) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228243487) (lf 9002749776382260445198) (lf 4228243487) (lf 4228243487)) (lf 15638257863) (lf 900815593925050414)))) (node (node (node (node (lf 1335429) (lf 1335372) (lf 1335429) (lf 1335429)) (node (lf 990895282651873428) (lf 8265105231896812109908) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 108861718052886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071986469458493610)) (node (node (lf 110511187370117) (lf 9297870665461944008728) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 10403102742) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 17181818990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 114852565098911132447113276)) (node (node (lf 44533509398543) (lf 117658213859356) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288719377) (lf 1044942876092203076) (lf 3288719377) (lf 3288719377)) (node (lf 712777) (lf 8781713142954398154832) (lf 712777) (lf 712777)) (lf 3375405)) (node (node (lf 1237015) (lf 8264961095818015064110) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 6493893502061884063756) (lf 31339772813337) (lf 31339772813337)) (lf 140752589652176) (lf 3219847))) (node (node (node (lf 1409392645) (lf 5829873768000938803216) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 792718755695558664) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 129753378816036) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040911023)) (node (node (lf 24740957921293) (lf 10201169944) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 12349038648) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 9002803831672416895012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105597)) (node (node (lf 114908697043081) (lf 8264961087021922041886) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 1071986464089030764) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3473723)) (node (node (lf 118209782161559) (lf 9298167915131978907694) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 6493992581253686394892) (lf 417835) (lf 417835)) (lf 1925283) (lf 107212584878104))) (node (node (node (lf 7231862348606289805445) (lf 7822203192758487072784) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 792718755963994124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028805) (lf 134152230699056) (lf 7047028805) (lf 7047028805)) (lf 139104664576181)) (node (node (lf 702640716170477700) (lf 7822131141761518780444) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 891802896575283236) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1153052357497307172) (lf 1744981) (lf 1744981)) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 8264925065921484406828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 114358336749576) (lf 134702322458773) (lf 134702322458773)) (lf 8389369941) (lf 3457357)) (node (node (lf 1677910025) (lf 138550545711156) (lf 1677910025) (lf 1677910025)) (node (lf 1548469) (lf 114358739402766) (lf 1548469) (lf 1548469)) (lf 16443547845) (lf 107212987531294))) (node (node (node (lf 10134610055) (lf 1008885487811280912) (lf 10134610055) (lf 10134610055)) (node (lf 7046897703) (lf 882790748645785614) (lf 7046897703) (lf 7046897703)) (node (lf 8560226109437932765320) (lf 135253218738246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577650871)) (node (node (lf 96216999387271) (lf 9297969746852769595420) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221931) (lf 828759098861748272) (lf 131403519221931) (lf 131403519221931)) (node (lf 6376054855) (lf 8560118009296671146032) (lf 6376054855) (lf 6376054855)) (lf 3391773)) (node (node (lf 86321931657349) (lf 963864884029259820) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 8707610875103090622472) (lf 101717107957927) (lf 101717107957927)) (lf 6376054815) (lf 3514795)) (node (node (lf 237595) (lf 117661166649416) (lf 237595) (lf 237595)) (node (lf 17248493745) (lf 9002758783581515202574) (lf 17248493745) (lf 17248493745)) (lf 16040911015) (lf 1008901984982138926)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 138552693194836) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907571875973) (lf 6125057705276382412822) (lf 125907571875973) (lf 125907571875973)) (lf 110016824868412175078228012)) (node (node (lf 900803497552822404) (lf 8264916047727113371672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 747682760361295894) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 6494001601647080685604) (lf 52232238784527) (lf 52232238784527)) (lf 1153060609204125884)) (node (node (lf 44533509398537) (lf 774706002426953758) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524526737) (lf 1044943975603830854) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510256153) (lf 1153052362329145452) (lf 6510256153) (lf 6510256153)) (lf 3506479)) (node (node (lf 47832447049751) (lf 11677564974) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 8559955859918876213260) (lf 3825639449) (lf 3825639449)) (lf 106994141370981130044981282) (lf 3441021))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 936833943771676680) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 17181212708) (lf 44535120453701) (lf 44535120453701)) (lf 16577896691)) (node (node (lf 42334217805837) (lf 10201186328) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 15570526312) (lf 103915728511141) (lf 103915728511141)) (node (lf 15034097864) (lf 8707691955289546227748) (lf 15034097864) (lf 15034097864)) (lf 3187075)) (node (node (lf 936828446616682632) (lf 10603823134) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 6493884492663606050824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1827027) (lf 3547567)) (node (node (lf 118208171532423) (lf 7896107282434980642868) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 8707601870102859120652) (lf 1548443) (lf 1548443)) (lf 7047258181) (lf 963877532842246168))) (node (node (node (lf 2617319431) (lf 7822230214356251344912) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652258) (lf 936833944040112140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614661) (lf 127555697705016) (lf 114912455614661) (lf 114912455614661)) (lf 1135041812513980628)) (node (node (lf 1171471) (lf 6715389547731715719196) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 1071946881670430756) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 9002803832771928522790) (lf 64327135043605) (lf 64327135043605)) (lf 3211535)) (node (node (lf 29139004497941) (lf 7896017206044386557996) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 135249057988616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8389369885) (lf 3211601)) (node (node (lf 3825410069) (lf 12214452278) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 135249460641806) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 783720904101576748))) (node (node (node (lf 13355901063) (lf 9298113855443775946768) (lf 13355901063) (lf 13355901063)) (node (lf 7046832165) (lf 1071941932995690510) (lf 7046832165) (lf 7046832165)) (node (lf 5302231115) (lf 130855843250256) (lf 5302231115) (lf 5302231115)) (lf 974953)) (node (node (lf 6420178585566483398790) (lf 9297978754052024352796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 1044931880975925296) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426780905495) (lf 8781587024572645507120) (lf 65426780905495) (lf 65426780905495)) (lf 3522845)) (node (node (lf 117108257235077) (lf 954857684640317484) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 8560081958509419560968) (lf 135802102669479) (lf 135802102669479)) (lf 15101321375) (lf 3244397)) (node (node (lf 1269907) (lf 138546787237964) (lf 1269907) (lf 1269907)) (node (lf 17181409456) (lf 1153035863346249742) (lf 17181409456) (lf 17181409456)) (lf 1908841) (lf 12080930868))))) (node (node (node (node (node (lf 155653) (lf 109964249645128) (lf 155653) (lf 155653)) (node (lf 10478020865789331144716) (lf 1135024762163740748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 101165002326036) (lf 1614019) (lf 1614019)) (lf 128108541542600)) (node (node (lf 4899151881) (lf 702645109988229144) (lf 4899151881) (lf 4899151881)) (node (lf 7046897713) (lf 747682760227078164) (lf 7046897713) (lf 7046897713)) (node (lf 59928820162629) (lf 134155988795496) (lf 59928820162629) (lf 59928820162629)) (lf 860217)) (node (node (lf 783713206178758790) (lf 1008892084881031196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071953480082866342) (lf 891813891691561016) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1108003719927611542) (lf 9076734934150581715000) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490079)) (node (node (lf 117110136283269) (lf 8265096202707324796972) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 8707691939896383438856) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401457348688) (lf 3285391))) (node (node (node (lf 1597587) (lf 5756068777307456864272) (lf 1597587) (lf 1597587)) (node (lf 122606218043535) (lf 698134917183275016) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 91270471270436) (lf 1630279) (lf 1630279)) (lf 130307833233580)) (node (node (lf 9597722763) (lf 8264952076524132401176) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 1044920335768289302) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 8707610890496253411364) (lf 53331750412365) (lf 53331750412365)) (lf 17248936159)) (node (node (lf 79724190736521) (lf 7895990176750040891422) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 1071971070926241872) (lf 3691421747) (lf 3691421747)) (lf 598041) (lf 3359031)) (node (node (lf 100615582834835) (lf 1135002771931119662) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 114358605185036) (lf 101717107974297) (lf 101717107974297)) (lf 1876131) (lf 878288798419763216))) (node (node (node (lf 13221568645) (lf 9297870661063897497616) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 1107970729612066824) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 134151559610406) (lf 44535120453641) (lf 44535120453641)) (lf 1108019665060905138)) (node (node (lf 95117487743115) (lf 117657945423896) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 16510050422) (lf 130303739076749) (lf 130303739076749)) (node (lf 102158438002440724053245970) (lf 8560181053094384680996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3449251)) (node (node (lf 1543675923) (lf 116558836432926) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 6493893499862860808200) (lf 134702322573461) (lf 134702322573461)) (lf 999920077649821850) (lf 3293509)) (node (node (lf 7896026202252887867526) (lf 7896161325630509187124) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 8781587004781436207116) (lf 1548349) (lf 1548349)) (lf 15906709733) (lf 107212853313564))) (node (node (node (lf 2617434119) (lf 900799095546380304) (lf 2617434119) (lf 2617434119)) (node (lf 3825524773) (lf 698139315632504846) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147913) (lf 114362363281476) (lf 128106595147913) (lf 128106595147913)) (lf 2023543)) (node (node (lf 43433863667727) (lf 94568469331996) (lf 43433863667727) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 882796796832153638) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990909030104334484) (lf 8781587019075087368230) (lf 990909030104334484) (lf 990909030104334484)) (lf 3277077)) (node (node (lf 83418980840614172431630340) (lf 100067101294636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 8560027915313891016712) (lf 30239992635415) (lf 30239992635415)) (lf 14832803997) (lf 3359067)) (node (node (lf 101715094462601) (lf 9298167919530025418806) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 7305649321597894688782) (lf 16980091037) (lf 16980091037)) (lf 6912794663) (lf 107213927071788)))) (node (node (node (node (lf 1106053) (lf 116561319460940) (lf 1106053) (lf 1106053)) (node (lf 103914386137229) (lf 14362001486) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 7305649324896429572116) (lf 1613893) (lf 1613893)) (lf 16040960235)) (node (node (lf 110511187370119) (lf 7895918115857467949080) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 936833944576983060) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 135255768875116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 14020088513050675347516)) (node (node (lf 44531361898509) (lf 1134992876326469660) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 140749837656120) (lf 1450033) (lf 1450033)) (node (lf 712789) (lf 9003074058645175894072) (lf 712789) (lf 712789)) (lf 3260711)) (node (node (lf 7822230218758660702340) (lf 9298167914032467279916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 9003074032256896827400) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709958095056) (lf 3424633))) (node (node (node (lf 1409359877) (lf 7822104113566684741648) (lf 1409359877) (lf 1409359877)) (node (lf 999886538786652302) (lf 10402988040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821735768159698950) (lf 108862657576996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13503516619794991923246)) (node (node (lf 7453250302387237781643) (lf 100065759117336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 11141341222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 7231916400593078714404) (lf 53331750395977) (lf 53331750395977)) (lf 17181819102)) (node (node (lf 114908697059465) (lf 7822230222052832739358) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388627) (lf 1071984265065775208) (lf 12282388627) (lf 12282388627)) (lf 778315) (lf 3359035)) (node (node (lf 118208171548823) (lf 8265105211006091182126) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 135249326424076) (lf 499755) (lf 499755)) (lf 1892515) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 94567664025616) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 10403020812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 127555160834096) (lf 5436416069) (lf 5436416069)) (lf 8389566517)) (node (node (lf 95118293082253) (lf 6346391615862070296604) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 828752501791981604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 1153049058962374692) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 91268592222216) (lf 134702591025317) (lf 134702591025317)) (lf 8389402717) (lf 3227975)) (node (node (lf 13745439023113) (lf 117659824472116) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 91268994875406) (lf 4094009373) (lf 4094009373)) (lf 16443613413) (lf 1135014318951071772))) (node (node (node (lf 10134560903) (lf 9664299024) (lf 10134560903) (lf 10134560903)) (node (lf 3288653833) (lf 747682759824424974) (lf 3288653833) (lf 3288653833)) (node (lf 128107132035209) (lf 17181474884) (lf 128107132035209) (lf 128107132035209)) (lf 16577880247)) (node (node (lf 87420906365067) (lf 810733699934355484) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122137102) (lf 1062940781927301158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653250196) (lf 1153049059096592422) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375385)) (node (node (lf 117108257235091) (lf 109962706092076) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 6494001586253917896712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510338135) (lf 3375457)) (node (node (lf 101165338640532) (lf 963880277192065096) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685090993) (lf 1153011674090078222) (lf 12685090993) (lf 12685090993)) (lf 15638257831) (lf 95668450983982)))) (node (node (node (node (lf 1597573) (lf 117660831105102) (lf 1597573) (lf 1597573)) (node (lf 990895282651873420) (lf 117661971955796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 114359276273686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613)) (node (node (lf 110511187435657) (lf 774702703892070424) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 738672804676984854) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139599) (lf 135256305746036) (lf 44535523139599) (lf 44535523139599)) (lf 141304224719085)) (node (node (lf 26939175837705) (lf 123155772080156) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 1062957274601717828) (lf 3288702993) (lf 3288702993)) (node (lf 712729) (lf 9076897090125446414440) (lf 712729) (lf 712729)) (lf 3457325)) (node (node (lf 30238650343447) (lf 109962840309806) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 7674485122781442850828) (lf 3825655861) (lf 3825655861)) (lf 843877) (lf 3375485))) (node (node (node (lf 2483134469) (lf 6346382602065745772560) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 828747552714588168) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 130852890460196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407344877742)) (node (node (lf 42333143965709) (lf 954846689524039704) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 13154607172) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396576851988690042896) (lf 1153018272636338212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105569)) (node (node (lf 114910844559501) (lf 100066161770526) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987297813) (lf 1099009161364930670) (lf 64324987297813) (lf 64324987297813)) (lf 1810643) (lf 3506491)) (node (node (lf 100615985488019) (lf 138550143057966) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 7231862344203410636812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990851) (lf 107212584894488))) (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 828747552983023628) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899512329) (lf 135251742343216) (lf 4899512329) (lf 4899512329)) (lf 134706483601589)) (node (node (lf 774698310208405636) (lf 7895918118056491204636) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 891802894427799588) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433477) (lf 9076897052742051069988) (lf 7852433477) (lf 7852433477)) (lf 3244301)) (node (node (lf 1220629) (lf 95669054717996) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 127552476479496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241820701) (lf 3490125)) (node (node (lf 3825410071) (lf 109963377180726) (lf 3825410071) (lf 3825410071)) (node (lf 1548461) (lf 127552879132686) (lf 1548461) (lf 1548461)) (lf 16443547813) (lf 107212987547678))) (node (node (node (lf 11208351879) (lf 9664315408) (lf 11208351879) (lf 11208351879)) (node (lf 7046750217) (lf 891797947900542990) (lf 7046750217) (lf 7046750217)) (node (lf 1044945627757707400) (lf 17181491270) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1112522164304265398)) (node (node (lf 96217938927759) (lf 7822239228152575868956) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 882802294390292528) (lf 97318524477583) (lf 97318524477583)) (node (lf 7986667591) (lf 8707691961886615994416) (lf 7986667591) (lf 7986667591)) (lf 3440925)) (node (node (lf 99516339658901) (lf 1008900880974053420) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 9002758780282980319240) (lf 101717107957911) (lf 101717107957911)) (lf 6375989279) (lf 3539297)) (node (node (lf 253979) (lf 123158724870216) (lf 253979) (lf 253979)) (node (lf 12617973936) (lf 7674638246268285353998) (lf 12617973936) (lf 12617973936)) (lf 16577781959) (lf 1008913530592428078)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 123159664394326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026937276696404162) (lf 7231862349700968775702) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 139104127639725)) (node (node (lf 900803498022609030) (lf 94568200896536) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 792718756635082774) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 6789149506826970382372) (lf 61028331806735) (lf 61028331806735)) (lf 1153060608667254972)) (node (node (lf 10035244958226898321416) (lf 774706002561171486) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879702673) (lf 1071965573368102982) (lf 11879702673) (lf 11879702673)) (node (lf 696393) (lf 1153056760912593012) (lf 696393) (lf 696393)) (lf 3326257)) (node (node (lf 84023517438318590189256710) (lf 954858784151945262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466997) (lf 90169349013516) (lf 466997) (lf 466997)) (lf 1892581) (lf 3473789))) (node (node (node (lf 4630814725) (lf 9297861653864642740240) (lf 4630814725) (lf 4630814725)) (node (lf 3557138469) (lf 1044920334828765192) (lf 3557138469) (lf 3557138469)) (node (lf 4899528773) (lf 96768163708966) (lf 4899528773) (lf 4899528773)) (lf 16443662515)) (node (node (lf 81000833945388945089052676) (lf 1134990677303214104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 15838961772) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027391120) (lf 7305793448880598712356) (lf 14027391120) (lf 14027391120)) (lf 3195139)) (node (node (lf 7674638247921714299016) (lf 963857187447881758) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973740197) (lf 8559919828922833928200) (lf 101716973740197) (lf 101716973740197)) (lf 1827019) (lf 3178821)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 6494001588452941152268) (lf 1466539) (lf 1466539)) (lf 7315693637) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583015338118) (lf 1044920335097200652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 129754720993336) (lf 128106595147973) (lf 128106595147973)) (lf 1135041812513980596)) (node (node (lf 17043571204107) (lf 774704902915325980) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049810471) (lf 1098968479434702884) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726246480931749908) (lf 1153018272770555942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244303)) (node (node (lf 46731190542357) (lf 98967589650476) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 17180983304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101305045) (lf 3244369)) (node (node (lf 3825410057) (lf 116560447045686) (lf 3825410057) (lf 3825410057)) (node (lf 12685058205) (lf 17181032462) (lf 12685058205) (lf 12685058205)) (lf 7449927751) (lf 878297596391964716))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (node (lf 3825508361) (lf 140747891392526) (lf 3825508361) (lf 3825508361)) (node (lf 128656485138570) (lf 134154378182736) (lf 128656485138570) (lf 128656485138570)) (lf 7986815033)) (node (node (lf 711647915559436422) (lf 900805692481929244) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384971431) (lf 1062946279485440048) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 1153035865627951152) (lf 135804116066455) (lf 135804116066455)) (lf 3359007)) (node (node (lf 117110136316053) (lf 963864884029276204) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 8707655911099364409352) (lf 135802102669463) (lf 135802102669463)) (lf 1827031) (lf 3309933)) (node (node (lf 1269899) (lf 963886874261880908) (lf 1269899) (lf 1269899)) (node (lf 17181376688) (lf 1153051256509267982) (lf 17181376688) (lf 17181376688)) (lf 860233) (lf 1008913531129298998))))) (node (node (node (node (node (lf 90119) (lf 13423370312) (lf 90119) (lf 90119)) (node (lf 10478164998020038606868) (lf 15033172044) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 134150351650836) (lf 1630403) (lf 1630403)) (lf 15638249672)) (node (node (lf 79791760533807327459983364) (lf 85772107743256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046832137) (lf 792718756500865044) (lf 7046832137) (lf 7046832137)) (node (lf 44535388872717) (lf 135255500439656) (lf 44535388872717) (lf 44535388872717)) (lf 1693418338862825528)) (node (node (lf 1187857) (lf 10469605404) (lf 1187857) (lf 1187857)) (node (lf 1071953480082866318) (lf 936849887965347896) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1108007568553853078) (lf 8707908139066776682552) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522847)) (node (node (lf 6641530511650192507012) (lf 116559775957036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 828762948696850582) (lf 8560226073697495678984) (lf 828762948696850582) (lf 828762948696850582)) (lf 141302345490641) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 5829855753602429288464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87421510402190) (lf 698136016694919176) (lf 87421510402190) (lf 87421510402190)) (node (lf 98530627489893313900199942) (lf 96768029491236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 138554371817644)) (node (node (lf 11476770955) (lf 98966247473176) (lf 11476770955) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 1071941933532561430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523155985) (lf 9002758795676143108132) (lf 44535523155985) (lf 44535523155985)) (lf 140753999085790)) (node (node (lf 97316511015053) (lf 8264925058224903012382) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282405043) (lf 1098992668690514000) (lf 12282405043) (lf 12282405043)) (lf 12691792315561036808216) (lf 3408183)) (node (node (lf 118207768879251) (lf 7896161322331974303790) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 127552744914956) (lf 12416639129) (lf 12416639129)) (lf 1925351) (lf 878297594512916496))) (node (node (node (lf 10000375941) (lf 6641602564839673528336) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049378) (lf 140747891343368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047028807) (lf 135251071254566) (lf 7047028807) (lf 7047028807)) (lf 2007157)) (node (node (lf 95118293049483) (lf 123155503644696) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 2097307) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 9076689887159191650340) (lf 14430150867) (lf 14430150867)) (lf 3514795)) (node (node (lf 3422724115) (lf 9298113863140357341214) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 81372987424776) (lf 103916265447589) (lf 103916265447589)) (lf 1810525) (lf 3342661)) (node (node (lf 7896026205551489900678) (lf 8265096207105371308084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 8707908114877520871436) (lf 4094074925) (lf 4094074925)) (lf 16443580645) (lf 954870333855924252))) (node (node (node (lf 4764917767) (lf 109960827043856) (lf 4764917767) (lf 4764917767)) (node (lf 2617548809) (lf 698140415144149006) (lf 2617548809) (lf 2617548809)) (node (lf 128107132035269) (lf 127556503011396) (lf 128107132035269) (lf 128107132035269)) (lf 7986667575)) (node (node (lf 81604190059559036492267526) (lf 9297933718055750565916) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 891803996086911014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269653364884) (lf 1153035864956862502) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326229)) (node (node (lf 83418980840616371656237060) (lf 9297978762848117375020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424633159703) (lf 8707601867903835865096) (lf 65424633159703) (lf 65424633159703)) (lf 16980353181) (lf 3391835)) (node (node (lf 101715094446217) (lf 138550679928886) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 8560027918612425900046) (lf 4228309039) (lf 4228309039)) (lf 16040927463) (lf 11544059948)))) (node (node (node (node (lf 1138821) (lf 117660831105100) (lf 1138821) (lf 1138821)) (node (lf 846763051944411276) (lf 15033172046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 1153055654958497812) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059)) (node (node (lf 84122371432581) (lf 8264852997332330070040) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 1044920335634071572) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 17181802604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 14020088513050675216444)) (node (node (lf 26939175854089) (lf 116558702215196) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 891820488761327684) (lf 3288719405) (lf 3288719405)) (node (lf 794711) (lf 9076897063737167347768) (lf 794711) (lf 794711)) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 138550008840236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 78074720927756) (lf 1515577) (lf 1515577)) (lf 140752589668572) (lf 3449251))) (node (node (node (lf 2483101701) (lf 7895891089861657165840) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 738675560167014408) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 114360215797796) (lf 118210990497927) (lf 118210990497927)) (lf 1648378493358686254)) (node (node (lf 1155085) (lf 9297978751853001097240) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 11812429872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395921) (lf 8560081973902582349860) (lf 53331750395921) (lf 53331750395921)) (lf 16510730462)) (node (node (lf 114910844559503) (lf 98966650126366) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308953267) (lf 1108013062084804712) (lf 16308953267) (lf 16308953267)) (lf 1007711) (lf 3391803)) (node (node (lf 100615582834823) (lf 117659421818926) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 17181016076) (lf 516147) (lf 516147)) (lf 1990891) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 9297933711458680799248) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 738675560435449868) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 129754184122416) (lf 57729796874309) (lf 57729796874309)) (lf 7852433461)) (node (node (lf 95118293049477) (lf 711654508132024348) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 882795697320525860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 9003074047650059616292) (lf 16309182611) (lf 16309182611)) (lf 3227913)) (node (node (lf 12013723795) (lf 783720898263105580) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 96766150443016) (lf 134702591025301) (lf 134702591025301)) (lf 6510321693) (lf 3260743)) (node (node (lf 1677910037) (lf 123157382692916) (lf 1677910037) (lf 1677910037)) (node (lf 8389107757) (lf 96766553096206) (lf 8389107757) (lf 8389107757)) (lf 15906676933) (lf 878296495940796446))) (node (node (node (lf 11208302727) (lf 1134986279256686608) (lf 11208302727) (lf 11208302727)) (node (lf 7046832167) (lf 792718756098211854) (lf 7046832167) (lf 7046832167)) (node (lf 1044949476249747652) (lf 114362497499206) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577781975)) (node (node (lf 96216999387275) (lf 7896017197248293535772) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510375) (lf 1071947981182058534) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 9003074048749571244070) (lf 1761367) (lf 1761367)) (lf 3408153)) (node (node (lf 99516339626131) (lf 94563235102764) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 6789149491433807593480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6510338127) (lf 3408225)) (node (node (lf 101165338640520) (lf 13422411848) (lf 101165338640520) (lf 101165338640520)) (node (lf 17248526521) (lf 6494001589552452780046) (lf 17248526521) (lf 17248526521)) (lf 16577847527) (lf 95668451000366)))) (node (node (node (node (lf 1138823) (lf 1335374) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 135249997512726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68726792233005)) (node (node (lf 684626317392527492) (lf 774702704026288152) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452171) (lf 738675561106538518) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 17181868148) (lf 61028331806791) (lf 61028331806791)) (lf 141304224719069)) (node (node (lf 44531361882121) (lf 9298167905236374257692) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369121227842879504) (lf 1071964473856475204) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510256201) (lf 1153055660595642472) (lf 6510256201) (lf 6510256201)) (lf 3359023)) (node (node (lf 47830836387863) (lf 954858784151928878) (lf 47830836387863) (lf 47830836387863)) (node (lf 466999) (lf 1152999579327774732) (lf 466999) (lf 466999)) (lf 876645) (lf 3391869))) (node (node (node (lf 4630618117) (lf 6420169578360718196752) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 882790748243132424) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 134151425392676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1990771)) (node (node (lf 42334217707533) (lf 963853888912998424) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 13288824902) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 7305739405685070168100) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249050849)) (node (node (lf 114910844559497) (lf 109961766567966) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337380) (lf 5460866824533992112136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1810635) (lf 3522875)) (node (node (lf 118208171532435) (lf 100067638165556) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 7305649320498383061004) (lf 1548467) (lf 1548467)) (lf 1990819) (lf 954852741401444376))) (node (node (node (lf 1006706695) (lf 9297942718657935556624) (lf 1006706695) (lf 1006706695)) (node (lf 127005338427527) (lf 882790748511567884) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047094345) (lf 17181311024) (lf 7047094345) (lf 7047094345)) (lf 139104664330421)) (node (node (lf 774704907479523466) (lf 86871887822876) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026184060967) (lf 1044925283906158628) (lf 61026184060967) (lf 61026184060967)) (node (lf 5704818709) (lf 7674638259462424887334) (lf 5704818709) (lf 5704818709)) (lf 3293453)) (node (node (lf 15944596496403) (lf 810742496027377708) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 129751499767816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389369933) (lf 3359055)) (node (node (lf 31337759285257) (lf 12214435894) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548445) (lf 130851414065166) (lf 1548445) (lf 1548445)) (lf 15369543845) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 1134986279256702992) (lf 13355835527) (lf 13355835527)) (node (lf 3825606693) (lf 936833944174329870) (lf 3825606693) (lf 3825606693)) (node (lf 1044949476249747592) (lf 127557308317776) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7986913385)) (node (node (lf 96217938911371) (lf 8264961085922410414108) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 891809493645049904) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839052823) (lf 9076626843361478115376) (lf 5839052823) (lf 5839052823)) (lf 3473693)) (node (node (lf 117108525703317) (lf 11543347244) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 1153012773199069192) (lf 135802102669491) (lf 135802102669491)) (lf 15101321431) (lf 3162467)) (node (node (lf 1286299) (lf 138551887888456) (lf 1286299) (lf 1286299)) (node (lf 140750106329264) (lf 8707800029585975410702) (lf 140750106329264) (lf 140750106329264)) (lf 16577781927) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 15033983072) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 9298167937122211463254) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026930679425286276) (lf 8707601875600417259542) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 139104127590573)) (node (node (lf 900803498022609028) (lf 7895990173451506008088) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055082509) (lf 828747553654112278) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197523471) (lf 7231871364596804927524) (lf 61028197523471) (lf 61028197523471)) (lf 1139544861982818492)) (node (node (lf 10035389090457605750796) (lf 7822194193255813709854) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686289) (lf 1098987171132375110) (lf 11879686289) (lf 11879686289)) (lf 696345) (lf 3391797)) (node (node (lf 84023517546404981246148614) (lf 963865983540903982) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 96766418878476) (lf 3825639449) (lf 3825639449)) (lf 1925349) (lf 3506557))) (node (node (node (lf 9463472261) (lf 6346391609265000529936) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 1062934733338279944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 101166210285606) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275)) (node (node (lf 81000834017446539126980612) (lf 7896161310237346398232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 15973179502) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034097808) (lf 8560172045895129923620) (lf 15034097808) (lf 15034097808)) (lf 3219847)) (node (node (lf 936845489248256140) (lf 1008893184392675358) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740181) (lf 78074452492296) (lf 101716973740181) (lf 101716973740181)) (lf 1826971) (lf 3195205)) (node (node (lf 6715326495144419672198) (lf 963869282075770932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 7674593209172499939340) (lf 1466523) (lf 1466523)) (lf 7315693605) (lf 1135014318682636312))) (node (node (node (lf 1543626759) (lf 9297969740255699828752) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981061849222) (lf 1062934733606715404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 134152767569976) (lf 110514274869385) (lf 110514274869385)) (lf 1135041812513849524)) (node (node (lf 25840603766799) (lf 774704903049543708) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 1107975678689460260) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007206549) (lf 8560118003799113007142) (lf 134705007206549) (lf 134705007206549)) (lf 3375377)) (node (node (lf 46732801155093) (lf 819749695282135084) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 6125057697579801018376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980386013) (lf 3342675)) (node (node (lf 10330428896601853558792) (lf 9298113876334496874550) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091061) (lf 6125057700878335901710) (lf 16980091061) (lf 16980091061)) (lf 7449927719) (lf 94563100622883))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897701) (lf 698140415546802196) (lf 7046897701) (lf 7046897701)) (node (lf 44535388921925) (lf 135253889826896) (lf 44535388921925) (lf 44535388921925)) (lf 974905)) (node (node (lf 783705509597364358) (lf 109961632350236) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971407) (lf 1071953478740197424) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951430) (lf 9076843016143592292400) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408159)) (node (node (lf 99516339626117) (lf 1008900880974069804) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 9002803816279254106120) (lf 100617327796375) (lf 100617327796375)) (lf 14967038111) (lf 3342701)) (node (node (lf 1286173) (lf 14227767372) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 82473304375316) (lf 565315) (lf 565315)) (lf 128108541542600) (lf 12215148598))))) (node (node (node (node (node (lf 155659) (lf 10939383884) (lf 155659) (lf 155659)) (node (lf 10478164998020038606860) (lf 16912449612) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 135249863294996) (lf 1663171) (lf 1663171)) (lf 15638233288)) (node (node (lf 84122371432583) (lf 9297861658262689251352) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897673) (lf 828747553519894548) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162573) (lf 17181769832) (lf 59928820162573) (lf 59928820162573)) (lf 1024123)) (node (node (lf 9346855575561) (lf 1134992876326453276) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071953480082833550) (lf 1044936279022436408) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076798001593970114710) (lf 9003056044246666379320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 7822122132367603810436) (lf 117659287601196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107986675685277862) (lf 8707908112678497615880) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 141302345474257) (lf 3252619))) (node (node (node (lf 1089541) (lf 6420151563962208682000) (lf 1089541) (lf 1089541)) (node (lf 122056462254230) (lf 698139315229851656) (lf 122056462254230) (lf 122056462254230)) (node (lf 98531217785703672605851654) (lf 101166076067876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 138554371768492)) (node (node (lf 11476787339) (lf 9297969744653746339864) (lf 11476787339) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 1098963531296833558) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750412361) (lf 9076545771971115532324) (lf 53331750412361) (lf 53331750412361)) (lf 17181884654)) (node (node (lf 114908697059469) (lf 95668115193886) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170899) (lf 1107999867945271376) (lf 12148170899) (lf 12148170899)) (lf 778333) (lf 3424567)) (node (node (lf 87421443301511) (lf 8265096203806836424750) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 129751768203276) (lf 12416622745) (lf 12416622745)) (lf 1990887) (lf 107212048007184))) (node (node (node (lf 11074117765) (lf 774698305845559312) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 698136016963354636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 17181229094) (lf 4899528713) (lf 4899528713)) (lf 8389566579)) (node (node (lf 86321394720901) (lf 9298167903037351002136) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 747687708499165220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309199059) (lf 8707908128071660404772) (lf 16309199059) (lf 16309199059)) (lf 3547567)) (node (node (lf 5570207763) (lf 117658348077086) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 82472499068936) (lf 103916265447573) (lf 103916265447573)) (lf 6510321749) (lf 3162439)) (node (node (lf 7896026205551422750854) (lf 116560312827956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 1153052355886694412) (lf 4094074909) (lf 4094074909)) (lf 15638241477) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 79170072313872) (lf 4765048839) (lf 4765048839)) (node (lf 7046750245) (lf 10403037198) (lf 7046750245) (lf 7046750245)) (node (lf 114912455598217) (lf 129755526299716) (lf 114912455598217) (lf 114912455598217)) (lf 13798700558169410289718)) (node (node (lf 81605370723237347941498886) (lf 8264925057125391384604) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957880799342247591950) (lf 936839992360697894) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1098995421161226388) (lf 8707908129171172032550) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162391)) (node (node (lf 86321931657363) (lf 900814488574951468) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 9002749773083725561864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1135030266232471708) (lf 3490139)) (node (node (lf 828746454143238280) (lf 109956397891656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 8781388847497343172622) (lf 4228309023) (lf 4228309023)) (lf 16577798375) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 622627) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 16912449614) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 90170020102166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943787)) (node (node (lf 110510650499205) (lf 86871619387416) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745468587) (lf 1071941933398343700) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 135255903092846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 14020088513050138345532)) (node (node (lf 44531361898505) (lf 9298113862040845713436) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 936856485035114564) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510272537) (lf 9076843033735778336848) (lf 6510272537) (lf 6510272537)) (lf 3375401)) (node (node (lf 7822230220957885309060) (lf 98967723868206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655861) (lf 6051171644292049518604) (lf 3825655861) (lf 3825655861)) (lf 140752589668560) (lf 3187075))) (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 747682759421771784) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 127554355527716) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040943791)) (node (node (lf 24740957888523) (lf 109961363914776) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390292645) (lf 12349300792) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 8707655926492527198244) (lf 53331750363153) (lf 53331750363153)) (lf 17249050849)) (node (node (lf 97316510998665) (lf 9297969747952281223198) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 140753058881640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 104576584825608356753915930) (lf 3440955)) (node (node (lf 118207768879239) (lf 123156980039726) (lf 118207768879239) (lf 118207768879239)) (node (lf 516139) (lf 6125057699778824273932) (lf 516139) (lf 516139)) (lf 1925315) (lf 878287699444989976))) (node (node (node (lf 13221798021) (lf 783705505234534416) (lf 13221798021) (lf 13221798021)) (node (lf 3691372583) (lf 747682759690207244) (lf 3691372583) (lf 3691372583)) (node (lf 44535120437257) (lf 130853695766576) (lf 44535120437257) (lf 44535120437257)) (lf 68727329169461)) (node (node (lf 6346382602072256233604) (lf 711654508266242076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 891802890870751259) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8929188018558074372242) (lf 9076870031144286797860) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3326217)) (node (node (lf 14161207443) (lf 783720898397323308) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 101164197019656) (lf 134702859460757) (lf 134702859460757)) (lf 6241820749) (lf 3342663)) (node (node (lf 31337759301641) (lf 9298167918430513791028) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 101164599672846) (lf 8389107741) (lf 8389107741)) (lf 15906676901) (lf 878297595452440606))) (node (node (node (lf 13355786375) (lf 963849490866487312) (lf 13355786375) (lf 13355786375)) (node (lf 3825524745) (lf 828747553117241358) (lf 3825524745) (lf 3825524745)) (node (lf 936859236700815496) (lf 127556637229126) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577781943)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510351) (lf 1107976778201088038) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151175) (lf 9076897053841562697766) (lf 5839151175) (lf 5839151175)) (lf 3375389)) (node (node (lf 117108525670547) (lf 954857684640301100) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 8560036922513145774088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510338079) (lf 3490145)) (node (node (lf 101165338624136) (lf 116561655005256) (lf 101165338624136) (lf 101165338624136)) (node (lf 17248526513) (lf 7674593210272011567118) (lf 17248526513) (lf 17248526513)) (lf 16040911047) (lf 107214061289518)))) (node (node (node (node (lf 1204359) (lf 1597518) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 9298167936022699835476) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 17181098006) (lf 125908377215173) (lf 125908377215173)) (lf 13429720636300764741676)) (node (node (lf 900799099506311300) (lf 7822194189957278826520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 738672810515529750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 17181884534) (lf 44535523106831) (lf 44535523106831)) (lf 1153060609204256956)) (node (node (lf 44533509398541) (lf 138548935098396) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879702701) (lf 936857584546742342) (lf 11879702701) (lf 11879702701)) (node (lf 794709) (lf 1153056760107286632) (lf 794709) (lf 794709)) (lf 3457327)) (node (node (lf 47832447000599) (lf 963865983540887598) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 6789068428839538032652) (lf 3825655833) (lf 3825655833)) (lf 843811) (lf 3416479))) (node (node (node (lf 2483200005) (lf 6641530507245635469328) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 891797947497889800) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 135250937036836) (lf 1646665) (lf 1646665)) (lf 7986913395)) (node (node (lf 42333143932933) (lf 1008889885857792024) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 13959913552) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 8560118002699601379364) (lf 123709085524113) (lf 123709085524113)) (lf 3162371)) (node (node (lf 792713258540826760) (lf 963857187447865374) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593337364) (lf 76974940848136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810587) (lf 3350935)) (node (node (lf 100615985488007) (lf 900818886621462580) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 8560027917512914272268) (lf 1548459) (lf 1548459)) (lf 8929278100447367282850) (lf 954870333587488792))) (node (node (node (lf 1543577607) (lf 810727102864588816) (lf 1543577607) (lf 1543577607)) (node (lf 819750800901554310) (lf 891797947766325260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416009) (lf 114361557975096) (lf 5436416009) (lf 5436416009)) (lf 134705544077493)) (node (node (lf 774704907479523460) (lf 9297870667660967264284) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026184060943) (lf 1062939682415673380) (lf 61026184060943) (lf 61026184060943)) (node (lf 7852433429) (lf 8560081975002093977638) (lf 7852433429) (lf 7852433429)) (lf 3162383)) (node (node (lf 46731190509587) (lf 7822230229749414133804) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 134149546344456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6241755165) (lf 3178833)) (node (node (lf 1677893641) (lf 1008906378532208694) (lf 1677893641) (lf 1677893641)) (node (lf 2072765) (lf 134149948997646) (lf 2072765) (lf 2072765)) (lf 7047274567) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (node (lf 3288637449) (lf 1044920335231418382) (lf 3288637449) (lf 3288637449)) (node (lf 1044949476249731208) (lf 129756331606096) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 974965)) (node (node (lf 96217938911367) (lf 100066027552796) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 936845489918836784) (lf 131403519221903) (lf 131403519221903)) (node (lf 7986667543) (lf 8560226095687728234544) (lf 7986667543) (lf 7986667543)) (lf 3490077)) (node (node (lf 99516071190661) (lf 1135001672419475500) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 7674638242969750470664) (lf 101717107859607) (lf 101717107859607)) (lf 1843423) (lf 3178861)) (node (node (lf 1302683) (lf 639052) (lf 1302683) (lf 1302683)) (node (lf 17181409464) (lf 8781587005880947834894) (lf 17181409464) (lf 17181409464)) (lf 15503777959) (lf 13087653934)))) (node (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 138552827412566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 9002749780780306956310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 138554371817700)) (node (node (lf 1138699) (lf 8264925054926368129048) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 882790749182656534) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 7305658340891777351716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17249001711)) (node (node (lf 10035389090457605750792) (lf 94568603549726) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318457409680) (lf 1044949473161969744) (lf 97318457409680) (lf 97318457409680)) (lf 794697) (lf 3424565)) (node (node (lf 84023517546408279848181766) (lf 1008901980485697582) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 466969) (lf 101164465455116) (lf 466969) (lf 466969)) (lf 1990885) (lf 3539325))) (node (node (node (lf 10000343173) (lf 711647911062257680) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 1071941932593037320) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416071) (lf 114360350015526) (lf 5436416071) (lf 5436416071)) (lf 16577880243)) (node (node (lf 81000834017453136398098436) (lf 116558433779736) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 16375832692) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329702032) (lf 8707745998485074772004) (lf 123159329702032) (lf 123159329702032)) (lf 3326211)) (node (node (lf 936845489248256136) (lf 10603839518) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025331) (lf 6051171642093026263048) (lf 134702591025331) (lf 134702591025331)) (lf 1728667) (lf 3227973)) (node (node (lf 7895918115861830975622) (lf 12080218164) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1400987) (lf 8560081960708442816524) (lf 1400987) (lf 1400987)) (lf 7852564549) (lf 783715955829489692))) (node (node (node (lf 2617368583) (lf 819734302119346192) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1071941932861472780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 135252279214136) (lf 128107132035271) (lf 128107132035271)) (lf 1103514964915290292)) (node (node (lf 43432789811215) (lf 7895981168451274506268) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585063) (lf 792724804284579878) (lf 61027123585063) (lf 61027123585063)) (node (lf 134704470204565) (lf 8707691956389057855526) (lf 134704470204565) (lf 134704470204565)) (lf 3408145)) (node (node (lf 46732801187861) (lf 7822239236948668891180) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 6493992579054663139336) (lf 1499191) (lf 1499191)) (lf 15101304989) (lf 3391829)) (node (node (lf 84122774184073) (lf 117659958689846) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 6493992582353198022670) (lf 12684992669) (lf 12684992669)) (lf 7986798663) (lf 94568939356204))) (node (node (node (lf 1122313) (lf 138548129792016) (lf 1122313) (lf 1122313)) (node (lf 7046733833) (lf 10403086356) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710789) (lf 17181573200) (lf 59928551710789) (lf 59928551710789)) (lf 958569)) (node (node (lf 783713206245908618) (lf 85767142080540) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384938639) (lf 1107982275759226928) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917328870719638) (lf 1153049059767681072) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440927)) (node (node (lf 117108525670533) (lf 11543363628) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 1153018270757289992) (lf 135801968418983) (lf 135801968418983)) (lf 1826975) (lf 3162479)) (node (node (lf 33537050976269) (lf 1135023662652096588) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 6051207677487115059220) (lf 581699) (lf 581699)) (lf 15638249700) (lf 109956263641123))))))
set_option maxRecDepth 524288 in
private def p22673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3802726c03909aa050c209819d0e761b9e3c786e69c97100c024841c9c931274315434785de0f0219ec347067a0f02723c6090c2d391631f83c09c870bcc6d64e418b5216ac0124e3f86e60f0271ec57b0d5538ee0f083a88bbf016c2ef4e398c760f021bfc37f078138de2e18e249c6b08cc12e4e338bd2116c7004e318146049407e4e2f8b3e17fa716c5c30bfd38ae30586229c530de412e4e278c1618ca6d3c1e11b4d38962f385fe9c47170c70f4e218c721a4c32c4dd98de21bf239ecdd90e791a56017850489bb137434a86589c3f17ac2ff4e1d8bd636ba70dc57f0d51177e1ff85df09e610a270cc2f51b590afe2bf86bc85630afc15883c09c2f35f43a44e158ce617b40c7450587fa16fc26984128a07140c29c85048df701ec37d4e13898a1402708c4d508250406201810083370ffc214819b0dd21d32707c5df09f210a2706c03d024637ba705c6590652189a36dc7870db53826007800b03791ba63c186e886bb01d4218435986ba0ed41ac4e078ab6162e2ba858a9af701ec6bd4e05835615f42804e0388ca38062e385fc980700f404a801501a507160ed81d7180507060e28017038137fe6ff8e01185e09ec62c4e0184fe0a1c6134dff96a62d3c13e8b488cc308c402382428cbb156c2c546278cc2167c32e46258c4e167431242a98d0e155405a8db10c2a0aa43cd87138f0a1c4a125c5d5049537f605180ce9bf718e42e8865a9bf30dd41e04df78aee162a6fac149037d240e05a89029be705240c54df1814603f26f7c0a301a537b66a983c10c7e0cba12fc5f504bd37ae359858e9bd303f414880a30599363e201855b084116461e983f8844f363c113458f8b2214c42c7473587661ce439a47278f1a1c9a109c1f50425379e05180d0898f131c3214cf5814603ea678ccf519e1379611a829100492c9633a8b249bc700642db4de18bc6109a6efc5f10c65109e1ff84269a1b19fc3418d0c9bbb0ffc03384289bb70c941e04879846617c42db485d8be201b412d485990f22174324885890f3192c32688789bb31e443654dd79b9e1d5a3a3c7470f1e1b226eac017003a03ea6e9c28f060137462f285fe8f1712a45054707845a1c1c11e46c38d861e2a208c3fd0821373e3c787469b9b37346e78c4104c230ba6e7c27904da308a6e6cc251896099c61d468b8d0e0f243454dcb8bca17f26e4c33f0781371e5618679157137161fe85b9089a10426e1c6331b830a3c1e042b385660f026dfc28f014e03e26decdbd022e04245e84dbd971a04445d14dbb8caa1a626dcc149030d035e2bf86aa81ab035400680d69b6f15ec33886a89b6b07cc1f38193043936ce0f983e901c6087a6d8c3cd0c2a1a3a35ec1f7044d14a62bb86b30d5217b41eb855d0d36182c0c4418f8aee063a248c28f062e0c12246c48d0a5212420c7c6b30d55062634c869b0c72172c2db40bb8312003c0c74007800e000c24280ba813b08c402085d30696092204dc09d0016026a35dc0090d7a1aea21ac079086933f618b8d56886b101427d85f3086933c6678867d19f933d6341867919e9106e2e3841a9b5f08cc1bb825c9b5b08cc2f5825a9b5717142ff4da9865a0f02687c325070d340e026818a9a03343c68086791a05343e341867d1a1d369e0a481c29b4b100c118804f0049368e22d8d968eff1e3c3bf4a7994f2150a6d0c5d5009e10723a1c7690e85367e31c86729b2f17a43b9470982960f02360c6c10e111b9636086e4815707ec05547618f061d82217c405085d1dce20284308e0b17bc2fb83028df710146cb46c78e0a160c363877282ff05fc37d4d9d8ed6160a6cdc25f0be236662fa86ac9b2f17dc2184d958bea09726c9c14d037936460a481bc8def157c37b417f8f421daa0b7c17f02de00920bcc16b02f20092108c5630421363e0a683c09b1b17cc6c5c405086936266bb85829b0f10142fb84349b0b08cc2fb825e9b070f541fc4d818e7e1b4e3c386d29aff1acc5024d7583ea35d23aac7a10ea91b8e3c186e28ef31e1c3bc4d7d8f221cf26bdc5f704b935e6378876c9aef1e543b64d6d83ea35b26bac3d504251c1e3a187690e0d35ce1e98d509ae31c7c3c686f29adb15946b64d6f83ee07ec07d4d6d87c6084a6b5c64b07921a326b4c71f0f1a1e626b3c28f060535962f385fc8c0f19fc3408c588c0b18142cd86069ac731743418c829ac30e6c11d8c269abf1b143ce4d5d815a184c6a84d5b81022d326acc7951a99355e1e983f29a9b0f1c6a64d55874e349a6a9c235046e0f026a8c28f059534d63438d349a9f01c407d4d4d8d0e1564325868c8de31e5c3784d4b8a3a27ba38ec7970e39352620384090a85351e19183369a8b0cec69f4d4382a619142724d41864a34fe14783d9078134f60f88559040934ee1ed81731a3d34e617483b106d534de191836a9a6b1564346477582f607ba35cc1f70352089a20fc5c50bf904062e8841e81ff03fc00a81008b331ae43ba85989a6706b40f647178f0a1c5a38ac7a10e2934c60a48024845307dc1144d2f898a13923cac7970f2934b603480fa9a571e8437d47038ee21c0a694c0ad0595349e1e883f29a4b0f6416346f787be084a362c6c50ded047608e86df8de21e5c36f4d238ada160a108c1f502ea0842690c5ad0b4a07dc11381ab035219ca68fc1f50421347630883bf0a85) (q (ReplayFast.packedGroup 6 0x30a41448c01181e12640a180390d76036c0cd4289871a0c2c6648c2d0962120423e82890e1e21bc27a84f109de2a4c54b852e9ad7218c61386810cfa30d472b8c36999f30dc7328c349867001c4318be188c630aa567c2010965218e6178683183e309a2dccc2d000e102c236806f10c616e4611486389362f846c586790be6218a2dccc2f0bb219e46628c371872079434f8c01186616e41708acf0e75218e2f78cce8c5b30b4739874b0f021cc42118863092e30bc33c84b5181e12646008c371872050c34f819b1866037431644b5985a12d4664c50d10dd33166178683184d330e003845d185512c66d98dd7096132ee26a840e996b0b0460141d3876e084a0cfc1d306c220b40cf825098430dcc0e14c1f87e230e260dc34d09c121c604a800f037e08a443788290af2143c4384c0b8bde362a5f2c55b09c52f8e2bf822897c3126c6c585ef19912ed601a8d9a95a716fc2094acf8efe18b24f5c1111849218e2ec85e319851e861ea8d1e8f13171c2e28c1b183e1e0e01c85048ee313cc610476f864e0542399c06d012d1b5e430819910f519ee2c98410892701b43c342018e621cfa003cbc9092630b410080071856125c4f58499985613d4607410189be0402249c06f085d0b76037876e84031814616878900de1dc20ffcad10a850516242841081cb10442c98426800f001c3d080e5007a010c6168bc9092e383a003c00700d61dbc61540e580d6001c3b787a100861e0c61640078f42003c0358c2d1b62218c0df81c3013635ac0038d9506ee03945f28be317c21e343c3828317bd039624b8cc3198a19ec65a4007820a085c01f803d0086009c6168bc9092e124c24c8cc3159e2b4c5da8cbb1816327c05083fd1b3608bc02f873b0e7e002436b86d3028e051400380e5040207fc16c82dd0e6535ae3d08c2d008600f46b58e0f985a279c61484851735218e6d88c2d0f42010c01e8d6b011a37144318bc9092e30aa6e2cbc902162e6a6b5c06b1ad536c6035842e9ad710bc6b58cc3089a32ea3d0c06b0f4202640f18c268f431e846164be78b8617f23d0cbe700d610bc5e487a11856018424b89eb09e630dc2f380971b2a04146118db304d21d2c61286db025e2e6c05080e705a20b846198e591b95366e2428dc49ad7110421c8cbc869f0d3c2704d63890a103a5f3c683185d1e8621f8c2a8f2f030401247918af208a23c7c6b307f5083e2af820e8f1b125c24a8be68f1310bc3b88c2c8f0f0bd43c2c5f104b51e0e225843f197507061af81c08ee3115421f8cc2865f17dc197476f8bd20cba3b4c1cd1c99066e032819a8ecf176c72442a9879a0aa23b2c2331b35181e3038d628c5700f4315476380d21d9a3aec3ff1c1d1a463438db08a5314a40c7420583e2081210cc1f30431087e0f9821e847b1a1c348422d845a08f2103c1f1040d08260f88208840707c4101440f87fa103a20ac3fd082908860f98220843b07cc10e421b83e6086a128c22f04a110a61ff84288e731a1c6b5468d8d0e1a32212c3ff084910ae1ff842a8d1f1a1c34745b988a216e237cc7390df11d4e3b8876e8e6f1dc43a946bf8e6e1afa38dc7370e351b3e39b86ce8dab1da436a47518f0a1d42370c7850dc11c7e3c6871e8e5f1e5c39746b78f2e1ada297c7a10a5d1c8e3d087228eb71e0c3c447318f0e1d6a368c7910da100263c780088a5f1d8c297472f8eca14ba261c75d09850ece39783b28e5b1cc41d946b78e5a0eca004c6b700111afe35f80089ce7178c0338497084d39760fa8e5c9bc3018473945df888e177a1aec40506b9092e118824a9b67019c6f04daf8ae636ca20dc40308351bde03b8dae88f707d437b415183f2054214bc235052d096e119825a84b308cc12c4433880e11ea106c1f50419083e0fa820e842b07d410a424984620922122c2310489091e118824684af08cc12b442188061082197c405086508de11b832e899f102426742438462090a115c1f7045508960fb82249a6b0f3c69a441d880610726cac0771b29387603b8e1c9c8701cc7214d8580f636126d0c4031b413a5e030806717b93a561dd83869d2700942d4825a9d230684012462b825e02522cac0eb00490b3e2ca862a85930b241db82ce8ecf04a404a47338a5e0ecc39987668b7300e42dc4e8f80de3a362f7877290bb173472547338ee21cca12ec06d046621742f882fb04b93a2e0368e108e1b1cdc3864e898a6613f212ec25d06e30dc41e04e87812a003407e4d9584660e0c6ca4e858d761d22714c23306f217d412c4e11846638a23afc7970ebd16e61fe85b91c21394e1ff8e529d0701ec6c3441387fa104a12fc2f504bd3a062f68e2684bf01dc119838304bd38862e58e209af708cc1bb8d7a9cff01d46c54e298bea38a273dc1e51cf510c62f4840500de10c236bc78f0dad39f621b86048f031e1c3c04e47854216ec2448e469cf700fc04c472b8f421cac1d94e798b4a17fa717c5e71c5d39de24e8e5f1ce539d62e18e2a9ce7176c24e84269ce316b4319419f81ba067a737c4050bd2118c2184e6d846635ea735c1df013113ae01f809489cf139c29984ea9cd30f4c1624e678b8a3742732c5e71b3d398e1708e61884e397e07386db0e9539762b1820e9cb717fc72cc59d0c6538be71786729caf179c6d54e55876e0c02729c4f5085139462f58e4f88d2) (ReplayFast.packedGroup 6 0x156c20685770d52148e70a85ed1ce106060c08d1e8a37083c1e884b707ee0e9c291420f841e157435a83d70d321a6c2e586230b5e16c4294448d86360fe2245c55f0f4110362ba858c841f146c25b84a10aee1acc245820f13da27dc4848ead1382283c30a840d1d8a2822206c40d07663b0c24643b3878a153c05c815f0411083e24586b30aee146c041820f13aa24144df8a07064607c41e5855907261a1c32587370e421c7c3628799047a2f04104829b07660f9c1f28939133203cc3c84bc182be2cee76289fc8e6f0f2c11d8334841f122c28d8083094211e459d83c5041e279447b85550c2a192c05c848f0e6e08f259dc47911de27442ab8ebc841f11e4245851b096e12841078917017212dc4fa851b0c0a08ec2fd8ec7176e090c6d080411782114c59d4ec78cc230ba245c6b30abe0f54109813307f1083e30a8555078a0c8c2bb86b30726192c11e87990f361c7c3a88337091e122c0a980ad0172083c47e840d121a3b162ad858c92d703cc182451b896e1acc4b585770b1a156c28d89849d6f3adc0ee4ec38ea21bd275fc0410131020e04184b70d663afa39bc7370f393b062e982449d7f0fec1d285770b1a156c2914ebd8c2a1a4405c8ebb8f361d442474eb98196084a75bc6f10dd93ad61628d4b8526187a291c523115e146c45f45238a46352a759c5cb0cb63aae2d6861e978b0e846934ba58096090a041c4b7025a04d418e81330f222e9449a8605123e3abc46a893901723aac2fd8939123e2cec041888f1d4e0f5c3128bc512953aae49c891f0d6a18944a585fb17892e96359813306360c7409684b71d662f6c7558ba49d6712dc3024eb18b920912757c55f1ae93ab64bf89f7017224225d2cead1d523abc071897f13ee2e944844eaf9332254c4748ba581722e92756c3d507ae189475780e31332254c4748ead13653abe312897f13ee24245078ead81722f1630a8bc49d573aac07185fb13d93aae2fd89929d53157c109442f80f210ba753c3a507ed3a9637087009d470dc41844df583be37d2750c041048d3a7e16e84630362026216ec46305b934c60388d309d3b052c11b4e9b8afa1af2396c2e90e2e1cb274cc5770d512b4e26c8ad2899b01cc2664e8b8b4e39c2742c02b08a621ba732c047048d17562ea804f048d330e22f8cc29ca7385c6d94ccf8096333a726c57d045118ee31d82369c9717246e84e4984b6350471a4e0f9172128c4624e018baa013c2104dd78c1e0a5a6e2c5ad0b3a197a6d8c3eb07810d46025835117fd366e1a582489b030d7c7364d6b856a0f026b1c5c708ca392a697c04f0f1104060268100993f171c64f419d833a13b46c54ccf8b9233261a48248998b01ec6d14cc380f2365a660c5c1082132ee2f48cba828b17040a24cbd8b9217fa22dc5e908b6107a65dc45f06b932ae03b8788994f117c3004c9f88b6107264ec5f704b530d615c82af18670cec1e04c2b80e61e22614c029020e303a60fc5db00b600a424a81151802109a607c055181d30662e48e1e981f3784600c74701092ffe2e9824897c30c941c44bc98a6214025d9c59b048d2e6e1ec8d50952f05ec6974a93834a05424f5c04100da1e22438c5c9048d21be26a841290c701ac04a47898bd6172471a825b0492350412347858baa09223b8c5eb1c011d362f5846b0c0112c60a180a1006212c2387c06b03c60252258c3ff1d0a12c2374c04104851afe35f874f085518b603680948c5701bc23180968bf301bc73745b9808611a404b459580d20252278c72506d513be01c8cba89bf05242ca8df4899b0bfc3c244b5899a18fc0a844b180ca394a15bc3a507e503a615b860d01d1039601a848509661d643ab8d7d1b9e039224cc0611bc20b5c72f40db864a0d4a003c00709623a2c61b80db0bd619dc24c44b1800e309c66285eb0d0212666d58c348903171470f41c189be10820cdc60f01d3029414b40db985e331433c8e8b186d017e290850d1185001e5e48c23185a017c4f581c101b6001c21b819b08d2309461480611ce61d3c38685e305a609441af84970e961b6c07480e700021d246be8505181e0d94667447d8bca389a0cdc47d04da30ba074c19b01d111f602f8c24840308045da42898b76028401a82a1017a360420841c1800e2f8402f8dcc8337085c0e0825081b7001c049805f185a27ac06d828908c6327c24b819a8513036c616805f13d6001c049843719420a2424b80610bae109c3a5873109690a2606d8007193e11742dc8c9c81b730b402f89eb000e024c21b828903c6079423e8463185630b473987491afa125c06d447d851207940f180070126072421b862d00be16e46618cbd04da32aa144c05f184a09a4613419f8b86374202fcbc900be308a0cdc86f09ea13cc60c8ca703c6179c64d86811b56329206dc86f09ea1dc45ff85e70f1217fa02fc007086e30b46198e730e9235f4431846901b604bc02f851718522e6c01a8d6280bf0414739874b0db6125c258805f090a120c5dc85c30bfe169418e862280bf017c5d980a1090e039c65f82e10b86374466040db81b6001c21b8c2d1866125c43184630336307c6168e730e9e1c343a686e90bc6017c6138c0f0932067a0cdc06b10e218ac6e240db800e024c0e48437185a30cc73987490bc6125c1ff805f045e218c23484630bf201fc6b581e303ca))) (q (ReplayFast.packedGroup 6 0xa0422d8305004e004400983b90596044c3bb8ab9062a12243f18cbb16190c56150853d0a7e211c18a8b01161a35ec70885011b0d0c561508e470efa1c6c18a47778eee2c442dd8e47091210f43bd874308211dde2ed83ff054218242f5895715962c042e485bb1c8e12242db87770fba18d42cc49578bd60ef429f8e1d1c22255c2e48a298b6e3d7432149578a7a108c29f8507159a2a5456e84890b7b13e44b8445b8022004c1de853f009e01345268ad515962a042f585c71c2216f42db8643083e116c21b846515a2307c616494d877e08b418185370a7a150429f8d1d053e004400983b905960ef455e894d14460a844ab840b0fc209e413a8a3b146617ac2e38e1d1c2216dc5148a430c86107c22d8465146e13fc51c84f9092a25ea4abc94d14460a841df822d060a2af40fd81f7146a391c3be871b01f60c561688105062925361dc83bf05960a7c11683050086010452e894d02561f8c4ba494d83f607dc1df822d01f60c12449c4d90666255a3f0c7e1009e010c51647e1946a010456647db86ee38222dec1f903ee07240ea81cb15962a541bb81bc845b1f6c11685bd0d8328b4590828504b617ac56a45bd845a1f6c590827704f2096c2f58a3a845b292c14f83b9077e0b2c3ed8abd14ba010c1168acd0912253416a87e1158d08b6021827904c208b42448b111b5a2b8a116c2610b7a00fc304802703ea253446d861706221df442386c1011a1f84116889302b22a0a3f3c10314f11f6e0fd81f91b4a0a7c02083b9077e0b2c3ed8a2304d6293c12d85eb050a296a3edc1fb03ee0a843ed8489129a1f840818f628fc314f46cc825a8fb728d41358ae304b617ac3e6c28516210a7e1dc83bf0596180414f83b9077e0b2c0fc81fb0fce29743e6830304661f823e6ca5d03f207ec3ed87cd16620b545758ad784663a4a3e6c7db03f607dc08181f903f63d8c119802508061f3252ecad71ebe297256bc29d05422b5a7b1cf6305ae0b4c5764f638a8214f429b853f14d60b5453c4afb83f607dc08147e787720efc1658afb1ec6294214fc3b9077e0b2c14f8afb14a21f9c7b1cac9054607e40fd87df090e122457b8af30806009411985a315be10742338f6184ca28c23f3c3b9077e0b2c300c1f903f63d8214fc60107720efc16581f903f61f9c14f82a1149a3d8612382310b4200923f3c3b9077e0b2c0fc81fb0fca1f863f380248fbf07e40fd87df0fc200923f1c7e3090e120c52a47e394b2122458747cd83ee1f8c3f087cd01c629c42448a4696532c4c2348b219642098413b8a2e96432b1c1358a2c96272c4c13c826d158d2c4e56a826115d128f60958d6e8c0307e40fd8a5d0c0200941188ad7053a0ee41df82cb0fc918061dc83bf059618045758a3d04c22b5a51ec5a1048d18060fc81fb046600942d08f6114ba18041238ad68c03100c58985a10be20a743f08485164209e459482770c0211ac51e4f619ec20a7c3f34f618b423d8415087e69ec3091c52647db83f207ec3ed87d900493d7e14f8a4c9b7715841ee8dba9ebb0d2c1224f5b8172081a7acc51710ed3d5e6b680451e6506e60da81b900493d5614a83049ea7152424741bb8afa06ec35e4f518b4e166c32f4f4f8a9a3d0a7a6c1a904493d2e2be81ab04553d262be81ab0d793d1e0db82249e8b12a42b683ab8a9a3d0c156cd790b050a9e15683ab054d3d0e1e580b1040d3d061f186989dfb159477e4f338aca3cca79fc17306b13cf65b28cc704e6328a79dcd6906713cd62b28f349e7315ec354417582ea3972789c3db1e253c763388f1c9e6f06bc0f64f3582e63cce1f18d1e9e631acc7904ee786463b9a765c6b31d953cbe2fa82589e5b152c39c4f2b87ae1ac41fc430f851a0c3c1544f2987ae1ad47534f2787ae1a6a792c55f1e471acc78d4f2187a20e9c1fb4f1f80e6095a78ec1b107113c6e2bb858c9e331ac41fb4f178d621a6278ac31b07e53c4e0b9820c9dff173c1234ecf82a63b3a1d9c3cb0766193c37c879f1dfd3c461a6865a9e1f18fc74e4f0d8abe020c6fb4f0b815a0aaa381c70305d11c662e782448e071c0c38c4f099ad20cd2104ceff1abe0822783c55b08193c161d883349e070c8c1c983349e030c6c6aa4eff8c2a155411e4efd87c61a6a348c5550d21123e23c848e9df719941b5425384a60e12107c79f041d3be61ef80cb041a059c0b88eb90a6a021c0128de51dc204a40554ef581923bd277bc28f06320c1277ac0c300493bce1918ef18c9e3b6a777c55d1ddd11ee2af847a9ddf15dc357c6af0b193bb60a98eeb832207a223dc47b1a3e0114062816700493ba61918edb87923b6a773c3e70ae20664332822106d61c9c37f4ee58be20962771c07306091326264815099af099466b4ee18196083416582c502e23b7276fc2c51dbb173c1244edb866e1c7c3cc868c9db30f4c35883f91ada1594160869a9daf0f3c2ac86130d1d3b561e9831707f13b4e26284fe9da3032c6b64ecf8c8a0d5a766c24f06d13b2e041858e9d9311e424f4ec780e60092755c59f1d553b0e25d858e9d7f0f4c29447298e2e1ca275ec13d02820b140348ebe9d5b154439c4e718af21ae25e0c3d70919020e041873787a60c74294472182b208122a7c4c509c114a635983f881071acc041451b8aa21924346420f8c9234d2041c20f07a2020c246851b031e) (q (ReplayFast.packedGroup 6 0x8b4205802702ae170c057826b1c3e2b92057c9a503f607e46d2800900522ab4529840b004e055c02d81550e921d3c6be86d10d9e224c05f808504d60a040e48443092a067420784d102b628f4057419d962a067453840af815e2a0c2668a62888707ec0fc8da508de279a0aac9a500122ab4529840b004e055c116828102a90a8609d82a10bfd06762668ae282ab016c0fd81f91b4a00a40aa819d1c46110c6d984270cf62b8a221c495092e067c2a083bf0a7a14dc29f81fb03ee0c0c3f3419d999e016c3a286cf010a09ac71181d71505055602d81fb03f236940148b0104d62b840aa86cb0eb202140ce873f0da6224c53784cd161210a624a84b2833b07240fd81f91b4a2c040fb8411081e164c2688429147a13b454381bf03962a720aacd7d0da21044449859314de109c2668495161100260148aad134a294c116840b004e055c2e18299053a002436586c90d9a35f46e7873102aa067473a81fb03f23694300804b088612cc24a8b03161a2a247ae8ad31639110e58a80af16122b4c7ae8b32833b150429e85370a7e07fc565805b164238747088a950eba2b720aac2811559002655689a50816009c0ab800900b6016402b8ae5154238741408b0280132ab414e8029134a294c205802702ae0214135828100122b945688b031c3a333c55081cb151100265568281053a2694529840b004e055c11681f903f60ffc0aa84b30eae373c21385db001236940cf8ad882ab0ffc556828104d60a740fc81fb092a125c0048da5158e2b6436082ff14d10026556829d0532102c4d2802702ae08b473a8b15001202be56c8b09199e2a3a004c02903ea2414057815b02aa103c39d880f0011055e0fc81f503f607dc52d8a3b163e2c640148a5308860ffc02d819d0dce0a7456a82311b4a11c458888fb0ffe2004057802500962a340ab86cb010a09ac14081c903962ba43ed8b0682af35f435d8157081d1b9e52d8a3b163e2c64529819d00b6110c01481f903ea07ec13b8ad5046236942388b1111f6259c4008025009608fc54689b702b2057c042873d081d06760fc81fb090a0674588402788162ab40fc81fb10d228ec013819d9b4a1df2013caad081626944348b1f1476294c0fd81f9080a1f341198025004e17dc588844f04ee2b540258a8d0dce2a8c6c0819c8dcf35ec521419d80ae050c0e580850d921b9c0ce4869845a170c3e685f70bfd1f364348a2f134a28e451187cd045a2ab41df81f90a6e14fc0fd8269164228cc6d28ccf146a289c271848509aa067c1818a3f05aa2652434c7cd134a2ab40fc85370a7e07ec529826b05022c845278ae715c236946678ae309c62a0c24284d5028221a2575cae715c62b1c242829d12cd1f362058aad0f9a28ea4d2c40b134a2ae256dce110d59290e1408b068fb71f6c55149a594ba2ab411683bf0772170c56d82c515d617fc51f81fb03f236941df85eb0bd2179c2f78a2f0606012c16a8a27148628dc51a853d0a6e14fc27e84e309aa13cc4d24aeb94ba14f45758b0f8bce1ab2575ce7d155a2bac1df8a5d060a08b42e18ca704b609ac5278aed15ca29145354afb86062bea575c22d0b8629740fd83bf03ee040c70f830295b708b42e18e790c45298613b828115952976116819f08162ae2529c11902262962524c1411add291605081090933127424c440b955a07e40fd840b148a28d46d28279145929161428aac88172ab4116840b0d0619fc33c82850a6e14fc5198a41148a290c2e58e210c721a4c78884e28853016c2144a3d83f207d402581869453182c43c495784ce2b223dbc403080a11ca3dac1f90a6e14fc0fd8af3129a2a1427184d5039a1edc3da8024929b07e40fa85370a7e061c60d81848fc714046c547e18b4a188a3eec05b00b2015c57a8adf1af62a6a3bbc28704fe2bc46648ac88e0f38b411645ef83f207ec720445b85c22b7a150c3bf03f607dc2f285eb0606040a116c22d15590a7e205843708b61c1c2084289822e1214423422d95760a7c1dc83bf059614dc29f822d051217bc1508777008600fc27187dd011e25343f08957161e1f8c08b884692af11ac13c8b10929b0a84244896f108e1354084811714c628f454547dd8a7e14dc021803f09c617bc150894d091225bc26a87dd1d1a2a224a6c0430fc209e43028b109127028408480bc8fbb10ec4b34777851228aa2f7ca230086010401f8a5d149a09e452d85ef0eee1f8c5248a550a6e14fc27184d512dd1dde2f2846b083d17be5248a4d14aa0ee429b83bd0a7e29841ad84e911250a261448a4a862b07ec0fb810305fe09ac5274289845a0a7c1dc83bf05960c543bb85ef05120a1453b8afb05fe1f361358ae885130a141448b11009e1df613b8ad48513044c21e82888bdf17bc1428b188bdf0a842f7877308b21f3424489748eef0c543bb8487050a2c7a3bbc113054201fc1dc83bf05960504423431584ee0c5238dc44708ae2c5a22dc1f511b614dc29f815f09c625ba18ac31500fe2c84725822c862b0a0411685e5197a0c52144c48905110c565658e1115ba399c33b8ada845b0a7c008801307720efc16585410a7a14dc1de853f1a3a08b4181894d04ee0a14140871b062a2b64595845b16111c6e1de853f149a296c529845b8b9217ac7088a28862b14dc2a0829f0a7a14fc68e83bf045a0c0c4a68277050a) (ReplayFast.packedGroup 6 0x14dc271853d032213fc36086d10bee2c641338ad08da32b341338b108d832a341338a808cf70af477f46018a7e14dc271853d032213fc5728ae3150617de27a84d5039a22f22dec5d31b35164e42280b910ad12ce1df83b903ea07ec06880d5008e0b1a23ec43d084d11be098803d012d113617b80fe804f07e40fd80268893121421c88670112279a081c00b0205110e2ac83cf0d1d110657e826b15d910a657c844915e908b6116841d8936125c58d440b94ce292c55a8abd1556028424a85db00c2398a18ac07b19390a862ac868e853f2b6413f8b2a851314f4355422d8a8214f429b853f14ea29e424a8a7284032ab41428ab883ff2ab455c826d155506760ce8adf050a2ba20cec26b04e62be20aac28115c104260048aad149604240898a6700d228aa05fc5a10b460092057c5cd0086119c20e4009815e2ab4004823104662c4a004c00902aa02fc0ff8aac82ab02fc55681fb03f200941418009045a0efc1dc8155058a2abc04e867f157d02fe55c80af806a0024047c46b0c0900d611680bf006a023c0cf8b1e811f00240578035155a023c1418b051c2202745928b26827713440ad8a3d1515023e01a8aad04f230b201ac009015e08cc20780350402023c220844d1619023e1008035015e02fc2f8825b05a22ab409d81170c520024119840f049a023c586819d0bae018405084971cc1023e0fd81f9015e08cc0478025155a02fc266813b022e121409e87a6811f08045568035045a02bc0048233081e02fc0cf84cd0276045c020808f090a2ed439f8731096609e4534849715a108065568035015e002411981f903f6101401281ff808209e4554408f80820c5201ac22d015e0024119840f017e067c2668aad0276045c1df81f9077207ec5888485006a023c2028025008200fc1628ad5151a0a742e0829f0896259a047ca77081e2c440fc81fb163210e424b880913ce219c0478024827702fc116813b033e296a09dcaad015e02fc2668a470222002411981f903f604ec0208025080a295c24b813d0f5104ee13c8a4c817f2adc5568009015e0a8409d8233081e0efc0fc81fb03ee02fc02085ef004a096c18280fb020a10140ff40bf955a002405782a1027608cc207822d077e0ee41628201017e17dc20583150512023c3b940bf817e25b418a848508150c565888279159902fe05f8315090a0a2404789670872113458c4315961a125458a420183f207ec0aa802482770a640ab813b0629055e0208600827708cc207813b02ae113452d829d15a9055e119853d0a7e08040ab85f708160a7456a8283159635ec70887e28403103c09d82010817293413c8a5a8403045c14e848515aa2b641008428862b296414e8c2c827704ec52a42cf8bd62f9a150c0af0bd61c1a0ffcab714962ad455e8ab3000b12542428004815f0a8405741578a8214f429b853f14ae0a740ff40af877e02bc556822d0602055c7b1847d1625055e16783bf06020ee405782c503ea055c3ec87bf01721faa0abcaad02ae02bc004840f081610dc58985410a7a14dc29f8d970629103e0fc81fb0806010c012440b955a0b3c1df8157077202bc16280090a8214f429b853f1626102c2318315862a2b92205cb130a8214f429b853f1b2e2bac18ac26103fd0b3e05782cf1559055e0578aad02ae0b3e52782611499055e1df82a10602055c1dc80af058a2adc0048aad062a102c1678485081e110c14e8967011e0a22221c117158e3a5c53485e3092e02841698e60881f07e40fd80250fbe103c403440b877e0c0418a81f903f6010c2f780250b62102c3198f62881f0a7424b8a6888172ca43f4431583f207ec21c82cf008617bc01285b10c663d8c3ec87ed053a1e32167cacd14e22b8c14e849705a6253a150c0af155a0a84589822d07720efc05782c51ce90a861df8afa82af0ee41df80af058a08b40aac5a10b5e188a09dc29d159902be55b8009155a292c0fd81f9046201040128da5156614dc29f8485155609b41348ab9155e333c2718a7f09aa202a013c23100820092004caad077e07ec0fb89a5004e002451c8b1714a6297459180af06062b9c08182d5027629d424e884e815f2ab44d2840b004e055c2f58a5d077e096c5248304801305540048aad081626940138157045a0a841678315090a295c05780be862b2c3424a8497162a29c430585e50c660bfc1358ae2859f05541508aad134a102c0138157045a15041df81f9077214f429b853f03f636941628e75059e09dc0ff42cf892a09dc56c40bf817e295a150caad134a0554529822d155a102c4d2802702ae170c150887282ab0024556840b134a009c0ab822d077e07e41dc81fb144628dc2428a351b4a0b145168e75053a28fc24a897e801308b4556840b134a009c0ab81f903f600245118155145a369451a819f059d001621c8035096603943ac80050da202f2167ca37087200d408b81fb03ee28fc24a85db148a10a451287590eae040c6be877f05a20b3c208415587720efc11c82c50012288c556829d045a102c4d2802702ae39d451b8a3f092a25b2004c9a5004e1c6c55689a5045a102c01381570b8600241358e1f149d02fe24a8a5e815f125c18a8a4680132ab413b8009155a2694205802702ae15041df83b90a7a14dc29f80af058a07fc5908a611c3a384454a85070b7a2b72057caad134a)))) (q (q (ReplayFast.packedGroup 6 0x55e5ef8bed04ca2d0a05fc1f903f602fa057c069015d0556559843b1569039e00d8de2817f08c40238024806b002c6b74029957602fc01a8157033a039c04c800900f600d40ab80e70b9e0264004800b02aa09241a5819d00e601dc00d83bf0a7a14fc205828516322a8c53b842700520b0c1828b2b0a0e2cb416b84f8884f2c642e783b90a6e0ef429f849d084e2caa205c03502ae06740738099001201cc2e7800b02aa09241a5807700360ee429b83bd0a7e2bd4536840b093a2bf4213c60b10f2190c34f86990c3d039e0738af904fe2b22073c2850ef900a63058035077a14fc0ce85f102aa1bdc205828504ee2c6453b8aa315aa0ffc02d810d0b9e02640048a5b0036002c01480a110f209241a4834b151a190c0e581431c520b4407386d90db61aec3a586cd0b2e11f40428b11086e3682205c03502aa10a454d8af515f21f7413f85d71592109c2e780990e9e00240848a510d9e002c01480850eee072c542415582aa0a1c1428af082ab290c57c40359c6e055401a840b013228ac004807700f201c40cf844108b6112457a826b15c9116e536826b14d51126004807100ee0efc1808109093a11247b1845a889304dc4274155806a28ac0aa8a9b04d6388c54c41559c5a17ac29e840b0b860264004800b049200d451581550696333c29f85e90a0e14dc27283a71c0218041358af509622a120aac44902aa2b7a224c26b04de2bc204cc0470131102e01a8e23053d0b0e1df8e291dc6384214fcb2115be3d8456440bf95760a7c05f42c195520994555429f8b86389429e871a817f2aec01a82c3017e173c15e8f5d053e0b0451d867f14810b0655c827315550a7e55d80bf058619ec00584e8817f00d405f8a2a82af00d451540bf806a10742058157001601cc360829f020a041c05f8a5a853f0b0c01a841d0bb21124205815700f62c6422380730d822b5401681d1181e188c14f4157858600d420e85d90892102c56a802d03a2015c29e853f1c222cb4280815705821b240428437088e0cbc58c42c19b9e177c6c38b1882af00d420e840b03ea04140ab86c1020e296c16080d48bb307e429e853f03ee01dc6ca83771af613f40e3440b84fe2aa2161c0350d26102c16185d8881728cc2058a3a8d2700d42e7867b057a012c1228a2b0c4a0ee41de83570d262cbc1438b0a881f103c51d8a2f04e228ca2fbc5f7145a28bc1318a328e37067c35640bf83ea07ec05f47078b86067c373ce250d5913a63c3853d15b51076274841d14751b4602281388d8329dc13f8a688c4717c417a8e2688932a8c13f8a94881f103c22445f78bee09ec1378ac68bef2b841328aca8bb32c1c13f8aca85870a1c16144e989d22ba41328ad489d309cc13f8ac688932c1c1398ae0883b28bc1338a2c881f0a1c1378ae8881709f41438a2c858728ec13d8ad482af07ec0fb82f301f104c60ef8094817f0b0406740998b9e0b0c1234035817e00d47118aaa806b00d4557826904c6026205fc035155e2ae413e828301332aa405f8aac806b026401a8e111c46371a057c1230252002201ac099006a02bc30280910bde38b204cc035011601b404c80af83fe103c05f8aa88133170c0cf8d65011314f43564035877e14dc29f8035015e0224034806d00de01ac1808a9915362994550826d04c20b4c5518a95033e333c04e8aa5027629f455384e9093a2a7c26c899a811302bc01a81f903ee002401e80990bde04c40ab8a91037e06f41bd808882af112437b8a95153609e455141318586055a057c0bf006a07e40fb8a9100d606fc0de837b06ee2aa4057840e817f010433d40af8c0a022629e853f08c613f201ac035007e010c53f8ab30a6e14fc27184d5039a22fa01ac131006a022404a85ef015e02fc31183190bfe17bc12d841c817f07e40fd80be815f07e40fd85af0b620092044c089013610dc01a8763015e01b409883bf083a067c184831f05822adc037806d0816292c0858a66883b103c5544089806a1d8c09880af01121814037806d032214f429f84ff000e103e5558267157100d609880af081e00d4034806d00de112420e81910a7a14fc27f894d0c020984003441d833e170c037806d00d238942fb4035881e04c405781910a7a14fc04c8095006a048c20e844908c613fc4a68601000e09843da441d8bde06441df81f90a7a14fc0fd82331c22096c0128305080a141c0038aad04f2067c55c440f826202bc20e8099081e08cc2ec441d8b9a06441df853d0a7e01a4036806f06021764224819f1aca141c00385f704c23d8c5738a6b15ca2bbc20e84f88bef14f40c8853f0a0e0efc1808af714da2bd456f8afd15fe107417084f989f22672224cb13089117662348b2908932be44ab8ade826302bc2e782490cf6091c161800900da04c409d81fe845b17b4319413b88d21812098c2c3001201a403783bf00da0c040848349013a07d429b853f09d211242ec819f02623d8c044883510a2209c427822d02751766004806d03fd1126004806900de042457b8a6d14a22bcc57a8497089104c61df83b91d7a026a057c0af026204d4004808900da18140ff44b18bee2aca057c0af032214f429b853f0136025421b846b08c2014c034806d09fe253427186010d82173c33d8247058612c45888a8d0bee2c62258c22f0bb209b45368a5115ea12c454246c18a7e) (q (ReplayFast.packedGroup 6 0x1ed46a983c11bca05b410687f305221ed437387a70372227c28989aa8f6b0f640be80cd04191e9e08283d910ae195e04a866b007e0832329c3d90bde0d246b5820c82a3009c1ec810502a2194c11287f30f6a0b12329c15107b207dc3c38a41004e17bc1d086e7074e0e3451081910f4e1fc444f88e71b9a0204542815302b60d6c4d386570ca6399c2db85e70e411e9e0a880270bde0e841d387a710af0c4461d8b4d04ca30923d3c3d9020a0254335800f058a070c2be894e82a31e1c0fb80270bde0e8437383d9047e0d241e08de50f4e054429c86bc8f4f1e9c5f147fb98762f341708c4e8f4f088c082878703ee1e9a3c3c0270bde0e841ec83a7020a0eec193833b058a1e1c3f9cdf104491e1e08281c30afa2652373c7f30fd61fea335c03d012918b66e886e68bdf009c1ec83f2804f009c2f78e2907420fc477286a68beb29745ba45ef804e0e84013854187e2311c26ec9af049e27820d4cbe31c3606a42bf80710d7906a606b85ed14f9009e0d484dd064a08cc1ec810507ee009c1c485f50d3e096c00d806d0a820d542408dfe8a830c941ec8241055e0af436d85410781009e19283d900ee0e0c6d6878704b61ab429e83c1055e009c3168dfe804f16a419283d9004e37fc11f82af0bde0f02013c3d903be0d4c1578027078113760d48f1f09ba09642f5875d134a1efc59e828717a5137643781a987b204140d48a8f07ee0c941c386a10d3e19ac42b84dd135d215e19283870cde0e1452d8a8914e217da26ec325070a0f640d681a3153228e41e085a11a920abc42b84dd06a52a660fd8aab157a03e41708a66952b17fc6e885e70d4d2a3e0d48a8f13c1083e1e78d3d0df2083a547c3951349218e7048862951b109c36f811a95172a2c13d826f18452a2e5a5826316912a1e543827104de2d4a543cc41050e2d2a0d4c10503ee2a1c19283850352296c544c3d9064a0e1c33783c1055e0d546d58dfe950f278453489ae950b0f3c75b8d3c94d3093c5344a83864e0f02540c7230ddd29f67138de894f301a47434a5b87b201ac52d809494ef09f4611462d87b218b452dc23f14b529d631486aa94e70f641fc4a71881e09042ff4a3987b20f0451c81771bc929be7728f2f0d4d29b600781c294d701b471a4a69872a30f2532cd5b1189298e2aa84870d1d29867978d8504ae01dc2814a5d96d2099c5c44a5b807e0d4a3ecc6710d59184608287d88a8315043084a598c621ab252bc6310c5e211250eca05094a2832360c3211e921af43608a1c8a5b34ac06e83630a5a087a52acd490311294e6ec873c94a318c418185f50e41293e0a9817b040a080c2a980b1130521be2bf886e934b04144d24a4d92921cf45064a4980d201c40f44165852a0f020b0c1af085a140a001c16500060582522c2a5148708e41ac4a4185260f021b1c1f31a561c541b1872a834f069c7484a3f93121aec4894a3d81b22f8a51cc3d907820d4c11f8de492c3254435d88e691eb23d44b04a378342132251ac3210e5528ce1f4821e945b07e41938d3e944f15641e789e70409214607b8850944b08e41a94a23979e3c7c61e49e79abe34d24dbc7130de9269607f87bf179d23d635d88f4932b08a4051878c92cf01dc12d49578afe1ae22b3c5670a85253e11480a70f19253632c83568f4f0f643d383c0927b05b40be802491f706441b6487986b21754273448f8aaa1854247486f8eca01cc5f148698b363962433c3c1052618ca42bc3bb076e0d52428c0f50049206e40e881b0b6d21161ec8d3f1aa60ca42db47039b5e0fa4381436385c60d8c10c48359a56087a36dc66f0db5209e181880706091ffe68f87ff0425203e0238870901303645f187be900f01cc71a47ff808a034a3f5c24f062230ea3f4c31117991f9e6de8b9d1892042c5e647e3822a2e723efc02101f91f761e0833b05891f6e2cf859b0ce51f6607f87bf17b51c9e1ec87268f9b01dc3b247bf8f7e267c06f89248f7f0374070893c8f6b0a4407e47a785221e3635e822900e203f23bfc04908411df600e81c28eef12f463f4773969a30ec3aec06d04ad1d6614783d9005235141624757814e0a5a39ec0df0ae6087a398c23f05911c9e61982c68e4315fc356471b86920b2237fc6310b6d0b3619d82cc8db719ac2db447d8ac611f2247c0b5094a123a36ccd3502a6191427346cd832207aa360c1911df506061ed81808d7715647a144f988923be2072c43901c90cce7a484f8806f00dc199469580c239da349c4a31ea505161e38720806700cc0a2467b807221ba261c14d1841100620084c28c870f2c2724427879e109a31dc12d0899188e01d8cc08c03174c7ae45e987ae3c622efc4530d2917660358df48baf0f7c75c41818ac606022e8c6791a190d0e1ea821082970d0c0a541c18ba207022cbc5651e810cbe03d832e8497013c12544f98afe035c70d86b90bda19ca274cf05054913962ab8f5a89af15e42c644b184263d5c069447d9a3e084c051816e88f70f3c2ac86f10f2a08147678d3486df155c1b7445b87be11ea224c0cb1e2511061f383970326086438086ff0e2e1c9c69c411f843e3a9408f4431863a0fe20d4c1a9070910a6181830501463b1a213c559040d0dbe059820686db0dbc1d6836c8667135c19981628297052c31d41c1809a0702205c46908610b0e5a08261167d) (ReplayFast.packedGroup 6 0x1e16027878492e7171432d4961862e0fd24a8cd71066d24c63ce86c502892456007801701291fc62ac8eda86930b2c163804717fd0aa63f88c588407043c5a640278692245401382030dce35b41544349840624541a486b10e2124562f4820292070e9c2f448e78b9a11ca37fc62f0dfd23862968a6d01a5047e08f89e0918f002c0c348a986ae012c1aa46dd860a0c0c0398cf48a5b005400580d286a70f7432a83478ac21a72107c03d0e65080e510820f04062f8c06c8347004e04141e883a70dce262429683530cae0fc4532465797c6195c1fc452d8dce2314040852c8553041406a82a90db90d1e1a38a208caf0bdc06b43478406083c0fb83d107e6239c192834717c514b6492891286a7195c07b806b0449086e404804106a5083e510820f0436060412a421b92060e841078027118a0e7c454420f87a2240c1d08325004e14b44a48f1d143615c446380270a5a2384107847b10120d4c37e804103ce064410d80df12f914b60b9852d1e25240e4f088e7074e009c373811e91cf27841e883f7004e18944c4839518b618546bf48a9820a03541548b9e823f22a408f48c792c21914324835702f6285245bc615140922a604088c4823f2524506857301be047c2528a04913f17242e28358908b16b42d28672846b08d41198302906b15ec356480986a60ba412347eb836e06cc012473d869a01dc180471587ce1cf2373c31313110d36182830105c717c471a420384060e841714349804e041406a42e385c60f7401381050d620c7c1fc42e385c6009c1018845020a0f4418f8b9d0dce0604106834d069218946288c25189a0a8c4c5864913051b9e082802704060c7c42283a70dce27844048be301b21fac38a4809901220d244ccb531696099c5a44715936225444738715124920d608288a901fe20d41278bca8e2f002c07e42e3815a009c1018845020a0e9c38b83f1101222645f1889f167a0b8c38a489f804e080c1d3810518052266051888d8fe603fa171c08105c51fce2bf878c8e2f080c1d38027108a04146018b4d0e2a278437387ea8e2b020444f42a98552238405989728e231fcc2cb4701814e375a36ecb9d07e22eb2360c51d1421174e3098696855302c4481420385521ac410142a99442080c4d7831113220a341548d7e8a5b0ba4732835285d30d4c2e983568407080c1ed83f685c7231c44c888d116e0f3414683e905d236bc36e87110e02046c152871705c50d8e30a8c8c840717a4489836303e21c5401383d1135e0c44498898b122a231c1e5828d0d82080c19083250a5a278a498c9af06220f4438a899101620a3449883250d81269603881bc8a5b0f941cb8ab10e55080e1e586ef0e22080c29682a48d830f2c1aa83570472054c3604931851a02c41e5831103e21a1c35d86ef0dea1c4c152823913c20d541f28a348d8324c4101452d82a6290a1b1c1f10e2a0f444d7831113220f2c14689a5134e0c84192872306c615fc29689e307ca1cac3608681158114b6146868713c20f943954363851a0f2c188894906c60fa429689e286c70d8c4a4420f82a605ec1078982934f02c41e580270dde1c445278a44934b02c41e5802706aa0d5c11c8931149d188e241862285c70994171499f82b6083a38ac5e9133d0ba61f48d2b0e2a087c174856914e9267e322899112c325845104991804e26221b1c3cd0d0e0fa406e828d0d761bbc1b189e092c3244c4a7c9e70d7524c64db82a4924b02c45464915931602c448a48f596da2d7413e8b6e915326c44c8892512c2267c1f38a52906b278c47a893113ae1bbc1f485731069215e5438b4f187a09cc62c484586220c4c4a847fb8bca2c3a3f9c34d1e650cee19d8cad19ae2de219dc33b04e609fc64c411f87ce047a3f8c26718791e9e034806d06011dce25e8c4884a706b412945419c36035c2bf85ed14a9095650a851d1189009e01382550d623b5212ac25507421dcc1f88a6f04aa1dcc1d085408ee7009c3588a728eb32dfc66d826519650cee5af826716d509562f4802684030c444d741ff879e0dba0a8c3cf1a79009e100815103fe08cc0138317051e0f643da82550b5217c45168429058a0d24106425582a2009c18b83a103fe04144038e3500da12f450e8b51189204345e84201867605440ff8027062e0f6408282010be209542488cf51aa2184c3ac4201804e0c5c0828151074207fc1478e35104e006c03687a71ba2295c1008a2a8677009c0ff831703ee0a3c5288d411c92201c03b822483ff0cec0138317004e0a3c1808d6707b2041431786310ee6006c0ff82411b9a38b416341ff9ace37440ff88448f4f002c00a83d9048203441624773851e0f6407d8d6f19ea0084162824114ad17be5ba8b7f04da2e2219dc151004e0a3c18b81f714a234fc393833b1c5a37320a8ccfd004f009c2f781510dcf09341d383a10eba095c78f807710de1fcc1888773179a0374040888c82a317bc01381510f4e0e841d389af06221b9c0348bcd01ba1fac49847a787b20e841d381050fe21e9c42b82c5059236fc4d783110ff6067c6e64857820a19ac37387f39322227c492808103262d1a3d3c3a70742041411f87a68fe3041470487a7812a1b9c4d7415182a21e1e2bf86528dcf1fac1888d5b1151194e35e8071045105460fb80270bde0e8437383d9074e04143c381510ca6))) (q (ReplayFast.packedGroup 6 0x13dc63844f389ea13cc60a4ae98956129c4fb445588aa31d42228c6c88ab115421f8c6e95cf10e472986228ecf18243b34ae588d2171c6e545fb8bf627ca209c03b08252af62ae8abc826301ac0984ae380963322570c13501351c3638682508e8f1d1c2124125808e0aec0928dee957b0f5c55e4adf830e3c840c64add90fe18544354adb87aa083256cc5c9057a091230bc6090546185a56ac89904fe09cc61146d1807e1b42569c5790d79219e1ec8d3f10cd2b46035803f1cd5203e15d880e959b178c6ee4acb984e30f41328b4e947f28fc4e64ac98ab61382563c3d514e522fe4c2861513f922be4578b651706098c5b848af915e09ec1378ca2915f32e41328cde8a2b22fc4628515115d2b06140827b195d231e00b88c68d2f0f5c34b4abd8d6a1a62166c3d907760b3255ac1511563376410e4aaf87ae1ad41fc4aa78afe2f8c35e81a110a12a962a68838946f01cc6d6420f825e083a0b5c16b146d10a62ad84d6877f0efc014861307720b2a11ac23508512a8e1ef8ee089bf01c426f476987fa1da2550c3cd0d1923461e582068f97145c468432782d20c9a3e2c7c50c921f2a544cd5f0d2128ce23d8427077634a2263c0dd1465080e6ca84fc81a7080c5448b3d02322f4200ec01d001e034a194c329098d2a7e2448ba2953b159434e4a9b814e0f0254cc3bb064a209a549cb4d189609cc61d4a7183ee376a193c4cb064d12c62b28d6d014612c21aac5c50b920d522a3c54d0a92151c48047e394e21f8a547c0b311952a362e78ea0864f0c9c5494a89840604340888b50920f152c2a68549120d0aa61548c26830705ec0c18094950f152c2a68547121d1dfe2e6877e950b15bc6c44a7d94fa2a145438ba2917b148445e4a87820e2d42542c10b021e2cda53ecbd1171a045459e4203979a080c62448cd816a02c44664a758db61ab245ec50d0a2e22f21a2c345186523d653a8a8514fa099c13f88f4950b29d4143827111e929f65b08273193529d653a8a7d04c609ec47a4a7d99ba09945c04a75996e32841378b6294e329c45d1811316a129c608b8119166d1f8e62487e3169929b60d584fe94ab169c2cd8658949f382c79f4a178b0605fc10f4a1187ca3b324ffc54b0a92151c4ff49cf86ae18e44a6c2e912991df600a877c8fe316cc2d486728f7f158c2eb4553802e002c0c641a987d207cc0d4443187a610c2172c30d05c91376165804b1db90b9614682e4889b01dc27f42e7874a0fea16cc537142200a2150c3cf0de21e5421382a1015a293a158c64d0aa5086632587f0835334ac391872b04320b641b3411f804e06a41ea811f07f108063308ba50419047e538838d05ce0ac44a48a0d01be273c2bd86ab0d5218a4331811f062e080208fc2b105ce252450680df14e20e340d483d50616047c4e7857b0d521aac4e68343142a193408281f5089a354c18f8a3f0c5e18c41788a170782189c4e28a6d17d1113607f844d05de37546f686a685cf36dc53883a5118a144c50d4201840226bc3df894909ba27844e683e905ce0c8c3948ecc942f07d450b49cf939e278250bc56514a9273e4a489cd1dce286a2e9c5d3142e273a2e9c64b0ba529ce2b1821294e306a4073c3d507ed006600c80e70b6d13a603881be856306a41588d8287030e0453842b19c36035c2f6857f035207d408283d507ee2f8c3298a1d056213a461a8a7c8563386c1ea83f70afe1af41bd8be301ae07d453883c105fa0ac471d820c8e2f093c173872906d918465ff82490b9e1a5a1bac00d0e2d0a960f186bc835306a42c882a4854f003400580fa8083010404a41a9854a06a4157831707a60a9c3088027158a0f0431f8237001e09242cd859d0ce608b471e42a7854a06a415782a7062e0f4c56283c106ea184670d861083530a940d483170c2106a618b83d3020a06a207cc2631859039e073802101f11b9e11b83c0854f0a941e983f6854b009c4e682a50dce0a9a538c14d138b18fc11b44e9943a0c7a152c6e7004e04145108913139a262451f84e907f60c7c50e82a489d30e3437380271442244c4e68989138a28fc1e780b10dea1bcc32587130e3e13a2536c00f0485095e12b875d00ee079a4f3c19313cd29961398cda947f08ec4c449c5947e28822e9c6491389139676087190d2d0a9e1eb891313120f1c058839b0476281427286f50de61c4c38f84e9054e19142e94a5d851a0f1435b423d879208f245bca21116e26224a8c2c50c16173c30f4553878e25442a94019803e006407c454183ee354c2a0869a94b7007400b80fc94a70e441b545418c36150250bc64d142d293e30982c8949b19c470946418c82132c11b4a4586921a5a521c01d01a128e62a98d5f1d5928d623c84a5093d25460af8950926315644984a1d81ae0bdc5f14a118c263c9a4f3c3e70e4634ac1b38219049a1c0606c830085fb0bf438049e3808a37f24ebcd2104591aee1478d51058e011c1d7c5c904910bb61768e94854b1aec37a87130dde34ac05883cf054a0ebc52649258f263532175c31312490b9e17583af05cd26de37c879f0e7126c62e285ff0b4e196a4d5c6f90f3e3532498c9311a99228e1cd839f1145201e2f588068aa70f1c2a9815f0409269e2ac815f1de1262e1e785590de21e544c549918b36196a4c5c4271aba1a3a4c1cf2f1dca1ab24bec14d046d) (q (ReplayFast.packedGroup 6 0x14244ef47df8a4227823ebc66d0cd216da3e9cad30f5a1e42202c28f1dee0c641808d51080a0b123e4c5770d661aa23ddc6b30b191ee6378879502a2350c34647af8122022c01247ad8146011400947a98bda1a6c30581888827170426a84128dbf31f45ec810f16b1046e08d86df040d004e0098d3089eb004c27a47a3802629d23cbc013154d1e26009893c8e37004c3f541a78026069a37fc0130dfd1b6e00988508da3004c52b46a180261b6a23ec01308f908d6009823488b7004c22d41b9802606e20bcc01302f105be009816e8d2b004c77a44f9802613e226fc01309bd19ce0098de48313004c0c445b7802616da012c013004916ce22786228b5f012c3c445a993a2256c30a89be8b4312a46914209879e02e410444b781421a52255c013018e1e5a228c0130da200940608184880b004c2e78a28817f004c05f800888072ba44f4437f8956128c4f6421f9526087c5a9826b1881087e142826d169505560798f4c804715f4401401b8af613f2009c15508a2006c18e85a90b42004c0118d550bfe09246e64155843e1ac40aa845100360c742d785a10196102440d8adb0c3e1c6a0aac21f0d6205543d1881c843f1144218801a804315fc36c401b8f5a087c1bf845107a616bc2d0801b00422f8c76c80fd0c3e0c5c5598cfc86ff100c2288021003603ec2488155103a1eec20284bd17a231e43d48c6c843f087c5f18403043e07dc390837f00361f7a1bfc45107a6100c2d4801b051e2afc1bf8e34843f1144201801b004212dc0aa821f0ce6207420185b30d421b643d1c5210f5d1a8635087ee8b6716a42d785b30b420064201840518e22f643d48c8e8ce7055440e821f0806198c356857b0f710b7e1d08d0e843f087c011c451080616a40118317051e2a7c41340238046006c009802115ad087e339840308a22afc3fb840308a22afc0aa881d0b5e16a42d085b300321e8c5e58bd505be1f243eb854d0ade087c695876b15811e8e3d180dd0fa52b060aa881d0fae15bc3dd8582957f0c5c6b347f1988a323c1708bd88fa3032c16246d98d621aaa228c155103a114436c47cf8f9e32bc65c828116c91f3e3e78b8304ee33ca3e7cac104ea2dea32cc5f504ca09fc67546078fa230e226cc4c30781114655f845109b219642d485a10bfe181a228c4510ce61fc42d48403003600841d28e350f9e0fc407d8306957f17a435883a50f9d19ce20187210afe19ca3f8c5a90b4217fc009824708a2008c00d8021063e2b5c6e647ef8b5216bc2d985a10032100c2028c9118e61ea45ed47cf88061aac3f886a68f4b0f5415b47a38f461e9406f87ce8f47038c07087a28f5312743e987ef01ba1ea2559c1f70b42004c14782c70e4e092212ec3d304b92a7e1d28cfc9043332c1368ca8900703cc1144801890a120c5d344d98f92136441047b787a60c5c29445fd98c62a7c63b425d9ba6097467e42ad855a190a236c3171ba5114622885a90b42024c2fe440987aa0fca201c155103a100c2048803100110260aa85a908da12e42d084090bfb17fc3db440982aa12f440e84050046006c2048ab302561ee45f1857b09fa13fc33881bc88db16a42d0846d0bfa31d463f86790d3e31f2559c4bd1517024c25c47bd81e62f8a3d7c7bd09b21eba373c2970dcd2a2625185828ce71ae43394a6d84ca30b23f8c57b0fe128d61d083f68f73148428687b88cb316842d9865b0302196240dc02300260f7c40d4703851a038c381481b81961efc0c5820c903312f463d48178d620fea409c6330e4119ce2d485b31e9219ca406ccb1194a09ac5b3480b812607ba402c32507420e123e8cb5b04ca311a3e2ca350eaa1bba3e1cc6b09aa30223e0ca8b15951eee3d684a9102d1ece29e858c896f03ec2484455862e35ca0aacf230aba0554410445188062012222c57509fd100e22a844508a2100c3d98c6488ab1144202840318c1114621d8450880f192464441558d1213640aa84070f92157c57744078b5e16840098403004207d455987c1080e12dc06887c30c3e292c2448aba880f07d429e85a10b6619743e28659157d0556202840302aa1eec20384050f661152203c407081216142c385428f771eec202843b18e51eee5758405080610fc63044d989b2101420187b30f7631842228c648f77136421d84d908a31ecc202845118dd1ece21b85a90b4217f23d8caf102a1146e544864289b3146c26c88188a372bb428d44d9959213622b5c31b1789136640d84d90a3615ac3b686f10f2a109c24484428ad72bcc2ac85830ad215bc2b5856d080a10243e988130a421eca36cc5210f75136657985590f62146c201876d09b21b64405451b95e62bac40d83cf0ab2100c40b856d0b061db4378879502a234d428d81530c8a139c40c47b394da1eca3d8c5830ad2101420485830a1a14842b7880d0f6229b43e84aeb95ee2bac20185850b0e2acc6a44af78806318a40dc5af0b5216842d9881a95eb0f441fc4af3900a200e250846d8806101423685a90b4217fa243c48718cd1b6637887950db20542400c8010946200a578cd5f08851366378879502a2136469a4ac9880610242ad8ac909c619140a98a269593100c2048ac895df15dc6a44aed89a613545134aeb880631aa20ac4d908291836305860d06091f862cd87e089ef01b473d44f587aa11f2279c4f31822) (ReplayFast.packedGroup 6 0x387460a805700a61d043a287610d9e1204649845303a2134c0428525020a019e2c084bc80a7000463484810bbe324a016c00118d200ac6678c3718fa019c51b8dad062a2f64029806d18e2125c5ac843d084a1d246be85b30059019e63e800118d200ac6678c370076387460a806716b201b401f84f703ca10dc231809518e2019404b8bd9092e10943a48d7d0a0a2b2204bc105000231a42668123191e2eac24a80e480cf00ac6678c3700ce2f64721809680cf31f4033809784ee314a033c10f000231a422782f5191e126c0168483159e188a015c02b16b2317c0338c7100620c52033c02b16b2317c2f5842300ce28dc6d6896704b22f6460a8f47039e07b4281889d1116038c45a406780562d64030cc5f00632b0c13d8c37009621c41d783411a7d00ae119806d007e36b4168802b15a20524098843708d6118c012810501da31f4638809f17b2018424b8e5f084900ae2f58a6b158627ac61b8c5f182a2f841c4802b086e11ac2318c7d18e201940188bd91c8609d46294031800231a424b84250e9235f4311802d9c46322a015c03f046601b42f58a6b065600946d68ac313d630dc0008c690e6603b4196802b084610ec28189b9047625a2000c02d16b2025c64280011ca23112000c001012e32140168b5908d200c4638824d00ce178c5688c1509e6040462985b915ca2f641078c8f0fe22b8424e81e50856317c3a783610e1904060008097190a098461b8ccf04d2317a018c02d16b2102c22e8031190900b60008097190a00b461b8ccf18be2b0c0268101182a32ac09cc26f188904060008097190a00b461b8ccf18be076c03f8ac3032207b41378c450b5e01cc09c828118a501ee3408c92805b1d1c04b8c8504f6317c0168e1d182a074413b8c531c8601ec22340978002070404b40318002040404b40018062314c000813f95463212088c3f1192d03f654d80fc812f19fc6494031800232140188c37009e19fc3418c930b7a317a018c00104f23212015c6fb18e100060188c53000231c42058b59198a2b2a000c03118a6000463e8465027636845ac8277186d000655f8bd900c200c462985c7180e044424b80010bca180c2118ac3086e11a45ac802b04d6075c62280850d92373c21284f300ee38746978c5f04ea30da000c03118a62afc5ec8111180e323c04b843708d212645ac800103ae303a04bcabf006212846298bd90222125c3b88bd918a6323c16b8c45060e09844278c37027e11a46d04031957e2f642e38c0708ae2d64205804308d2372c6388c8f07fe01842ed849d041e358c3a681351756311404b8031014208bc0358c1509e6050c35f420f97b2102c63885c708d2372c6478c7d087e37843a58781041e2eac08584b70ee21fc2107cc8f17b221741078c8b0fe21d9a22bcabf180e00ac0eb882d088f2f642e384571ac611946e58e331756323c63884471851115e5ec807f18fa1b7c22b8ab300aa02143648dcf1ce6303c6228e19191d20b660381d700562afc5ec805500fe20b460a807900ee31c46228447158231f436f8c011ce52b062e38d6308ca372c5d58c29191d20b660381d700562afc03f819103d204e461b807b0e8f0994622407b97b2015403f85eb00f6380c63884f318fa1b7c22384970e8e021209cc00b00fe2f644078bab020e327c03e850309e617ac4168e0302712afe560800b00d201cc5ac8c45157e30dc1358adc95832b0c5608c371a5e3114027813b16b22b5456ecc5310e20ebc56bcac304de30d462f4ad5958230dc09d8b59158634bc565c26b18892b262408c9295832afc6228e4318a61dc4234827716b12afe1308c530b7209945ac4ab39b4631c22dcc069025216e2551c683192e0fc462f4a9d80e201d4279496187c62a72202c00f0016070a196c3b506560cb434a84048aaf15ec4b0440388922a8a1bfc37f080508262ab8208955307dc69f4415807210524b0c1b1149904c601f813091ef0f4c4b0454f8ab6153a073c0e711ed2a9e2308e8e91c31df4470454187c2150254bc57b0f530f5c35887a90db126de2ac89b7084d1f461ef87d08fdb098413c8cea85b31ac41eb82d91aa51f563f687d486df0f1c1b74a9385c231e253ac3f1188d1ece29b87b294db0b8416b8cd494af15bc263481190221f9240fc46709cd204640f86151021294e5dd8b3904ca2ec2514c5ab0b4617fa406c80d145233641328b7c8ff31fe4325881e945309dc1308b7291332b5444c8c4104ca30ba3f6c7ab01ba037c3f649e9820e2d6a4dacaa905462aea49eca6d187d22ae1918a5290e71b6c5f148518caa2a5a257c865094f12bc2538872903b19f433b8d0a90372b7442547fd905e12a445c47f78b02383c45847ef81a20d323efc4a9127d1f16251887281a3005400580d08e5f06641c9866507ce34da1abc32507460d5a308c6870aa21cba28cc7c506dd1426079822481cf039c1a189db1e4a1462073c8ab0fbe1acc07383d50a1222ac1a183a713b626d43268c950c4e3d4477e8f331eae18442e581e5187217fc5ad827f190d1426284852113c23abc78688611266276406f8bdb19ea01a40408b5a8f531ea435445098ffa1f4c28489e08fa70f542af8ea90fa6347a28cc51713c1142628488ab07aa1ff428c89db0fd615f428789de8fd708a4329847c8a33142428c88aa8a130f5410889db1e92))))) (q (q (q (ReplayFast.packedGroup 6 0x40600881a681fb004437f40e580221b6a067c0110d4102f6008847c814300440dc409f802205e204dc01102dd02660088694812f004427c40858022116a03dc01109bd0196008818880c300442db40258022009202ece390d3100465148231046600446e6405b8a621af202cc27716e9015e1358b6880ab0b0c135827717b900e679e801f803e339c1328b86803f09fc1338b708023004400f803900ad007e00f801180220c742d185b105b218843f2831b0fea20542d58633046204d4094812f00aa016402e805b093634641518cd080bb004418e82d900ae2044014405b97f60a8c5f54059802204bc0948059172a291c02b40598b6216ac008831b0c661fd418e87e50b460b643108135025204bc02a881509362f1c52f805787de354a02ac233046230b402a82a317262f0c1708bbc80ab344467082e117e9014e4008ba0807717f44008486807308cc1188a290839007e2d585a3046208cc2ff801e806f30e4018cc8704ce311a00fc6590bea32a41398cca8033152c2d040118f560b642d180110b6a007c00c83d107aa0f4c3fc865b0f8e033c3f280b11751006616c85b10b56168c2da8d5303ee00dc18b80190faa00c201bc1f50b62168c0088231003e188406787e5136a292a019c2f7031d00c65338d52805f2f6c4f48bac805739b410140059dca3cbc35240038cee00060008c850006314c142827905062d6461b8c5f013a324c000867f1909000e09f8001800231a40028c4500062d6473e802b186e0984629802f180e00fc01881e50ec62f6401b8e7b01362b84037812f18fa31c45d58e731c2e00ca01bc005188a00ac61b826118a6000c5ac802f180e00fc01881e50ec62f6473e800118d211ac2318c7d18e239cc24b874915ce35f46458033175604bc65a4031805630dc0028031188900be0028c45005630dc017803184c6317a017c005188a00ac61b826118a639f40018b59000231a4209873b1b9e1814235846318fa31c47398acd1b662f6427684f3092a01a409481e3191e1c3c48a81bf05ee0034111878c805700bc6038ccf005500be0018b59005e023c63e402f997a1794647800316b217e46388e7d000a31140008c69092a36cc3a48d7d00c213ba015cc5f06a201ea001c00118d2114c0028c45000609947258c36800700ac0018c52805700145654003800a31140158c5f0006333c1328c36800700ac62f8c8f006e322c304800118d216ec0028c450bba08bc1fe8c071d0a099439d873f186e16643bc880f0c6a2eac244800319260d2c300897305321a2430c4003800a31140008c69006e322c2dd8c071d0a1cec6e7805904ca30dc4078bab005e075c3a286cf010a041c5ec811518fa32ec6388acd153a04143a086e30c8a139c00183af001a1c8407d4003901e2eac0028c4500b20004634802f03ae021426a802b18be0cc456b8031000500de0158c5f000a311402c800118d200bc132826b186e314c667809915b20af46038bab06620d2c26a81d71926139c3c187410e8a1b8c3678003010a00c605883a7112d00b603880fc805704e4002c00516b200c461b802b04f6317a015c031186e00b40028b590056301c70e8053090230543a08c9302861b8c01b4031806200145ac8ac30072314c089810d17562f640238c2a807300c40028b591c86203c5ec8107175500c6016800516b20004634802b180e00e40188bd900aa00ec3a286cf08a6021201dc00500a62d62018c03b005a00145ac800118d200ac6038039197631c421e805b006100ee63e800500ae00ec62f8b5904f6306461b405798fa2d6408c86df1c86314a01dc00516b2387460a8057000231a4227802d0056301c01c8031810a1b2c6be8783159100b60028b590056301c0ea81cb18be387460a4005800231a40158c0700722b0c4f5806d186e36b4168802d175600145ec80a1011e31f4242810b0062314c2498c8f007602f41518c8b059e10dc23184b718e100ee24285c10daa1b4c3bd873f0c2e00cc6458437059d00c65ec8bab18fa00046348485053a224c369873f089600ca002c02d175600046348ac313d630dc2e0806d0bd600ac6038e43099a314c647800518fa11ac5f38c8b0912391c3bd8743083e10546494005853a00046348117000a0172016c00118d22b0c4f58c370b8201b46d685eb14d60d7c0158c07007a00ec0168e43099a0be409182350c561ccc04a8c71086e068c60a8065006100ee235846e805b2f640368c7d005a00ec02ece6f18e100ee60a805d000231a456189eb186e17042f58a6b06be00ac6038423087200c62798768805b00f40008c69158627ac61b85c10bd629ac036802b180e387462f8e9f18e210e433d873b04ea373c6298de10926323a015c5eb04660004561802b09da00b40188b5900da29ac01f82dd1b5a13cc0a481df026217641be802509be08a414a85390a6214ec1e080ab041611441a78db8806300b463e800118d22b0c03f802f089e00c460a8057007630dc66785af06a2317c0398c93039e1b7c2df80850d9635f42088061890612146458099175500ee13d8c5f04ee044462940319c3a317c2f5803112cd00b601585eb005a2d64030845f007501860168b59005613b419785eb007713cc70e806112cd00b601584ed08d60b7456884f2805700ac6678c37005a00ec5ac846b09ed00ee0008c690076) (q (ReplayFast.packedGroup 6 0x15066178263188114e61e488ee8a4b221415088c88a330c5c14783d31dbe11520eccc7518ae09c461f41c5838a2d140ec8b4e8833106427745158a7e135a282cc5716a209bc61f44f984f630b227bc28f07a61154165860d0c3d13d606f89a289e707e438444ef9d6a0b2226fc5810a290b2e16585cf0589135e32083c081af0a4406b423d9e1208f226ac0e30929134e2b08850899b15ec30d861d0da204fc35644b78b0212f41998c7e8963131427e80791c2512ae2568904853b131414e44a78af6293214ecbe3035615f414e8e04893b12a425389ec808f011c6f3449b808601340f4421587be028c33981710429126643a84a310d9125e3348497046e290409f44978b36167c2ce82371b8512562b78a168913037406f899a890f145c4fe44838da208d2054c0a90865120611686aa871713341c5447d8a422092237c533179111a628b852110550e2e192838a88bb0ebc3c2847288b712a425689f688af145c4d44451818a1142229cd03007e11ca228c0cd0141113e062837d835e0df2051c0c50145112e2908517116510f62be82290d7a06d4072442b871e0c8c1278366883b1c1c35d437d834a0092199c7c510d50bc60d2816703d50ace28b894283bf19cc1e041c1804a050c79b414b858a0b242e18d4a81af031405585350381016602c8ca8814b10e476a80a50b0210e443d841d097a0df2052c4391c36035c2f681f700320f5c052895706663cac6cf863f05661a5a052c019087216042a0856107fd017600c8439014a165c2b28f270b960d0c69d865f0c723ccc1eb8ea7029635d40fa81df07f2017417886a683bf03a41e040a5803215946ba83d7085610e479385970b960fdc38883a907f20c7c2b281f503be1ffc71580a51d4510e6358801888573b6400c437d90f60df407f8bf8883b1e2c50d43ff917a1b0446042b19dde0062051c0cd0049018630e861b00c1006650f887b083a028c00c841d054b0c2c75f411786460e4c158401990f6107400c80a38626261a00cca1b014610741ff887b08560a9421b83d30616006408b8911136e272a152c43707a60c2c15b83f303ee0a3c185857f057e29441e082a503421bdc11b859f0bfe087a215c87b083a0c444d640a3943621ec1ff878b0686028c21b842b0c4e2062051c0a307fe21ec1a184390f16251c2b785830ed634ac26389ac88770f1c103441d943e10ec20e8a010a36261a20ec43d0f6e1072223c317051e0f4c22a82c50b9e2b8c3c284e6887f034467a43499d660d2221ec43b083a0ffc43d843d0aee063c3598f31087e272c4d581fe887f265c49b89bd01ba28e462a8bdb13f618ec32e443d883a0ffc2bc818f13ae1f2221dc41d1e4a244221cc5510aaa27ea215c64b0c92270a212c7530b41107620e8a1b10f610ac3c58424869f145c50940198a960d3c4c5876d0032160c2b7893a869f152c4698a85069d10de18b8d5488570c5c43d878b0ee5109631284bd18ee280430a898682ff16840bf87148847152c2c18d770d2110563788a3286fb0df449180e112750ae63e0841510ad0abe15782b90781107643d8a1b135a28042a584ad083a251c20fc56f0d8e295a20ec87b143612b44d6830f130e028c48880b3147a0472051c3d301460ffa20ac5c90c59028e15f81a10afe194c5f1895703ee10440518673132a0f0456d8e9d138a169c2d68812882705cc0f5441182e2033456d43ff81ee287a1b0c2cd10cd03de46183ff01ed0d761e9828f1c7e33f201dc03b0bf903de43d891106a2104407b8947031e18a42098a0081ef07dc3c88ad301ee280428d835d06c2261a209c3cf141615cc06f8518882321ec48889ad06a2063c35987c90822251c06e80ff045a29ec3078845045e0d72208c87b0f921acc0c781f70af21e4456989950f1a08b45d6800d014e1df42ce84d70166363c117855b13f602ec3e1440b8aa2193c11e411d823a109a1ffcf2506a10ff623284e087c7074460b437d81ba037c4ce41458ab205121b0ca2d1a82070a1afc32314210d7649889ca86a3017c50d434f8e7223b21a5c1f707ae0084358833305fa391470d43418f221af40d080e481471ed478980a302010cb62f9832c865f1bbc3b58793084e298c2c1432d9b1610d403a822486570f5c78b421182b20e746a341758bfe17142e1896082d708440ba83b5018e03040b5416f8afa39346b68f3302de1af217cc4cb036a05b43b741ad834606b408c416b82d60b84080822485c303bc075802485bb0394112405385b2158c1128229036614ec08c8053059d0b660778f4685af15fc09840118ac20042167c09b1cb904c61ea81308587016c3d042bd8d6612842c742b58ab63c8a151c55d0d5d0a7627f85f306b90a6619283a31e39096635a855d09ad08ce04981e8846319c4281422f87a2376a111c22301c2037449f42239342037c493420f856a0d12105cd7906dd074e0a28a811155014e08c81d3015500ee01d805284071a24198864b0c4e31720efc3e30961076e01281850316031453941d580960eba0e0c3df042506e62a8838f1de5069e76887e11df906260798306802300443d4417980222a5a0b7c0110f59050e00887ae827f00443eb4139802221ca098c0110fd5048e00887d28233004425540138022004a08ac01109e9044600887a2821f00443cb410b80221e22083c0110e35) (ReplayFast.packedGroup 6 0x1a7411a82410ca203f2199c319051e13345cd8d2501920904241422d86360a3c11680cb04610cbe1e78549065d0c3e1d0825c85cb15ec1eb86b10bd21b6421886a91d020bf41d48dc90d2d0b4e1f2824f05c908b61ea80cb0fa2137456d403b8aca05e2008c063045a0044169830f007602d44d981518a92054201dc30f05a600ec008833310a90c3e169803b0006254a169c01100760b4c1ae830f0a4223221aec0030a42226a169c2d310fe0cce28d84230ad215bc234847d0262148441142d38006212a0ecc87f0d22212a099c0b5151d02de2b680a19af2055a01dc133002202dc18e862503b208ac2be8e4d0ca603ac35e812d1c62028401d804d15b50766008813303b239340dd812d02520ccc63f40b7816e0f54169809509c50b4e099822a816f00442768521119222e405b888483b313b42908881112202dc20a41338266051e29088a0826715bc2a485830ed634ac1f4821d032212546d7876d0de2076422a814714c204cc225857b1c2631fc61f869f152504ce18e813308962b1c1ae41478a9215bc2c1876b1a5636bc1f4849501b208740c8845508b6112c2bd84c51c261134169869f028d116e2a4856f0b061dac6958daf07d208740c88455089615ec26284ff089a117c230821e86bb14841ae4455894e112a20ac52111110b561e7853883b310542c084550c0a0b5453081d885ab13142bd86710b5612c422d42d385a629b45f982d517dd076625c81d888b73a3427e441791361a4446444158b0212e463f441381aa2e8a200c8390c86212a1aec8830c86225219fc56d02ad0b4e67c8ce305a62fda199cf1f0b320fc428240678d6210c2008c57b0d621aa433481790a6e1aac2f6801107ae019c713859d0c1e1a5c32f83c1067e17a218ac4ad105d055e2a48a8880ab01540ab4269894609a217cc49d095d08461e382108597116c19942bb874e104a052c0030149097618b8d2682130414084423199fa0a3c18b83bf07a61f72116c5210fed08ae290888e82c70fa426a415188461a4430a852b1d75051e5fc8ce505a633ea037c3d900dd02de34381f108f215b42a4851715121dac3b6852f0de21e5421381510e7234d405b814702c6191c372840082fb028435e40958afa0be404a80c701820b84050822a812b15f417c809505c208a204ac3db02fa0832031c521116100c629088ba800700c476a803100c62a7c03186b100063d241e9803119fa10dc18b828f0b020d2425e833318f621641a18231088d018e031809500620c5c69381810742000c1e9822d051e160425e8333156e0d141628231887e1fba116c03100c60c5c69383a1051e000c2c081f714a22aa439384bd06660cfc15d8e2d1032000433a8c7480c7018c338857b000616040188095097a0ccc55b835d1c25018e031803081f31a7c413406f8f2a08b2018c0f900de0f4c2bd86a90d560014033859d05262a547908ea704ba00c40078249187103e603780030af60c5411884150b0212f419981d90ff617fc2e484170b8a0b2c07c81e509cd105628f8864862b000c7ac41d983b20fc420a406f80de000c25b40058af636dc002406f80de0c542bd8a610fb219c42f889670a0501be1e9857b0d620254238849700de0104335814b1b99125e0018581097a0ccc2cc4471812a15ec001858107e20ae403784bd00820ccc07c441598ea30fc1368c48812b000c234404380de010c04a422d9dae10520efc9c503bd000e0018ed504590d96142826b19d50d8673685eb08e108b6001822d1c790b2e49e8b5084d315b4764422d845a03fc2be81f714b6000c1e980671b6e1aa4336860b092e07dc1e983f7132a0d8212ecf21158a37b2116c0031c9a1502069c1e303c201441be4067845a3ce2001c06701a62a7c00140d380ce0c5c0848003086e3d2414783d30b02135c06982a70a32379c06286dd19ea0df403a82518af61a7c28340d3862e124423685f114d612f40694047862e0a3c1e9804680c70ea467e40038af6019c18b828f07a6160425e810900061f641178da901fa0b2c67e825d03760dc467a841d0f4e087a001c3d300ce0c5c0848dc108b6160425e828f05a213b467e800304ba37541348c130576000441a82ff187e018c1b285e104a21c2c3ad86670c6a18dc11b833f18f50aee34f866d104d09a60388d9284bb0c5c248825d01a5000e67e83d31b820c5c1478a5104d20cfc54c869f000631ea134c31707a6138a084c0290212184c25942238c9a2512033c067044508c618a8a61036208c2111c22301fe15f47a48a79132a06ec3f18f1f07e20ae2111c2690576393425482230fd2268215dc4a91c9a0fc41118bcf073e0e541cd87fd13b20a644e0426987a60aec3f380d3189200f42d18c3f04d213e462b45a380da1d7415b809489f32adc130826d185a31d42e4820f04910aee1f88c57057613e42bd87d9106a1d7433680f9197a076227cc4930b450aee53e8b51057613e22d7c5330a6213fa2d5c57b0fb1168e0ec8e4b01f330fc07c8c568b332d44624826b187d138e7a481bb07520fca141c283050e2dda26fc64b144d010e021803f09c501be035806f1da504365eb8c51021a2d5a0dece0901a206f2226c57b0eca361422644558a42137a023c455008e0b1a27ac0dd09e906f652181bc8b2f336c67f8267196515061118bda85530aa42a0827114ed))) (q (ReplayFast.packedGroup 6 0x2b4014406380062802014c691079a18541554011941e146c4bf4003828e00a42a4821d084600441d3857b0532018c0f380031aaa260c18e81d906fe146c534896286ff29a44f241d98c4a245c47180e70c2a0e5462d4003800607646af84008667206c37887951072190c221884c83cf00a410e81470a92018c00883a70896079c199421d8052051c12d8011074e15ec14c898308ad018e48180108053018c22d814700520e9c0f383e90ade17a4483848702f6202c0f58191043a34ac1bf8d9c864f147c4f741e7864e05cc78980c1018e04641be808703cd00a6031845b028e1184014890709a6151a014c00310d615bc263841f0dfa12ac378802888c3000c69d8f350a8a0cce3128581059612f420f833288b7096c49c445794d224ca22ac8431242235c7a2894085571e4c3cd872b0e260c8451282aa889b145c4bc444b88920292211c4ad083d106607180dd10e9105e2a5854d11ad0dce28b891c86ab148428b888509a62432112c22511850a5e28b898484df1f7c4204147828e263a0d6c1ad06a9051e0a3826f08ae0e9c0bd880b0a3e264a137c1cf028e09bc22b834312a623a428d899884df09bc28689ac84df26cc0a384d308ad013e027841884b7096c14b826e86e3169c4c8432d816602c44aa425b84b60a5e2bf805f052e2f8c15f865301d604041ae808d074e07ba17ec32d18161c8214bc05f04fb3d24790850d087109ee28f88fc84e715fc71787210ff6396a138c8710f8109be7a482638a1a272a12dc521114909162868910839f1434052413b83ee0dcc1bd83ed07820bf4390413586460f9452e84f0825f0f5410041299d5a193c0af8f3a8073003c00581c6803f008418e831b0c4a22dc00f80390dd204bc0948135048a073c09d8a3f116e18945dc8c2d197e121450242458dd2124c3ae85ab147e001a0e7c1cf048a09f41318ce6848b331c1388ca2839f341465c826719bd00e618e80391d62007c0108625116e0c6c45785eb12ce3ac401088b70c4a28fc65c8b65183a073c0f6811a8073007c010831d116e189418d8039048a090c2cd800b04b609cc1378271050e2dc2137cce704de2e1a01cc039052e09ec13e8b86852f2e0c13f8d04807332e4663828716c9007e010831d116e189451f801f1d6230c200fc021063a0c6c1f88a3f07d622dc312801f0dd204a409a80071b6e0ea404985fb1901007e55d801f06e200e412282430b3616740068633052e37e435343719c520dc4353860f1bbd007e55d8a6f003e3cf412282430b3e1674006800f0dcd09ce6828b8304e6337a0e8cbfd03a22d12081c00d0205104e064873087ff07241ff402180ce0082203c07703d90ade18e82b686ab086c0f3425581da3d52010c6b1004236ec790825480433cac51f83d70d62139418d89af00423a9c4f08a6f049e308a010c31b135e0c2c3588a0d1312231401089490e0618a42898e3d14350ca633086e9026d0b961d0832506aa17fc70f85e705bd00860fb87bd00422f8c0dd82e481fb1a7c19480fc86970d2c5f143ff8a260ffa1ecc09303d90e2e18c828f0805026618c828f013105567a88daa8133055404c43638a1628521aec16902ee00921a8c3a907f50a8e2ba82a2862b15e42ad87ba82fb15f40be430f879e1ee2092c4910dba0a9c28c411b918a3bbc46288b10236189446486b30249097e3138406824b0d8c44d411b91621cdc4648f25105e155444283cf03fe02cc3778d2b061e223c3c88ad301b20f4c0c787c90d663afc12f83f7175a0c2c53a81250236099461c430f8d663b544508daf11710b4e0fa83df1b810b3e39482d2844b018c2c0850f06a1066e14b819b04490a4642f80b112b9041e4bb8f4310d9026e1ea848c80a70b6402980eb017a0b3c04d83b5018e046408384c884a30e8406d41a78946282a074c3d503ea1ac477e8f331ada2f042f481a71c4e03a435383c11bf23c3a010c57f0ca60afc5f181f707ae00842f482fd09b10896422872082c7128c0b1405f80c6017a067c3d914e20a4419281f71482090411f80cf020e1c841c58224846b0c74204422b820e0afa0abc2951bb5054606585d7063a2b6c29884090ca6369c35e409981e61cf428440638022018a014c86b1e8625d2008c52100220c5404c80110b0212f40018521005205442b681570eda1e54115856d02ae1db4378864301aa208c05a8ba282a302640088581097a000c2908029105202d40a888bb02de104a115c16f082d02661ae8011805215f4401801080631db419f40298456148401483150b0200c435887768063152418a856f0b061db43ca8003082d00a629087f70ade1524014858300621db401d86f1084500c62a485830eda1e5420b4029802200c43588028806315242b780110fee160c3b6822d063600c4187859104ba28b4147831b0462032404c823501e218c423686f71cda094429f83450a490c3e2a4856f0b061db437883d3089622b444388a707ce10ec2268494806315243fb85830eda1bc43b5875507a600442d5830f0c52112c4438031114e11e424f843b089b036405684f68897262c44244239136190c4424415895a108a1f0c91f0c2a252a199c81b18ed02e641880b91079018607680f1004900a62bd86ab0d5219a4318828f06320f840148061148900a61f08319051e28b4199853700520efc30980c91a4a) (q (ReplayFast.packedGroup 6 0x1418e83d307e600744c9809713a627d4530864b049e087c6e6809d1885039e28680031375025e28689f08063262c0184075800a160418e83d300ce01d4002801d01ce019c1e9831d122e1a1c6aa88ef05aa0c8c286864b1e5a24443c987990f363d2438f875111aa3c0c0f983e704721cac14582c5058e02b430989050d26242203ac097019611241068411026e05040b384b9080619cc03a845d09de052c47382c880cf019c00240ef937e03f44e040b7863215ec77b80b70d3e0324061837d0a0102de09b8a8b027902861e3812880ff0f4417240378aa23bca00ec3d3056d000e19880028023114c0c54005806e15bc0028011068601fc00e80a112b61ce43ce87530222160a050c0a100222632050c0050ac20d0c008801d02f20484286897111be25644bd887b04160cfa03fc54d0a92236a01bc157002300141a1807f0ade03bc00880370796153416583ab0b06206c3b686f10f2a0ccc3478106806f00142b0801100fe03bc2b782cb075605e4286887a8023048403f80ef0ade00dc32180a1002100de03f803701de024c00e81210a9a15bc4fb89bf140e1ce43c9879d1a561b143a98daf11a2160c05b80ad09420c6c0a0412182420012077c0ef000a0d0c00e88ef1e5a1e6438f816b048903be0028343122e00141a1856102f2091201bc0370a3e03bc4328f4513d900de01b8005003a03bc2a683cb0a3e27d44dd823b0c961ce4286879913e21c7c2ab8f0313a503be002834304f500de00283d70ac217a43588ea7091a0cac3008a6f0c0a00da03fc005068601fc07788d510823d1449f40ef800a0d0c03f88d501de252c090c3d70ac21ac42468ea7065605e434d87e11c4e367c35340ef8a3624e2074c1431a66009206dc81d1915001614b80e903fa145c002801d01b6271c4ff8a190e7214343cc80190e3e05aa06dc0e9000a00742c086b101b60812074c51701de03a448640ef800a3d62074cf451411036e6b68f330aca1ac42f4832b1dfa07947a8877f097a05d423b4005803a001407486270c4a04bc28b8a19138e22fc0bb400581de048406d8517000a243419381d9074a28644ed8d4d0c9605fa0ecc09307b2202c0ec81b102a60f9c26f89dc800b145c090801d07ae0c9c04986b117821394002860683b315bc0f781ed02a6064455881d882d7192c1e6823b073605ac19a80e706420e9478e41ab8c9a28620bfcd6902d505de325823b199905ae1e2823b1e05058e1cd833482af01fc48f411192ea128c4bf40fd8a92058a05bc9a1133202dc32140ef803a145c4e340db856601fe06d850d12ae01fc07789df00fe143412d82bf03222f8c06c80ef02d60c8c1c980fd07ca0d2c4888a1f03e20f1c3438f2d0f261d54391872b06ce0a3416d897104d225ea07ec07f0a1a03bc3de89ac81df3d2c07780eb013e06ac119829c81b73d24286834b003101fe7a48120805310cc2b3401d866200a402f8f0100be036c00e83dd00fe05ec6dd83530caa2a341ac835b07e2139c2e680fd0fc22a6203fcf5900be007479a805f01b600741ee811100fe04841aa8517130a153414c41218a1a0d3a03fc0db00fe09f41b987cb062602c47a786f50dc209bc0904111864a0e8c088401d803a06040ab401d803a09f4552817702fe15bc0ff883b10da126415641ff80be055c0bd801d074e21e4322827d02ee05fc2b78aa515421e743a982cb0b0505fe42188310a3620fa0bbc05f02ae05ec00e8aa5109a20cc1e783a710f219143468847109205a63ce8753067d055e7ac801d803a060402f801d02f6055c0bb856f074e05a443c864503fe15bc1238907121605fc47c42479e8a0eac25689f883ff152c20a8aa1129e1e743a985a111fd05de0ab805f003a05ec13e83a710f2191420b84551542253c3ce8425119d055e02f801d02ee0e9c0b481ff00be05ec43c864502ad07fe2a5854d11c9055e0ab898102fe25920abc15711ba34d43ce896d0d8a07fa0abc1570b420f9c138876c82ef09f420b88cb1242094c3b685a11235007606d827d00be160414083db02e605dc1d38d3b15b60aec10d83f70a6614c4706803d003a00ac1dd82470612227c34f82cb097a3402140c28102d20a445438517053328240ab8f4507ce23ca148ca8705220f9c0ab844c8523145c4af416980be05a406d428184fa0aca138c6f111b20a4421342538de204cc213417782e60f6c19283a3043505a61d383d1064a0446088821a826704cc466891881b7017c1d380da82af12a406f849481b717a406d4111864a094c0ab835c81b7017c0f7817702d21dd40f6827d07a2036c088857b06ca06bc71a82b88223071c1bf807704e1036e172805f05320c94129815706ba036c2ea8357022229546c584730b020be425f828118ad044619283d105d2273c4a68d0f05da16b46d482f50a7a04420abc1fb02ad091e4048247149d0076789801d0a5a071a1bfcdff10ae01dc0e38e35001e2eca141c0d501550a061418cf705022e1213ec05f1e0209f2148c0b305210d96318866d10690aae6ea84e8844b165c41087ed0b2d08763828e7e840b160425f82f918fd079e2f7836514ca33fa0ecc3cb0a9a0812052c07905f9018e1e88a3480531434001c0030052029418e8d55044900a60a3825b0006251c1f481f307a2018c11283a71206261c50f828d0d0e146c48881731e26) (ReplayFast.packedGroup 6 0x14e14f83af033a28ec517826d146100f60fc81fb02860c6c1798317006a0094038803d074e090c1608a2a809717dc438840e807b07e40fd814303d9004e2fb8eb1081d004602980110afa1af40da81310ca639340b781bb02460f540b48625007a008c04a82e10232004c106804b0f9a05ac3138ccd17160994676403d807a048c0524053807a048c05280111e9206ec04a83a9046900f6008857d0d7a014c1ea803d08a2083408281b51e92194c726812306ea009c0ed4053802215f435e803d08a20414091843d062e12f400987e2807b0044091816f02d2189408284bd02fe31da009c03f007a2b6a008c01100ba030c0098053057e1df43f9405380260f540298cfd051e016c066818b05ba028c072808c80a7014c009801100ba030c5f182bf00e20bbc0c581c280a7004c1ea840900a6016e109805b0a62194a029c07b008a014c0b6813880a7014c03dc0130022017406188e10585014e008805d0186011416b8df3057d004e15f8be3036e0454008805d0186046c09183fe8023048c1ea80210026014c16c81a50282083410985310d7208a435e80eb025a01ec0d9810b0812360c02582fd027612e40a5801080272f8c009815101e6031c06082e10336062a009c3d5041a084c29882290d7a03ac00981710809050609183d505b2069410682130a621ae411486bd01d601ec085803f000605020d2c0c7018208aa02dc20d0426369c02d418b87aa07d411383d50a6213cc3d0417f828e129409e40318aa200c20b9c3251e2605cc22483db0359049601380a48243036477340e7813a36bc0a3409781ce021c04b411d8cc61f22043c01f114a021c28989ca810f039c090811d09a2048400f88a50d12049447780bb02b6189c3248c0c803f007c49680871e92272a043c087003e24b407381210851047678389c6803f007c08e885b01ce020c7778df713a2156c31285a904be271a00fc0e7023a1cdc42d40038006007a010c0030041046e001811a82f3000c2fd41778006228a0bac003147d05ae00185d282d3000c45b4167800635fa0b0c0031435055e00188c4828f000c506413d8006281209bc003142904a600189f2823b000c4e68eef13a21acc09288ef0252256c75f8ed50616263c06e8003139a3bbc4e889bf01660af408e41299382049447785591e861bd43a8848f137d04960018f251399048600186b31399047e1f18b5a820f0a3c4a88d5081c319b452c40d78aa607a2062c0031225025e77789d0810f142c4e34085810a24ac324892e810b192c111407d8cfe312a01dc03b0ba2341c33e8d128077191433b85d10d02342200bc00301c1005620880c300ba3d241ef8015051e021c76a85150a3203141be80970af6041a00ac411018601747a4803b0abe162c04284bb018601740d78017002a0584216808b038203fc03e403b8006035c20880c300ba0d0c01d8671024a189c2e9811f02420fc4070412187be07d417881c1002a077a08fc0c300ba19c42bd898308220f7c0fa812903be04840b381a509fe07a4231811e825304a4045880c824b000c01d86270ba604da06bc0030822030c02e8f49068600ec31385d3026e05840928167004a03fc06b4137800617ec3028c82825310b4045845c824b10441ef8d1f041a113c237407d9c5201f2090c3df0a66132c10a8514823f320c621826d18a10446001811e820315e41a040fd862632c207cc003131103be0018a2081db000c4a440278006009a073c0031399038608f887c81931544327875f0f2a184426d847f0815030e792800306860d8a05bc00313c10296001887c813b000c4d7408d80ee11b2043c3170f49017e421808d1251001627a80868007000c0e7800500bd025e14783170249023607080dd1281021e20c885480eb01ac0df4067859e013e1c7835e80630f1401840398072126a018c64f0c2a08f2014c3e90855000e001805e803b07ac0f68087013d000e03a800500060a3c18c81fd0b020f4c00e848d19fa10dc03383490062098c2bd83650a2a107441380b70c5e1a7c0768dc70a0200a41be80c9088d00c6033800500060f4c03a83190a2e013c50c89fd00622822027c075078e0014001843707a60a3c18c8067069233f4246801d009e15bc2a68447015a03240618207012e1bc437c876d0f3e160c2868d4d034e280a027c005000610dc04c892d000a000c04c82b3000a000c21b808d01260f4c14783191e560d2404c8cfd071a007403a84470192030c0278932812f15ec1b2837d01f2384a027c3231296143410c894702a60df40f44003809e051c04b850d000603ba04bc04f04b61434001892c809f01d4027808d0126001404b831d07a6007479583f3071a02742b783c7141e27644fb86870c960c8c1978a271dda06a204ecdaf01fa1bf46ac8a06812f01d4002831d1e5626844d980971331013e002808d063a0f4c1f9838d1e56007403a80930a9a013c04e8005011a013c493409d929624cc6a6864b049e0c8c1f287931dd21c8c0a98eeb06cd013e18e83d31e5600740498be3057e3d2407582730202029423980c9009d025e0b48d4c811b147c002809701ce10dc4dd8005086e0c641e9809d0ade01d42a689f51a9a262c3ce876d0d8a160c21d84a1015a05040468518820f1a7c28040e7812e001418c8f2a813b001404c8934812f147c033860501ce)))) (q (q (ReplayFast.packedGroup 6 0x760398156800f001c04b805700a602840018409018a0204076801d015e353202bc08101da07cc0038097014200a4088805702ae02fc06287a5018600541858017087203e406e83e9078a0a343588f1d0b5603bc19086290d0e1cb205fc0290222001c04b86b101de35343ce86c506de018a02bc02500ad02f62aa8062804b0094014408192ae02f40ab4007804e00a419280530042028400383d100ae055c4ab817301da020406240bd8376144c0b040a1874a055c05080290042015a050c15702221ac402b40878ae6051a02bc0ef00ae021c0138bc500520c7407c8073018a018628d806280af03bc49880c5002203b405080610a3a015c09b40a1814224c4062801101da001c0b385550e7202be3c98d2b01cd028619881110052000c6c189310189020623d86fd01cd01860148027012e0564062815d026e158c0a987a080af00a40138097073202040e4805703ba144c0c8819301ee129c05b4057804e025c32583c90dd61bb4695871d0f2a0cdc05f87390642149c16984c70139001e18d801d000e15ac359852907f60edc1bc83011d7e1acc02b812b1bd5016632581aa803f0edc294401d863600741fd801d000e3b5418d8d830ce219bc029856b06f20b9c06280570dd208940ab805907fd0076003867100a615ac18d869f003a0de41d283ed060e031c07880c5017a0ffc08d401d8636001c34f825500c2014c2b5840907e633f41db8303070600740ab80c1018900760ba801f018a028400e813680c315ac1cd801f0ad605da003c7c90042001c07740598d1226c472784e702d2018202bc1e71d6201643ac826100ad001e0578007074a15ac063c157018324c404340bf810e05d419c40af8f92001c344838d0ad6031404b822d025e192c1e4817501f205a431280630d1633342aa879b0c4e08f43898ac707623c2a003c31b08120fec00386b30189001e18d8f1507ae0fec00386b301dd001e057831b000e3c541db830501b20ed41c4819112d60f0c1fd8cfd0ad61acc076864b1a9a1e4c3cc8d2b0e3e02fc1d680b4817f08842b486ac816b05d40b140af8ad6025a003c31b07f61acc18d856b1e2a0ed41c382ff07a60f5c0b486250712001c73380da800f0ca40b487cf016a001c25c8093015d02d66798d0504f232e2003c0b5000e09d467840b5836202be1cf811a814b3a242c640a3816602d4471405980b2336a04ac31d1aad02364348dd0811307440eb81cd168d01ee06280738302147409b407182b22ad2031c06300e2025a031c13d00e61e4406c8ad303221f24331857702ce1aac31483d115ea018c32b83f7061627544cc838d0e2d01c609e8f25120a3bbc50381670aee01c408d81450de61c7c03d89d50422193c59d407380e2046c09e80890052020c6fb855b00e50226038811b027a3c9448289391dde281c0b38089133227dc06f808105d63b544ba408992720c4406e8071023604f43e486630aee059c355862900f611044ea407b80f604f2039c51d13f901c609e80711e62025a038c13d011a04f40388331011201cc4ea811713fa059c783408d9e4a2412038c0710279022609e80970726275403dc07b00e32804285807113f901ee03d813c80e704f47948a07074a025c101813d00e315dc0b38ec480d315dc147829309023a62030c1530f61016e285813680a700840774029814a00a4777887e80530294359805b012e192c029882f073a00a44208011107205642ac80611dd22182030c05b012e192c029882f00522104008883902b2029456987c906f60fdc1e9884b041221aa029c0a5005221047a4887b0a160c5443b4029814a01c4034882f014a01840f9808910f615c4029807310fe02342ad886b10ee057c26083b30192212c39283d31daa3a9c42988610dae00a2046c0531e360292044c0a50aea1eec05286b300c202942ad8069105e0a8c43f887710d60ecc42583d302be3a9c0dc886080d301a40528071011221840c983e700e621fc03080a50ab204740e94089814a01ee3598db680e73bbc05240719e4a20e2034c51310f5018604b805b814a3cc441785770d661474762887680a71acc052404997c603ac024817c80972bd41a84049863a0f4c20984e2807b063c29187c8806b29ac2038e34802f027418b803d01f2009c04b8017006a358201bc153006d00f601e809c802f0c6c00b40458ab208f201ac31b006a005e1f88016806b0c5c01a87190cc23ac45d286e91d8200f408883ef0402011407c80c5012e02c4024815f026e0d1c0b4404997322e5c1438b34808b0c5c01a86e91d621c645aa8c5b050e320201ec31b014900d618d8124806707dc1778a8301c90096358811080270f8449c4009802600940fc83b903ee00d403080f1015e00241f98045023600f44d283a106ee00ca01eca7f1456072c548403583f607dc07d801300e601a45158aad04d62aaa009c2f7006a009418d82f3062e004c17b808907720ef4024800b115200f472b840e80931654025403d89d6086a009c2f705e60c6c1de81fb03ee004c01a8d4f070900d61f882888027009418d82f3062e07ec0fb8d2d0752004a019c29f00a6002c05f4025806600943028179157100ce1dc80330a5100961dc803d07e600f40fc81fb02860e94012806101e2002405f8049024e0a7c1b08e34804b0e9c01e81f903f6050c01a802500e6) (q (ReplayFast.packedGroup 6 0x17e0fd81f90285004e06a801280b315dc000401d8a6a0072013c70500b10016002805e804715d405240138c4a008c0098ba6804b0094013406f83de071408d406788ee014a02dc55d000101667418e7f0601015e23a805380021acc2c780830975013e783800080931acc00040459e4a000201bceef000100c60188d150cf2346a018c67f0cee345a013c837014623aa012c32d0b25008e09980b9107d00860518901016225ba00ec53b0b19005e01982ef14e21012008c07705c63654353400787a20942001c059012d000600080ef00a60092000c6870002007407c83c5000e02dc0018157002203b40c983910646005c0d48022802f1a1c000801d01f20f1400380b70006055c00880ed07220c8c04e80170042008e00e80f90f261a44031402187ce07cc395828b13cd007600380b70006055c00880ed03260f9c0f9800107220c8c00e86b101de1a1c1e480210e5606a4145809d002e279a010c001003a1ac40778793017a1ce200ec007016e000c0ab801101da064c1f3800107220444014814700a615cc03880b480230044088801d005210c407c40118006055c0008011018a056400380b707220c8c358821901dd007600880c503e2001c05b800302ae00041c881111c3600a43318053003a1ef434381350139000604b800302ae001c05b8397000100760018157000e02dc0c88193032e03b474d81608003009c0148007016e00c40b0800101da3a6c2be8e4d004606d478f809d05c2093c61e8a7518760c3407c8049047e1c1c6e64001804e00a4029803102c20114000801d018a156401080370f2a013c0b4868e806f000c0ab8007006e02da027c02700520c742bd801d018a0f440298007016e1e54150898b1a6a090404e8a610cea18b41278c40803b000c00e4045804e00a4029800302ae0f3c03d4001800e02dc0018157004e00a4029851d026e060406280630a3603e400080378dfa00da000c02700520c740298181018a156426283d10de21e54022830f0542109c347804f0a6e083c1e8831d077e2904120813f0001013e30980ad000e02dc1f381f3004e00a4029868706420b3435b829b01f10116013802900a615643ca868f0de2109c00380b707ce07cc343847b06421adc14d80f9063a01ba01bc0871b6900c602b8003800600a40188027012d00c601b803101dd00de01b8161000e02dc33280c3018a0f1c191805b071a192c6a687930f321c8c38f86c30e5e0cd434280ed04ce23ec15f4037800600a4088805b074e0fc41f68097006203bc3258037002a0d0c10080f902ea189c07e4037806203bc00380b700b60e9c04b8f4901da000c01480c51a9a1e4c6958715028d00c60128003800e02dc04d80970646000c0298037018a0f3c0f8803100e61a1c022818901da0f9c181828b0e562492022c09d0136025c0298037018a35343c987230136025c0188007016e013c3318665012900de02d80a10102016c1c6803700a6193c2a883c9000e02dc19183310042016c1c6817502d208f2018c05300b60e3400380b700ce026c04b8323008a03141a1822d00c604dc07c81750061011602d80530136025c32583c9000e02dc191806700420e3404c8ed500890266029809b012e0f2400380b70646000c03380991e9203b40a3857307ce07cc2bd80730d0e016c1c6869f134e353409b87931c2634ac395819104420a2c380409b874e016a04cc05b074e0584033807300b60e3400380b7012e026c06280af013211b409080ec815f001c05b809700a6192c1e483230042016c1c6804582ea05a4022409b80a6058404b864b000e02dc332806700420d0c04d822d025e189c34f817519a5019e04e862900b602bc331869f00ce028205ac0370189019e1988003000e02dc033859101f102be057809d00e6014c010805b000e02dc1d380970c96093c05a8f4902c221a474586650cb633ba05ac007016e027402d8021049e014c1d380970c960fc403980ed028e1a8c07188691d16196c3168cd917e233a4081827904923292057c09d00b60e3400380b71c3603b4354857b028e05840718ee701430e9c04b4095906a0582039c00700e621bc076824d016e29840b08199012901ce003805b00e602dc3de80ed07ce09341c680a10cc60e9c04b832306d21c9438e879500a6001c05b809706460f243258d4d016a0e2c06240a18af6038437b8e6d0d521ab428383ed05f60e9c28a4073849a0584039809580a6016c1c68007016e19941b68725074e1e5404b8d4d1d5a0314040c343026d01ce00380b70322066428480ec80b701cc04080290006001c18d809514c2095c0b0817b00b5025600380b700e629a400b408180e6005c00380b7072a001c05b824f05a230f4511886f01ba03b201bc053000e02dc06587bf07be083401b813680e7001c05b8817081203bc06283cf00e600a404a8d55012e0c8c6a6864b0f321c7c05a4073881203140f8881701de15641e78687000e02dc08281111aaa025c1918d4d0c961e643ce879f0e3e1b147818073047210e47a480ed07ce3d0c213873501f202b41458e6880e71024062881701de355404b8d4d0f261c8c00380b700e602041f2809c8103001c05b866506460e4c10c836b02a61b32039c007016e1024062881701de349c04b832307261cbc10c80ed02a614440f781290122043a02bc51302ad) (ReplayFast.packedGroup 6 0x17e04582aa8027022c0094057811603ca017c02f00f9011e045804680ab022c431404d811629e2025c10900f9010e04581bc8083022c21f40198116006201ec08b01a100ee04581828073022c48a403581160102018c08b1bd100b602c86aa8053037c03e4027816601f2012c08b01a9008e045831e800301640458787057e2f8c0fb80490d560f4457a8023010600b418f8e3100020b32011c0490cad008605c84e0803f000c025401580420cc400f80150c4e000c05d864d1809008650c801f92622434327815d0662189c00180bb0092303200ec46508350046045891500e9003e04580b9098a010a006c0030235002e31c80c080130fc4058400580b202ba001c0eb000a000c02f80bd018e020c249808f07a61ba415440058006017c0124003800a0024006800f0022031c05e80e301ee03ac06e87db00de092c05f800b05c600a4001833a80230e940068024801f01240028009013a00341fd83a5018a00f41db8026801b003c045800d07e201ca007c00d001200140f6842f011612ec02b400d80923c8407a808b001e255c15f8be30196068400d800d143a0dd2006c009001a0274002808b002210840c6859f03de25f46d8400f803a0024006809d000a022c008800f074a01ec75381ef03da035412583b7009a068c07480ab01fe0bcc47a400f8012003404e800501c61f6c07b8039017d0036002808b0022003405a8459001e007c05180e3074e00146c6805901ca154a00fc3eb074a0e9c07a80050012078403c84351b16169c4be83c100362f8c0e3814f01f23d44018401b8116029c177888c801f00340028e83001207bc0f6814900f210d46c5801b038e03c4065800e80370e1c1da8ea6801b00141f881ed00f2362c2d285a7086a07bc0a483ef016e3a0c004800d00ce0294056801b038e07dc5f180a90a86133c063809f1d3a2a6a00dc00905be0dc401d400d87e207b400f843500121164680400981c600241d281ed070607bc03f81d50f810026717800580e2181403880ef000a02e406380c3098a117c23280a1003618e40704005811601c401a83a7001a0ebc022800507e20fac07a80fb0046023403b838102ca0c7a002c07101fa00d41d383a500aa00341d7815501de3d24002880d01b200246f38859004202640018b3880ab17ac70e80d71c6900360388035074e003402a8eb1009201de04380b501f6035423280d2800b05540028e550189015603880490119001602a880d010a001201ac071012601c42ff85c901fa07b40d880350f8101c6038805f004a01c402980bd00ee0bdc048407180e201f608580ea80e301c408283a701de000c076807d18a2189c6fd80530186131422c801a80fb000c03e80ed820a0e9c0388785074a0fc4076853300562262085c06f005101c608581e9020a0e9404e8e6d074e087c44c83f1174a03d40388f0f055d04160f681050217027427d80e2820b07b40f7814900ba0134024804515bd008e05a8023198601c2081c51d128504061e9808281cf0cf405d401f894203aa00ac0150662057400f408d9daa023405e40098012039c07f400982020f4c0458009062e0a3c36e8103033e1aea081c28f062e09740cf87268203019404582a704621462032c08b01fd016e02d80648127179c07140919e92024c07f807780be024404980f700ee020c022853506fa0edc1e9828281fb11ac075402580920fea010c0210c9a009207dc0b501da117c2d7409b80b20392007c5f3001d000604d80008107020c000402b80560002043c087000101c6038800081f32f94000407780ee000207bcf230001007600e800081eb1ecc000402380460002079c2b1000103c612c800081df0a8c000406980d20002076c40d000100f601e800081d737ac00040e78e6e0002072cec50001038e3e4800081c3153c00040dd9d7e000206dc48b0001033655e8000819710a400040c99d320002063cf310001031629480008187381c00040c19c2a000205fcd8f000102f60c780008173156c00040b78d6a000205ac58f000102c62c68000815f162400040ad8b0e0002052c5850001024e0498052814707ac02f81e8814325cc1fe409d88e6014a042c859010a1924244409b9d021f2204cc099184a2e44529827f100e2efa04cc28504d609dc5d78b8f100e2eda041c6b307ed01be0418000805715d4736802b0889007e4878159002b27240ad88f0801f295401d400380020c2c3c7830b00023afc00082b5002a017c1858001155e35543138003001e04141858b57021a044c5248cf51751005602f8015061600045578d55020a007c02e862716ae043408989e31751017615a8000803f000415a8003861600045578d55000500561858001155e3554082834309163abc0b88409002a189c02f8003020a37bc086401181860172007c00f00220c44189895280230a94000400f80020c2c080800f0f2203d42bc86bd1e9239c4091810500a6050c75f80d50fc601bc008801f043901be6aa8eb108ca01440f0878e802311cc026806f0a520fb4008821e812b0f4404b408b9d960002043c55f0186103402e40818b5a1d5a03dc3d31d4d017e000805300be022c04883a7074a078c0f2818f0f921acc03b82e31c2a1f6c71784b50c7e3a2c1248143052a0f041f5822480ef063c6f58f23154e14cc22240739d860002038c46f0819))) (q (ReplayFast.packedGroup 4 0x26005800500120712003c05d000e003c00580f101b6005404b4007801e06ec15f8be301e207dc00581c907a20e840038325178a08bc00b80cf01022532007c0030205002e024800b0392011404d80ba8017011404d83d100160fdc0e488c707a20e846c881f717c60fe400d80e68017047c002c00b00a600640e48039003e003c0088005004200fc02281848043014c00f800b004d00160028027100a01b401d40058172012407180050182119c31e8020804f207c075401f800600640058943004e036c066801e804f072401c803f008a061a005c00300320724005800f0205002e02e80e30016009c1e88029100a0e8402480bd09260fd2014c0e3004e002c00c81c900d6176401a8006804f3d443138dc507ae02dc02d401f8006006446a899f129500660718049057e2f8c0e4804d143a0fec1bd801e8007012400c81fd042e000c0208063004e2eb2001c00300522f6a00cc00d00320114024851d009e243200cc0570092000c0ca80290392085c60b805f17b5000e00180451211000e01b8a0f000601844bf4003806e07f410b8049005a085c0328003023607f400c89d90326305c0218055005d006608d8db70032065460b80c906f60402016c069005a038c1e988f7062e041c0258041007a37e41a6400f80b2003a004c0590011) (q (ReplayFast.packedGroup 2 0x17400a809517c607dc01b80050016022400380c500360f040a6800f1d56000411b400f818a1e1c5f181f7000a002c0e2800701b607240078047075230d4018400f800a002c0e28007018a002429980890f0e072407581f717c6006c1e084c3005600dc06d805d002a009404b8345004600cc028801d1131) (ReplayFast.packedGroup 1 0x680030002001400480b90205001606e80030016036c00080370025000601b800b01b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22673 : (runProg 6 (evenMask 217) (s22673,get4 s22673 0) p22673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h60 h64 h80 h84 h96 h102 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4556 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,(R (R (R Z5803 u56 56) u102 102) u120 120),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7188 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R u20 Z158 20),Z4904,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1006 20),Z6178,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1935,(R (R Z7474 u16 16) u80 80),Z1935,Z1935⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R Z351 u103 103),(R Z5158 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1195 u95 95),Z6494,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2238 u108 108),Z7706,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3464⟩,⟨⟨Z504,(R Z5486 u103 103),Z504,Z504⟩,⟨Z1402,Z6833,Z1402,Z1402⟩,Z2435,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4716 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,(R (R Z5864 u56 56) u120 120),Z750,Z750⟩,⟨(R Z1763 u102 102),Z7318,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z4975 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z6258,Z1111,Z1111⟩,⟨Z2030,Z7495,Z2030,Z2030⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z379 u16 16),Z5220,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,Z6610,Z1254,Z1254⟩,(R u60 (R u44 Z2261 44) 60),Z3569⟩,⟨⟨Z539,(R (R (R Z5562 u56 56) u103 103) u120 120),Z539,Z539⟩,⟨(R u96 Z1440 96),(R (R Z6936 u16 16) u80 80),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2509 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4780 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,Z6018,Z927,Z927⟩,⟨Z1824,(R (R Z7417 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2939 113)⟩,⟨⟨Z275,Z5042,Z275,Z275⟩,⟨Z1137,(R (R Z6339 u16 16) u80 80),Z1137,Z1137⟩,⟨(R u45 Z2084 45),Z7527,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3328⟩,⟨⟨(R Z405 u80 80),(R Z5290 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1341,Z6735,Z1341,Z1341⟩,(R u109 Z2326 109),Z3637⟩,⟨⟨Z561,(R (R (R Z5628 u56 56) u103 103) u120 120),Z561,Z561⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z6995,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,(R u49 Z2532 49),Z4152⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4845 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z990 20),Z6090,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1851,(R (R Z7444 u16 16) u80 80),Z1851,Z1851⟩,(R Z2998 u124 124)⟩,⟨⟨Z310,Z5097,Z310,Z310⟩,⟨Z1167,Z6406,Z1167,Z1167⟩,⟨(R Z2183 u108 108),Z7607,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3395⟩,⟨⟨Z482,Z5449,Z482,Z482⟩,⟨Z1368,Z6795,Z1368,Z1368⟩,(R u109 Z2361 109),Z3729⟩,⟨⟨Z594,(R (R Z5698 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1535 93),Z7084,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2590 49),(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4592 u102 102) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z696,(R (R (R Z5819 u56 56) u103 103) u120 120),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2682 49)⟩,⟨⟨Z174,(R Z4929 u103 103),Z174,Z174⟩,⟨(R u20 Z1015 20),Z6198,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1943,(R (R Z7480 u16 16) u80 80),Z1943,Z1943⟩,Z3158⟩,⟨⟨Z356,(R (R (R Z5168 u56 56) u103 103) u120 120),Z356,Z356⟩,⟨(R Z1200 u95 95),Z6518,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u44 Z2243 44),Z7721,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3496⟩,⟨⟨Z508,(R (R Z5499 u56 56) u120 120),Z508,Z508⟩,⟨(R Z1409 u95 95),(R Z6873 u64 64),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R Z2482 u108 108),Z3855⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4743 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z774 u80 80) u95 95),Z5966,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1789,(R (R Z7401 u16 16) u80 80),Z1789,Z1789⟩,Z2787⟩,⟨⟨(R u65 Z233 65),Z4997,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1119,(R (R Z6294 u16 16) u80 80),Z1119,Z1119⟩,⟨Z2039,(R Z7500 u64 64),Z2039,Z2039⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨Z385,Z5233,Z385,Z385⟩,⟨(R u93 Z1287 93),Z6654,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2299 45),Z3577⟩,⟨⟨Z544,(R (R Z5568 u56 56) u120 120),Z544,Z544⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6943 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2513 113),(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4805 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z933 u84 84),Z6034,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1828,(R (R Z7426 u16 16) u80 80),Z1828,Z1828⟩,(R u60 Z2958 60)⟩,⟨⟨Z285,(R (R Z5052 u56 56) u120 120),Z285,Z285⟩,⟨Z1144,Z6354,Z1144,Z1144⟩,⟨(R u109 Z2116 109),Z7553,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3351⟩,⟨⟨(R u65 Z434 65),(R (R Z5303 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z6779 u16 16) u80 80),Z1347,Z1347⟩,(R u45 Z2331 45),Z3644⟩,⟨⟨Z565,Z5636,Z565,Z565⟩,⟨(R u29 Z1507 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2552 113),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4869 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z994 20),Z6114,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1860,(R (R Z7451 u16 16) u80 80),Z1860,Z1860⟩,(R u127 Z3037 127)⟩,⟨⟨Z325,(R (R Z5111 u56 56) u120 120),Z325,Z325⟩,⟨Z1172,Z6426,Z1172,Z1172⟩,⟨Z2187,Z7620,Z2187,Z2187⟩,Z3427⟩,⟨⟨Z488,Z5467,Z488,Z488⟩,⟨Z1382,(R Z6805 u64 64),Z1382,Z1382⟩,Z2382,Z3756⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z5757 u56 56) u102 102) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),Z7092,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2604 113),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z5838,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1735,(R (R Z7298 u16 16) u80 80),Z1735,Z1735⟩,(R Z2731 u125 125)⟩,⟨⟨Z182,Z4935,Z182,Z182⟩,⟨(R u93 Z1076 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1950,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1950,Z1950⟩,Z3183⟩,⟨⟨Z363,(R (R Z5179 u56 56) u120 120),Z363,Z363⟩,⟨(R u20 Z1207 20),Z6546,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7808,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3527⟩,⟨⟨Z512,Z5527,Z512,Z512⟩,⟨Z1416,Z6889,Z1416,Z1416⟩,(R (R Z2487 u80 80) u108 108),Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4751,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5982,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z7406 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u127 Z2831 127)⟩,⟨⟨Z261,(R (R (R Z5025 u56 56) u102 102) u120 120),Z261,Z261⟩,⟨Z1124,(R (R Z6307 u16 16) u80 80),Z1124,Z1124⟩,⟨Z2052,Z7509,Z2052,Z2052⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z392,Z5253,Z392,Z392⟩,⟨Z1307,Z6674,Z1307,Z1307⟩,(R u109 Z2313 109),Z3594⟩,⟨⟨Z548,Z5579,Z548,Z548⟩,⟨(R u29 Z1477 29),Z6947,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2517 113),(R Z4088 u102 102)⟩⟩,⟨⟨⟨Z87,Z4819,Z87,Z87⟩,⟨Z962,Z6054,Z962,Z962⟩,⟨(R u44 Z1832 44),(R (R Z7431 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2979⟩,⟨⟨(R Z295 u102 102),Z5066,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1148,Z6366,Z1148,Z1148⟩,⟨Z2136,(R Z7563 u64 64),Z2136,Z2136⟩,Z3373⟩,⟨⟨Z455,Z5426,Z455,Z455⟩,⟨Z1353,(R (R Z6785 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2335 45),Z3675⟩,⟨⟨(R u44 Z574 44),(R (R Z5648 u56 56) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z7074 u16 16) u80 80),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u113 Z2556 113),(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4878 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z998 20),Z6130,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1867,(R (R Z7459 u16 16) u80 80),Z1867,Z1867⟩,(R u127 Z3044 127)⟩,⟨⟨Z332,Z5125,Z332,Z332⟩,⟨Z1178,Z6450,Z1178,Z1178⟩,⟨(R u44 Z2194 44),Z7637,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3452⟩,⟨⟨Z496,(R Z5475 u102 102),Z496,Z496⟩,⟨Z1388,Z6813,Z1388,Z1388⟩,(R u45 Z2395 45),Z3763⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5775 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 Z1650 96),Z7104,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2614 113),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4660 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R (R Z5848 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1754,Z7307,Z1754,Z1754⟩,Z2759⟩,⟨⟨(R Z191 u84 84),Z4961,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,Z6242,Z1095,Z1095⟩,⟨Z1986,Z7489,Z1986,Z1986⟩,(R Z3207 u125 125)⟩,⟨⟨Z372,(R Z5213 u102 102),Z372,Z372⟩,⟨Z1230,Z6578,Z1230,Z1230⟩,⟨(R u44 Z2255 44),(R Z7845 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3542⟩,⟨⟨Z531,(R (R (R Z5555 u56 56) u102 102) u120 120),Z531,Z531⟩,⟨(R u20 Z1427 20),Z6911,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u49 Z2505 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4764 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5998,Z883,Z883⟩,⟨Z1819,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1819,Z1819⟩,(R u113 Z2921 113)⟩,⟨⟨Z267,(R (R (R Z5032 u56 56) u103 103) u120 120),Z267,Z267⟩,⟨Z1132,(R (R Z6326 u16 16) u80 80),Z1132,Z1132⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z7517,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,Z3318⟩,⟨⟨(R Z401 u80 80),(R (R (R Z5281 u56 56) u102 102) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1333,Z6719,Z1333,Z1333⟩,(R u109 Z2318 109),Z3620⟩,⟨⟨Z556,Z5611,Z556,Z556⟩,⟨(R u93 Z1487 93),Z6954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2525 49),Z4100⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u84 84),Z6070,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1845,(R (R Z7438 u16 16) u80 80),Z1845,Z1845⟩,(R Z2993 u124 124)⟩,⟨⟨Z300,Z5090,Z300,Z300⟩,⟨Z1160,Z6386,Z1160,Z1160⟩,⟨Z2156,Z7575,Z2156,Z2156⟩,Z3384⟩,⟨⟨Z471,Z5437,Z471,Z471⟩,⟨Z1357,(R (R Z6791 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2339 45),Z3690⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1531 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z4314⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4887,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1002 20),Z6154,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u45 Z1873 45),(R (R Z7464 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z347,Z5136,Z347,Z347⟩,⟨Z1186,Z6470,Z1186,Z1186⟩,⟨Z2209,Z7663,Z2209,Z2209⟩,Z3458⟩,⟨⟨Z500,(R Z5481 u103 103),Z500,Z500⟩,⟨Z1395,Z6823,Z1395,Z1395⟩,(R u109 Z2412 109),Z3813⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5794 u102 102) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z7151 u64 64),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,Z2628,(R (R Z4454 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4560 u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z692 u16 16),(R Z5805 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7191 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u20 Z161 20),(R Z4913 u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1007 20),Z6182,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1936,(R (R Z7476 u16 16) u80 80),Z1936,Z1936⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R Z352 u103 103),(R Z5160 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1196 u95 95),Z6498,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z2239 u108 108),Z7710,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3465⟩,⟨⟨Z505,Z5489,Z505,Z505⟩,⟨Z1406,Z6834,Z1406,Z1406⟩,(R (R Z2459 u16 16) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z768,Z5954,Z768,Z768⟩,⟨Z1765,(R (R Z7398 u16 16) u80 80),Z1765,Z1765⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨(R u65 Z221 65),Z4986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z6270,Z1114,Z1114⟩,⟨Z2032,Z7496,Z2032,Z2032⟩,(R u127 Z3245 127)⟩,⟨⟨Z380,Z5229,Z380,Z380⟩,⟨(R u29 Z1255 29),Z6614,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 (R u44 Z2262 44) 60),Z3572⟩,⟨⟨Z541,(R Z5564 u103 103),Z541,Z541⟩,⟨Z1442,(R (R Z6938 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2510 113),Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4782,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z930 u84 84),Z6022,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1825,(R (R Z7420 u16 16) u80 80),Z1825,Z1825⟩,(R Z2942 u125 125)⟩,⟨⟨Z276,(R (R Z5043 u56 56) u120 120),Z276,Z276⟩,⟨Z1140,(R (R Z6342 u16 16) u80 80),Z1140,Z1140⟩,⟨Z2107,Z7533,Z2107,Z2107⟩,Z3333⟩,⟨⟨(R u1 Z408 1),(R (R Z5294 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,Z6736,Z1343,Z1343⟩,(R (R u109 Z2328 109) u125 125),Z3639⟩,⟨⟨Z562,Z5632,Z562,Z562⟩,⟨Z1500,Z7012,Z1500,Z1500⟩,(R u113 Z2549 113),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4860 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z991 20),Z6102,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1854,(R (R Z7445 u16 16) u80 80),Z1854,Z1854⟩,Z2999⟩,⟨⟨Z320,(R (R Z5098 u56 56) u120 120),Z320,Z320⟩,⟨Z1169,Z6410,Z1169,Z1169⟩,⟨(R Z2184 u108 108),Z7608,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3417⟩,⟨⟨Z483,(R (R Z5450 u56 56) u120 120),Z483,Z483⟩,⟨Z1374,Z6800,Z1374,Z1374⟩,(R u109 Z2362 109),Z3733⟩,⟨⟨Z599,Z5700,Z599,Z599⟩,⟨(R u93 Z1536 93),Z7086,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2591 49),(R Z4340 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4596 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z714,(R (R (R Z5824 u56 56) u103 103) u120 120),Z714,Z714⟩,⟨Z1712,Z7206,Z1712,Z1712⟩,(R u113 Z2708 113)⟩,⟨⟨Z176,Z4931,Z176,Z176⟩,⟨Z1042,Z6202,Z1042,Z1042⟩,⟨Z1945,(R (R Z7481 u16 16) u80 80),Z1945,Z1945⟩,(R Z3180 u64 64)⟩,⟨⟨Z357,(R Z5170 u103 103),Z357,Z357⟩,⟨Z1201,(R Z6530 u64 64),Z1201,Z1201⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7724,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3503⟩,⟨⟨Z509,Z5501,Z509,Z509⟩,⟨(R Z1412 u95 95),Z6875,(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R (R Z2483 u80 80) u108 108),Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4744,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z776 u95 95),(R (R Z5970 u16 16) u80 80),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1791,(R (R Z7402 u16 16) u80 80),Z1791,Z1791⟩,(R Z2810 u56 56)⟩,⟨⟨Z244,(R (R Z4998 u56 56) u120 120),Z244,Z244⟩,⟨Z1120,(R (R Z6298 u16 16) u80 80),Z1120,Z1120⟩,⟨Z2041,Z7502,Z2041,Z2041⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z386,Z5240,Z386,Z386⟩,⟨(R u93 Z1292 93),Z6658,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2303 45),Z3589⟩,⟨⟨Z545,Z5572,Z545,Z545⟩,⟨(R u29 Z1470 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2514 113),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4809 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,(R (R Z6042 u16 16) u80 80),Z934,Z934⟩,⟨(R u44 Z1829 44),(R (R Z7428 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u60 Z2959 60)⟩,⟨⟨Z287,Z5058,Z287,Z287⟩,⟨Z1145,Z6358,Z1145,Z1145⟩,⟨(R u109 Z2122 109),(R Z7556 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3352⟩,⟨⟨(R u65 Z440 65),(R (R Z5308 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z6780 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2332 45),Z3645⟩,⟨⟨Z567,(R (R Z5639 u56 56) u120 120),Z567,Z567⟩,⟨(R u29 Z1508 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2553 113),Z4184⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z995 20),Z6118,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1863,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1863,Z1863⟩,(R u127 Z3038 127)⟩,⟨⟨Z328,(R Z5118 u102 102),Z328,Z328⟩,⟨Z1173,Z6430,Z1173,Z1173⟩,⟨(R Z2188 u108 108),(R Z7622 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3432⟩,⟨⟨Z489,(R (R Z5469 u56 56) u120 120),Z489,Z489⟩,⟨Z1383,Z6806,Z1383,Z1383⟩,(R u45 Z2383 45),Z3758⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5762 u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u96 Z1643 96),(R Z7094 u64 64),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2605 113),(R Z4386 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4628 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R (R Z5839 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1736,(R (R Z7299 u16 16) u80 80),Z1736,Z1736⟩,Z2734⟩,⟨⟨Z185,(R Z4957 u102 102),Z185,Z185⟩,⟨(R u93 Z1077 93),Z6237,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1981,(R (R Z7486 u16 16) u80 80),Z1981,Z1981⟩,Z3195⟩,⟨⟨Z365,(R (R Z5183 u56 56) u120 120),Z365,Z365⟩,⟨(R u20 Z1213 20),Z6550,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7840,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3531⟩,⟨⟨Z518,(R (R Z5547 u56 56) u120 120),Z518,Z518⟩,⟨(R u60 Z1417 60),Z6893,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2490 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4753,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R (R Z7407 u16 16) u80 80),Z1815,Z1815⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z262,(R Z5029 u103 103),Z262,Z262⟩,⟨Z1125,(R (R Z6310 u16 16) u80 80),Z1125,Z1125⟩,⟨(R Z2053 u56 56),(R Z7511 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z395,(R (R Z5254 u56 56) u120 120),Z395,Z395⟩,⟨Z1327,Z6690,Z1327,Z1327⟩,(R u109 Z2314 109),Z3595⟩,⟨⟨Z550,(R (R Z5582 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1483 29),Z6949,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2518 113),(R Z4092 u103 103)⟩⟩,⟨⟨⟨Z88,(R (R Z4822 u56 56) u120 120),Z88,Z88⟩,⟨Z979,Z6058,Z979,Z979⟩,⟨(R u44 Z1833 44),(R (R Z7432 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2982⟩,⟨⟨(R Z296 u102 102),Z5067,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1154,Z6367,Z1154,Z1154⟩,⟨(R u44 Z2150 44),Z7564,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3375⟩,⟨⟨Z459,(R (R Z5427 u56 56) u120 120),Z459,Z459⟩,⟨Z1354,(R (R Z6787 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2336 45),Z3677⟩,⟨⟨(R u44 Z575 44),(R (R Z5668 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z7076 u16 16) u80 80),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u113 Z2557 113),(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z999 20),Z6134,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1868 u108 108),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3049 u124 124)⟩,⟨⟨Z334,Z5131,Z334,Z334⟩,⟨Z1180,Z6454,Z1180,Z1180⟩,⟨(R u44 Z2197 44),Z7638,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3454⟩,⟨⟨Z497,(R Z5476 u102 102),Z497,Z497⟩,⟨Z1389,Z6815,Z1389,Z1389⟩,(R u45 Z2397 45),Z3764⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5779 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z7110,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,(R u113 Z2615 113),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4694 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R (R Z5853 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1759 u102 102),Z7310,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2769⟩,⟨⟨(R Z192 u84 84),(R (R Z4962 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,Z6246,Z1105,Z1105⟩,⟨Z1987,Z7490,Z1987,Z1987⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z374 u16 16),(R Z5214 u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u96 Z1235 96),Z6586,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7852 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3551⟩,⟨⟨Z534,(R Z5559 u103 103),Z534,Z534⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z6932 u16 16) u80 80),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u113 Z2506 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4766,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z894 20),Z6006,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u44 Z1820 44),(R (R Z7411 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z269,(R Z5034 u103 103),Z269,Z269⟩,⟨Z1133,(R (R Z6330 u16 16) u80 80),Z1133,Z1133⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z7522,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,Z3319⟩,⟨⟨Z402,(R Z5286 u103 103),Z402,Z402⟩,⟨Z1335,Z6725,Z1335,Z1335⟩,(R u109 Z2319 109),Z3632⟩,⟨⟨Z557,(R (R Z5613 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1493 93),Z6959,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2528 49),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4834 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z985 u84 84),Z6078,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1847,(R (R Z7439 u16 16) u80 80),Z1847,Z1847⟩,(R Z2994 u124 124)⟩,⟨⟨Z302,(R Z5093 u102 102),Z302,Z302⟩,⟨Z1161,Z6390,Z1161,Z1161⟩,⟨Z2161,(R Z7577 u64 64),Z2161,Z2161⟩,Z3385⟩,⟨⟨Z472,(R (R Z5439 u56 56) u120 120),Z472,Z472⟩,⟨Z1358,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1358,Z1358⟩,(R u109 Z2356 109),Z3691⟩,⟨⟨(R u44 Z585 44),(R (R Z5689 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1532 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2587 49),Z4316⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4890 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1003 20),(R Z6166 u64 64),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z7465 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z348 u103 103),(R Z5148 u102 102),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1187,Z6474,Z1187,Z1187⟩,⟨Z2235,(R Z7666 u64 64),Z2235,Z2235⟩,Z3460⟩,⟨⟨Z501,(R Z5482 u103 103),Z501,Z501⟩,⟨Z1396,Z6824,Z1396,Z1396⟩,(R u127 (R u109 Z2420 109) 127),Z3816⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5796 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z7166 u64 64),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,(R u60 (R u20 Z2648 20) 60),Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4576 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z694 u16 16),(R (R (R Z5807 u56 56) u102 102) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7199 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z163,(R (R Z4917 u56 56) u120 120),Z163,Z163⟩,⟨(R u20 Z1008 20),Z6186,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1937,(R (R Z7477 u16 16) u80 80),Z1937,Z1937⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z353,(R (R (R Z5161 u56 56) u102 102) u120 120),Z353,Z353⟩,⟨(R Z1198 u95 95),Z6502,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2240 u108 108),Z7718,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3467⟩,⟨⟨Z506,(R (R Z5490 u56 56) u120 120),Z506,Z506⟩,⟨(R Z1407 u95 95),Z6857,(R Z1407 u95 95),(R Z1407 u95 95)⟩,Z2469,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4734,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z771 u80 80) u95 95),Z5958,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨Z1787,(R (R Z7399 u16 16) u80 80),Z1787,Z1787⟩,(R (R Z2784 u102 102) u120 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4987 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1116,Z6278,Z1116,Z1116⟩,⟨Z2034,Z7498,Z2034,Z2034⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z382,Z5230,Z382,Z382⟩,⟨(R u93 Z1281 93),Z6618,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u44 Z2264 44),Z3574⟩,⟨⟨Z542,Z5566,Z542,Z542⟩,⟨(R u96 Z1445 96),(R (R Z6940 u16 16) u80 80),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2511 113),Z3996⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z931 u84 84),(R Z6026 u64 64),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1826 44),(R (R Z7421 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2946⟩,⟨⟨Z281,(R (R Z5047 u56 56) u120 120),Z281,Z281⟩,⟨Z1142,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1142,Z1142⟩,⟨(R u109 Z2110 109),Z7537,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3337⟩,⟨⟨(R u1 Z414 1),Z5296,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R (R Z6749 u16 16) u80 80),Z1344,Z1344⟩,Z2329,Z3641⟩,⟨⟨Z563,Z5633,Z563,Z563⟩,⟨(R u29 Z1505 29),Z7022,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2550 113),Z4164⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4864 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z992 20),Z6106,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1856,(R (R Z7447 u16 16) u80 80),Z1856,Z1856⟩,(R u60 Z3009 60)⟩,⟨⟨Z321,Z5100,Z321,Z321⟩,⟨Z1170,Z6414,Z1170,Z1170⟩,⟨(R Z2185 u108 108),(R Z7611 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3420⟩,⟨⟨Z485,Z5452,Z485,Z485⟩,⟨Z1380,Z6801,Z1380,Z1380⟩,(R u109 Z2365 109),Z3735⟩,⟨⟨Z605,(R (R Z5703 u56 56) u120 120),Z605,Z605⟩,⟨(R u29 Z1564 29),Z7089,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2602 113),(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4600 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1723,(R Z7291 u64 64),Z1723,Z1723⟩,(R u113 Z2714 113)⟩,⟨⟨Z178,Z4932,Z178,Z178⟩,⟨(R u29 Z1044 29),Z6210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1947,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1947,Z1947⟩,(R Z3181 u64 64)⟩,⟨⟨Z359,(R (R Z5174 u56 56) u120 120),Z359,Z359⟩,⟨(R u20 Z1202 20),Z6534,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7730,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3506⟩,⟨⟨Z510,(R (R Z5504 u56 56) u120 120),Z510,Z510⟩,⟨Z1413,(R (R Z6886 u16 16) u80 80),Z1413,Z1413⟩,(R (R Z2484 u80 80) u108 108),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4745,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5974,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R (R Z7403 u16 16) u80 80),Z1800,Z1800⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨Z247,Z5000,Z247,Z247⟩,⟨Z1121,(R (R Z6302 u16 16) u80 80),Z1121,Z1121⟩,⟨Z2045,Z7506,Z2045,Z2045⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z389,(R (R Z5243 u56 56) u120 120),Z389,Z389⟩,⟨(R u93 Z1293 93),Z6666,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2304 45),Z3591⟩,⟨⟨Z546,(R (R Z5573 u56 56) u120 120),Z546,Z546⟩,⟨(R u29 Z1473 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2515 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,Z6046,Z936,Z936⟩,⟨Z1830,(R (R Z7429 u16 16) u80 80),Z1830,Z1830⟩,(R u60 Z2962 60)⟩,⟨⟨Z290,(R Z5064 u102 102),Z290,Z290⟩,⟨Z1146,Z6362,Z1146,Z1146⟩,⟨(R u109 Z2128 109),Z7558,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3353⟩,⟨⟨(R u65 Z446 65),(R Z5422 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z6781 u16 16) u80 80),Z1349,Z1349⟩,(R u45 Z2333 45),Z3647⟩,⟨⟨(R u44 Z569 44),(R (R Z5643 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1509 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2554 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4874 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z996 20),Z6122,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1865 u108 108),(R (R Z7453 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u127 Z3042 127)⟩,⟨⟨Z329,Z5121,Z329,Z329⟩,⟨Z1175,Z6434,Z1175,Z1175⟩,⟨Z2189,Z7624,Z2189,Z2189⟩,Z3433⟩,⟨⟨Z491,(R (R Z5473 u102 102) u103 103),Z491,Z491⟩,⟨Z1384,Z6807,Z1384,Z1384⟩,(R u45 Z2384 45),Z3759⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z5764 u56 56) u103 103) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1645 96),Z7095,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2612 113),(R Z4390 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,(R (R Z5843 u56 56) u120 120),Z722,Z722⟩,⟨Z1737,(R (R Z7305 u16 16) u80 80),Z1737,Z1737⟩,Z2754⟩,⟨⟨(R Z188 u84 84),(R Z4958 u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1082 93),Z6238,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1983,Z1983⟩,Z3196⟩,⟨⟨Z366,Z5185,Z366,Z366⟩,⟨(R (R Z1225 u32 32) u56 56),Z6554,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u44 Z2253 44),(R Z7841 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3536⟩,⟨⟨Z519,(R Z5552 u102 102),Z519,Z519⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z6900 u64 64),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u49 Z2491 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5990,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z7408 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2893⟩,⟨⟨Z263,(R Z5030 u103 103),Z263,Z263⟩,⟨Z1127,(R (R Z6314 u16 16) u80 80),Z1127,Z1127⟩,⟨(R Z2055 u56 56),Z7513,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u96 Z3306 96)⟩,⟨⟨Z398,(R (R Z5273 u56 56) u120 120),Z398,Z398⟩,⟨Z1329,Z6714,Z1329,Z1329⟩,(R u109 Z2315 109),Z3596⟩,⟨⟨Z551,(R (R Z5594 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1485 93),Z6950,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2519 113),Z4094⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4824,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z981,Z6062,Z981,Z981⟩,⟨(R u44 Z1835 44),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2991⟩,⟨⟨(R Z297 u102 102),(R (R Z5069 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1155,Z6378,Z1155,Z1155⟩,⟨(R u44 Z2151 44),Z7570,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3378⟩,⟨⟨Z460,(R Z5434 u102 102),Z460,Z460⟩,⟨Z1355,(R (R Z6788 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2337 45),Z3680⟩,⟨⟨Z579,(R (R (R Z5676 u56 56) u102 102) u120 120),Z579,Z579⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z7078 u16 16) u80 80),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u113 Z2558 113),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4881 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1000 20),Z6138,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1869 u108 108),(R (R Z7462 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u60 Z3054 60)⟩,⟨⟨Z340,Z5133,Z340,Z340⟩,⟨Z1181,Z6458,Z1181,Z1181⟩,⟨(R u44 Z2198 44),Z7641,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3455⟩,⟨⟨Z498,(R (R (R Z5477 u56 56) u102 102) u120 120),Z498,Z498⟩,⟨Z1390,(R Z6817 u64 64),Z1390,Z1390⟩,(R u109 Z2409 109),Z3765⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5784 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z7147,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,(R u113 Z2616 113),(R (R Z4406 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4696 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z5855,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1761 u102 102),Z7315,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2778⟩,⟨⟨(R Z193 u84 84),Z4973,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1107,Z6250,Z1107,Z1107⟩,⟨Z1996,Z7491,Z1996,Z1996⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z377 u16 16),Z5215,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1241 96),Z6590,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u60 (R u44 Z2258 44) 60),Z3564⟩,⟨⟨Z536,(R Z5560 u103 103),Z536,Z536⟩,⟨(R u60 Z1429 60),(R (R Z6934 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2507 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z6010,Z908,Z908⟩,⟨Z1822,(R (R Z7412 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2933 113)⟩,⟨⟨Z270,Z5036,Z270,Z270⟩,⟨Z1134,(R (R Z6334 u16 16) u80 80),Z1134,Z1134⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z7525,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,Z3320⟩,⟨⟨(R Z403 u80 80),(R Z5287 u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1336,(R (R Z6733 u16 16) u80 80),Z1336,Z1336⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨Z559,(R Z5619 u102 102),Z559,Z559⟩,⟨(R u93 Z1494 93),Z6963,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2529 49),Z4116⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4836,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u84 84),Z6082,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1848,(R (R Z7441 u16 16) u80 80),Z1848,Z1848⟩,(R Z2995 u124 124)⟩,⟨⟨Z308,(R Z5094 u103 103),Z308,Z308⟩,⟨Z1165,Z6394,Z1165,Z1165⟩,⟨Z2181,Z7582,Z2181,Z2181⟩,Z3392⟩,⟨⟨Z475,(R Z5445 u102 102),Z475,Z475⟩,⟨Z1359,Z6793,Z1359,Z1359⟩,(R u109 Z2358 109),Z3706⟩,⟨⟨(R Z586 u16 16),Z5691,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1533 93),Z7082,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2588 49),(R Z4333 u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z4894 u56 56) u120 120),Z139,Z139⟩,⟨(R u20 Z1004 20),Z6170,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1925,(R (R Z7466 u16 16) u80 80),Z1925,Z1925⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R Z349 u103 103),(R (R Z5153 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1190,Z6478,Z1190,Z1190⟩,⟨(R Z2236 u108 108),Z7676,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3462⟩,⟨⟨Z502,(R Z5483 u103 103),Z502,Z502⟩,⟨Z1400,Z6826,Z1400,Z1400⟩,(R u109 Z2421 109),Z3817⟩,⟨⟨Z671,(R (R (R Z5798 u56 56) u102 102) u120 120),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7173 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4498 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4590 u102 102) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z695 u16 16),(R (R (R Z5812 u56 56) u102 102) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7200 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z172,Z4919,Z172,Z172⟩,⟨(R u20 Z1009 20),Z6190,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1940,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1940,Z1940⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z354,(R Z5163 u102 102),Z354,Z354⟩,⟨(R Z1199 u95 95),Z6510,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2241,Z7720,Z2241,Z2241⟩,Z3495⟩,⟨⟨Z507,(R (R Z5495 u56 56) u120 120),Z507,Z507⟩,⟨(R Z1408 u95 95),Z6869,(R Z1408 u95 95),(R Z1408 u95 95)⟩,Z2475,Z3854⟩⟩,⟨⟨⟨Z35,Z4737,Z35,Z35⟩,⟨(R (R Z773 u80 80) u95 95),Z5962,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1788,(R (R Z7400 u16 16) u80 80),Z1788,Z1788⟩,(R (R Z2786 u102 102) u120 120)⟩,⟨⟨(R u65 Z232 65),Z4989,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1118,Z6282,Z1118,Z1118⟩,⟨Z2035,Z7499,Z2035,Z2035⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨Z383,(R (R Z5231 u56 56) u120 120),Z383,Z383⟩,⟨(R u93 Z1286 93),Z6622,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2297 45),Z3575⟩,⟨⟨Z543,Z5567,Z543,Z543⟩,⟨(R u96 Z1451 96),(R (R Z6941 u16 16) u80 80),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2512 113),(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4804 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u84 84),Z6030,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1827 44),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u60 Z2947 60)⟩,⟨⟨Z284,Z5049,Z284,Z284⟩,⟨Z1143,Z6350,Z1143,Z1143⟩,⟨(R u109 Z2115 109),Z7552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3339⟩,⟨⟨(R u1 Z415 1),(R (R Z5299 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R (R Z6764 u16 16) u80 80),Z1345,Z1345⟩,(R u45 Z2330 45),Z3642⟩,⟨⟨Z564,(R (R Z5634 u56 56) u120 120),Z564,Z564⟩,⟨(R u29 Z1506 29),(R Z7033 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2551 113),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4868 u102 102) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z993 20),(R (R Z6110 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1857,(R (R Z7448 u16 16) u80 80),Z1857,Z1857⟩,(R Z3025 u63 63)⟩,⟨⟨Z323,Z5110,Z323,Z323⟩,⟨Z1171,Z6418,Z1171,Z1171⟩,⟨(R Z2186 u108 108),Z7618,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3422⟩,⟨⟨Z486,(R Z5464 u102 102),Z486,Z486⟩,⟨Z1381,Z6803,Z1381,Z1381⟩,(R Z2381 u102 102),Z3739⟩,⟨⟨(R Z612 u80 80),(R (R Z5753 u102 102) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),Z7091,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2603 113),(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1734,(R (R Z7293 u16 16) u80 80),Z1734,Z1734⟩,(R u113 Z2720 113)⟩,⟨⟨Z180,(R (R Z4933 u56 56) u120 120),Z180,Z180⟩,⟨(R u93 Z1070 93),Z6218,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R (R Z7484 u16 16) u80 80),Z1948,Z1948⟩,(R Z3182 u64 64)⟩,⟨⟨Z360,Z5176,Z360,Z360⟩,⟨Z1204,Z6538,Z1204,Z1204⟩,⟨(R u44 Z2249 44),Z7806,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3508⟩,⟨⟨Z511,(R (R Z5517 u56 56) u120 120),Z511,Z511⟩,⟨(R u20 Z1415 20),Z6887,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R (R Z2486 u80 80) u108 108),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4747 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5978,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z7405 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u127 Z2828 127)⟩,⟨⟨Z255,(R (R Z5017 u56 56) u120 120),Z255,Z255⟩,⟨Z1122,(R (R Z6306 u16 16) u80 80),Z1122,Z1122⟩,⟨Z2048,Z7507,Z2048,Z2048⟩,(R u127 Z3293 127)⟩,⟨⟨Z391,Z5245,Z391,Z391⟩,⟨Z1304,(R Z6670 u64 64),Z1304,Z1304⟩,(R u45 Z2312 45),Z3593⟩,⟨⟨Z547,(R (R Z5577 u56 56) u120 120),Z547,Z547⟩,⟨(R u29 Z1474 29),Z6946,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2516 113),Z4052⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4818 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z941 20),Z6050,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1831,(R (R Z7430 u16 16) u80 80),Z1831,Z1831⟩,Z2965⟩,⟨⟨Z294,(R Z5065 u103 103),Z294,Z294⟩,⟨Z1147,Z6365,Z1147,Z1147⟩,⟨Z2133,Z7562,Z2133,Z2133⟩,Z3359⟩,⟨⟨(R u65 Z447 65),(R Z5423 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,(R (R Z6782 u16 16) u80 80),Z1352,Z1352⟩,(R u45 Z2334 45),Z3651⟩,⟨⟨Z573,Z5645,Z573,Z573⟩,⟨(R u29 Z1510 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2555 113),Z4200⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4877 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z997 20),Z6126,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1866 u108 108),(R (R Z7455 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u127 Z3043 127)⟩,⟨⟨Z331,(R (R Z5123 u56 56) u120 120),Z331,Z331⟩,⟨Z1177,Z6442,Z1177,Z1177⟩,⟨(R u44 Z2191 44),Z7630,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3451⟩,⟨⟨Z492,(R Z5474 u102 102),Z492,Z492⟩,⟨Z1385,Z6812,Z1385,Z1385⟩,(R u45 Z2386 45),Z3762⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5770 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1647 96),Z7099,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2613 113),(R Z4392 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z5845,Z724,Z724⟩,⟨Z1752,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1752,Z1752⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z190 u84 84),Z4959,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1091,Z6239,Z1091,Z1091⟩,⟨Z1984,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1984,Z1984⟩,(R Z3206 u125 125)⟩,⟨⟨Z369,(R (R Z5188 u56 56) u120 120),Z369,Z369⟩,⟨(R u96 Z1229 96),Z6570,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z7842 u64 64),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3540⟩,⟨⟨Z522,(R Z5553 u102 102),Z522,Z522⟩,⟨(R u60 Z1423 60),Z6906,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u49 Z2498 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4755,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5994,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R (R Z7409 u16 16) u80 80),Z1818,Z1818⟩,(R u49 Z2895 49)⟩,⟨⟨Z265,(R Z5031 u103 103),Z265,Z265⟩,⟨Z1131,(R (R Z6318 u16 16) u80 80),Z1131,Z1131⟩,⟨Z2074,Z7516,Z2074,Z2074⟩,Z3317⟩,⟨⟨(R Z400 u80 80),(R Z5279 u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1330,(R (R Z6716 u16 16) u80 80),Z1330,Z1330⟩,(R u109 Z2317 109),Z3613⟩,⟨⟨Z555,(R Z5608 u102 102),Z555,Z555⟩,⟨(R u93 Z1486 93),Z6953,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2521 113),Z4096⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4829 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u84 84),Z6066,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1836 44),(R (R Z7436 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2992⟩,⟨⟨(R Z299 u102 102),Z5071,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1158,Z6382,Z1158,Z1158⟩,⟨(R u44 Z2152 44),Z7572,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3382⟩,⟨⟨Z466,Z5436,Z466,Z466⟩,⟨Z1356,(R (R Z6790 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2338 45),Z3689⟩,⟨⟨(R u44 Z580 44),(R Z5682 u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z7079 u16 16) u80 80),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u49 Z2578 49),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4885 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1001 20),Z6146,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1870 u108 108),(R (R Z7463 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z343,(R (R Z5134 u56 56) u120 120),Z343,Z343⟩,⟨Z1184,Z6462,Z1184,Z1184⟩,⟨(R u44 Z2199 44),Z7661,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3456⟩,⟨⟨Z499,(R Z5479 u102 102),Z499,Z499⟩,⟨Z1394,Z6821,Z1394,Z1394⟩,(R u127 (R u109 Z2411 109) 127),Z3810⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5792 u56 56) u102 102) u103 103) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z7148,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,(R u113 Z2617 113),(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4714 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),(R (R Z5858 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1762,Z7317,Z1762,Z1762⟩,(R (R Z2781 u102 102) u120 120)⟩,⟨⟨Z194,Z4974,Z194,Z194⟩,⟨Z1108,Z6254,Z1108,Z1108⟩,⟨Z2001,Z7492,Z2001,Z2001⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z378 u16 16),(R (R Z5218 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1250 u84 84) u120 120),Z6606,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u60 (R u44 Z2259 44) 60),Z3566⟩,⟨⟨Z537,(R Z5561 u103 103),Z537,Z537⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z6935 u16 16) u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u113 Z2508 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4775 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z6014,Z926,Z926⟩,⟨(R u44 Z1823 44),(R (R Z7415 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2934 113)⟩,⟨⟨Z273,(R (R Z5038 u56 56) u120 120),Z273,Z273⟩,⟨Z1135,(R (R Z6338 u16 16) u80 80),Z1135,Z1135⟩,⟨(R (R Z2081 u103 103) u120 120),Z7526,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3327⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5288 u56 56) u103 103) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1337,Z6734,Z1337,Z1337⟩,(R u109 Z2324 109),Z3635⟩,⟨⟨Z560,(R (R (R Z5621 u56 56) u102 102) u120 120),Z560,Z560⟩,⟨(R u93 Z1496 93),Z6976,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2530 49),Z4134⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4840 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,Z6086,Z988,Z988⟩,⟨Z1850,(R (R Z7442 u16 16) u80 80),Z1850,Z1850⟩,(R Z2996 u124 124)⟩,⟨⟨Z309,Z5096,Z309,Z309⟩,⟨Z1166,Z6402,Z1166,Z1166⟩,⟨Z2182,Z7583,Z2182,Z2182⟩,Z3393⟩,⟨⟨Z478,Z5447,Z478,Z478⟩,⟨Z1360,Z6794,Z1360,Z1360⟩,(R u109 Z2359 109),Z3708⟩,⟨⟨Z593,(R (R Z5694 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1534 93),Z7083,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2589 49),(R Z4334 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z4899 u56 56) u120 120),Z141,Z141⟩,⟨(R u20 Z1005 20),(R (R Z6174 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1930,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1930,Z1930⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R Z350 u103 103),(R (R Z5157 u102 102) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1193,Z6486,Z1193,Z1193⟩,⟨(R Z2237 u108 108),(R Z7677 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3463⟩,⟨⟨Z503,(R (R (R Z5484 u56 56) u103 103) u120 120),Z503,Z503⟩,⟨Z1401,(R Z6828 u64 64),Z1401,Z1401⟩,(R u127 (R u109 Z2424 109) 127),Z3818⟩,⟨⟨Z688,(R Z5800 u102 102),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7174,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4553 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22673 ok22673)
