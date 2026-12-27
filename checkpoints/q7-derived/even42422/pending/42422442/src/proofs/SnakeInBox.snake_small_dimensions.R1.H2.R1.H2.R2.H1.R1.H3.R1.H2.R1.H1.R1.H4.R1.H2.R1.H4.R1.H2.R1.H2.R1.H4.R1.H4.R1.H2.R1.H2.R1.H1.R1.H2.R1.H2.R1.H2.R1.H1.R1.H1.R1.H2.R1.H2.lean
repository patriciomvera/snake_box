import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1693418338862694456) (lf 9076680879959936892964) (lf 57349)) (node (lf 13745439023113) (lf 684626313432203280) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 98967589650476) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400518164) (lf 8560036922513145774088) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 1122313) (lf 3227941) (lf 8707908134668730171440) (lf 1122313)) (node (lf 8191210140077751713934) (lf 711652306692849688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 112162400469046) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 127552879132686) (lf 761939) (lf 761939))) (node (node (lf 43433863553039) (lf 3440987) (lf 43433863553039) (lf 43433863553039)) (node (lf 8633859947400709554314) (lf 774704903049543708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1441187618913452080) (lf 698140415144149006) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990887) (lf 8560036930209727168534) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 94560953106467) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 918821190637289502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 972868789379727398) (lf 13758980235) (lf 13758980235)) (node (lf 7315742765) (lf 134153572876356) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 1335435) (lf 3162371) (lf 6789194543922755797030) (lf 1335435)) (node (lf 119307280507029) (lf 86871082516496) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104730989123407855654) (lf 11543363628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 8560117987306438590472) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 10268844169) (lf 3506479) (lf 9076689898154307928120) (lf 10268844169)) (node (lf 1026919682631049378) (lf 7084324427007554584600) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548467) (lf 116561118134336) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 1153018271159943182) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 96217938911371) (lf 3441009) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125901) (lf 7822284264148849655836) (lf 130303739125901) (lf 130303739125901)) (node (lf 614467) (lf 828747553519894548) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1153040261929697302) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 11544059948) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416605713) (lf 918828887084204072) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793800333) (lf 891820488761327684) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 129757942218856) (lf 909421) (lf 909421)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 1153022670817132582) (lf 10000343173)) (node (lf 221203) (lf 94567664025616) (lf 221203) (lf 221203)) (node (lf 105015642742935) (lf 7822338317239982850094) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 96766418878476) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 42334217707533) (lf 3440961) (lf 9076689904751377694788) (lf 42334217707533)) (node (lf 1035927981061849222) (lf 864774696573861912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4094009373) (lf 8265105231896812109908) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 7305649324896429572116) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140957193) (lf 878297594512916496) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 819741997224230942) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15369543813) (lf 1071941933532561430) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567))) (node (node (lf 30238650343447) (lf 12886237248) (lf 30238650343447) (lf 30238650343447)) (node (lf 105564995944592) (lf 918834384642424872) (lf 105564995944592) (lf 105564995944592)) (node (lf 647245) (lf 6789041405042750504968) (lf 647245) (lf 647245)) (node (lf 16309182643) (lf 6789149506826970382372) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 8560118009296671146032) (lf 2617368583)) (node (lf 990878240020267148) (lf 105562780467216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825655849) (lf 918833285265195060) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332377) (lf 8781388846397831544844) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112710479126669) (lf 3342663) (lf 9076897090125446414440) (lf 112710479126669)) (node (lf 57728185999397) (lf 6346391615862070296604) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575599) (lf 140747891343368) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 96767089967126) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 131403519221931) (lf 95668115193886) (lf 131403519221931) (lf 131403519221931)) (node (lf 15638143175) (lf 2097307) (lf 15638143175) (lf 15638143175)) (node (lf 15503777959) (lf 134152230699056) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (node (lf 64324987297813) (lf 639016) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 134149546344456) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 9076590807967389319204) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 155659) (lf 17249001663) (lf 9002902910864219226148) (lf 155659)) (node (lf 48929945346057) (lf 5829873768000938803216) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759972) (lf 100067101294636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1153012773199069192) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 1153049059767681072) (lf 79790579942186610048679940)) (node (lf 1368227) (lf 774702701744554008) (lf 1368227) (lf 1368227)) (node (lf 105565532897432) (lf 116560447045686) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007699) (lf 17181032462) (lf 1007699) (lf 1007699))) (node (node (lf 25840603750407) (lf 3375457) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926672416781) (lf 7895990175650529263644) (lf 59926672416781) (lf 59926672416781)) (node (lf 106115557171377) (lf 792718756098211854) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925315) (lf 8781442895090918227990) (lf 1925315) (lf 1925315))) (node (node (lf 83418980840616371656237074) (lf 107214061027368) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737416622125) (lf 954849988058923038) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996997) (lf 828759098861748272) (lf 5167996997) (lf 5167996997)) (node (lf 130307833233612) (lf 127556637229126) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1089541) (lf 3227907) (lf 8560081975002093977638) (lf 1089541)) (node (lf 101715094446217) (lf 864770297587630096) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 8265105209906579554348) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1153040260990173192) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 9597722763) (lf 3359031) (lf 9076770962947600744504) (lf 9597722763)) (node (lf 1368103) (lf 783709903281045528) (lf 1368103) (lf 1368103)) (node (lf 1564843) (lf 954875276826361932) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 90169885884436) (lf 6510321693) (lf 6510321693))) (node (node (lf 783705509597364358) (lf 3375481) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915728511117) (lf 7822338307344378200092) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663171) (lf 1098959681194197012) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 101166076067876) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670533) (lf 95668451000366) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362477609) (lf 918829986595848232) (lf 4362477609) (lf 4362477609)) (node (lf 990904631520952460) (lf 1071965573368102982) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 893033) (lf 17181769832) (lf 893033) (lf 893033)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 8781541983078813581350) (lf 11074117765)) (node (lf 1269899) (lf 6715425569931664982032) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 11677581358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 127552744914956) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 9002983994349209714758) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 105563317338136) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058221) (lf 698134917183275016) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 8560117993903508357140) (lf 6376054815) (lf 6376054815))) (node (node (lf 97316511015053) (lf 13087408144) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060943) (lf 954849988058611742) (lf 61026184060943) (lf 61026184060943)) (node (lf 1630279) (lf 11812429872) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 129753513033766) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836371475) (lf 112161125417036) (lf 47830836371475) (lf 47830836371475)) (node (lf 7717953587) (lf 105558351282216) (lf 7717953587) (lf 7717953587)) (node (lf 647185) (lf 9002677715489687502856) (lf 647185) (lf 647185)) (node (lf 134705544077493) (lf 8560036937906308562980) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 1153022671488221232) (lf 4765048839)) (node (lf 1302559) (lf 954842291477528592) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 963869282075787316) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 8560081960708442816524) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112711552835717) (lf 3391829) (lf 1153055660998295662) (lf 112711552835717)) (node (lf 57727649128457) (lf 711654508266242076) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819292319) (lf 10403020812) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 127553416003606) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155279) (lf 7896017198347805163550) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564237449) (lf 882795697320525860) (lf 14564237449) (lf 14564237449)) (node (lf 860201) (lf 108863999754296) (lf 860201) (lf 860201))) (node (node (lf 118209782145171) (lf 14362632278) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740197) (lf 14362001448) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 6493992579054663139336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913385) (lf 7969822192339821985828) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1204357) (lf 16040845503) (lf 9076770951952484466724) (lf 1204357)) (node (lf 48932092846101) (lf 7822122127965194256400) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002857885867424645268) (lf 105564659515436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 7969786148149640167432) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 9740061028098951421958) (lf 3375401) (lf 9076870037741356564528) (lf 9740061028098951421958)) (node (lf 29140078370853) (lf 864774695634141208) (lf 29140078370853) (lf 29140078370853)) (node (lf 499755) (lf 918839882334961728) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 8560027918612425900046) (lf 1810635) (lf 1810635))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421184014633310388236) (lf 7822230220953321111580) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 869299194305118384) (lf 1044920335231418382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 8560117995003019984918) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190675) (lf 1335336) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189333009) (lf 116558836432926) (lf 26941189333009) (lf 26941189333009)) (node (lf 5167947789) (lf 1044931880975925296) (lf 5167947789) (lf 5167947789)) (node (lf 1067481769849749676) (lf 135253218738246) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 9076590809066900946982) (lf 4630585349)) (node (lf 828746454143238280) (lf 963849490866176016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091735) (lf 819750794927980590) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 1153049057083326472) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 13624270987) (lf 3506487) (lf 9076843020541638803512) (lf 13624270987)) (node (lf 88859811084653856798556166) (lf 7084360455804573614104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1400987) (lf 7896161338824648720460) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 108861583835156) (lf 15101305045) (lf 15101305045))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 130304812884133) (lf 10469621788) (lf 130304812884133) (lf 130304812884133)) (node (lf 11953940565911115702338) (lf 738675561106538518) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676933) (lf 127554355527716) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822122132367603810436) (lf 954862087988478004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524526737) (lf 11677319208) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062970472097415308) (lf 1108013062084804712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657385143260479536) (lf 17181802604) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 8781695105466144456742) (lf 13221798021)) (node (lf 10478020865789331144716) (lf 98965710602256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 17181016076) (lf 1777753) (lf 1777753))) (node (node (lf 112709673787531) (lf 3260741) (lf 9076843038133824847960) (lf 112709673787531)) (node (lf 57727649128487) (lf 10201186328) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564735) (lf 747682759421771784) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1153022669609173012) (lf 15101321375) (lf 15101321375))) (node (node (lf 79724123619464) (lf 954852741401444376) (lf 79724123619464) (lf 79724123619464)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 12027736550504384708614) (lf 14496784472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 17181229094) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517546408279848181766) (lf 13691543628) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 12885426216) (lf 12282388627) (lf 12282388627)) (node (lf 794641) (lf 96766150443016) (lf 794641) (lf 794641)) (node (lf 1103514964915290292) (lf 1153012775078117412) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 1153029268558086192) (lf 13355786375)) (node (lf 10551960982613777399822) (lf 116557896908816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953443865) (lf 117659824472116) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509721) (lf 8707836057283482812428) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154485291) (lf 774704900767809564) (lf 3154485291) (lf 3154485291)) (node (lf 1564831) (lf 828747552983023628) (lf 1564831) (lf 1564831)) (node (lf 827427) (lf 135249997512726) (lf 827427) (lf 827427))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 819741998834958366) (lf 131403384971431) (lf 131403384971431)) (node (lf 118760544960648) (lf 1044925283906158628) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040960235) (lf 130854232637496) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702322573477) (lf 783720898397323308) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 8707601867903835865096) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986815033) (lf 9002839860469435924516) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1204359) (lf 140753462083774) (lf 1153049058962374692) (lf 1204359)) (node (lf 10330573028832560988168) (lf 6420178585559972954128) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 9002803816279254106120) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 10268778631) (lf 3359023) (lf 7969885253729721565240) (lf 10268778631)) (node (lf 99517413499013) (lf 963853888912687128) (lf 99517413499013) (lf 99517413499013)) (node (lf 417835) (lf 963875879145553984) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 8781397854696597929998) (lf 1826971) (lf 1826971))) (node (node (lf 96216999387275) (lf 3342691) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390292621) (lf 819740899323330588) (lf 97318390292621) (lf 97318390292621)) (node (lf 1153027620231119024) (lf 9933119508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 7969876227838769135638) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283283) (lf 918841537910636588) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719377) (lf 783720896249823272) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 891813891691561016) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 130856380121176) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8560118003799113007142) (lf 2483200005)) (node (lf 972878684850667656) (lf 7084324422609508073488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802102669463) (lf 864786791201767470) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 6051198665889813790732) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 24740152582155) (lf 3506491) (lf 9076870042139403075640) (lf 24740152582155)) (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575917) (lf 963886874261880910) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 134150351650836) (lf 14832803997) (lf 14832803997))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709976289488486564) (lf 123155772080156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295867589) (lf 828747553654112278) (lf 14295867589) (lf 14295867589)) (node (lf 15369543845) (lf 135250937036836) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957885309060) (lf 864791194952532022) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961004) (lf 954862082686615592) (lf 105564995961004) (lf 105564995961004)) (node (lf 6375989263) (lf 8707493781512778776584) (lf 6375989263) (lf 6375989263)) (node (lf 16443662547) (lf 135256305746036) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 1153052357631524902) (lf 1543577607)) (node (lf 85837127663780156267462668) (lf 7527136352371890192400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655861) (lf 864790089736650804) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 7305649320498383061004) (lf 6510288983) (lf 6510288983))) (node (node (lf 86321394720901) (lf 3211591) (lf 1153055659521900632) (lf 86321394720901)) (node (lf 31339370061861) (lf 8265105198911463276568) (lf 31339370061861) (lf 31339370061861)) (node (lf 4228309039) (lf 891797947497889800) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 9003056024455457079316) (lf 1843297) (lf 1843297))) (node (node (lf 96766755176584) (lf 13087473688) (lf 96766755176584) (lf 96766755176584)) (node (lf 91277957943850287122169870) (lf 7822194193255813709854) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1035945575395639430) (lf 16375832692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 118759067680816) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301511) (lf 117653516173379) (lf 87421443301511) (lf 87421443301511)) (node (lf 1482805) (lf 13690830888) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 118756383326216) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 8560081973902582349860) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 8560262124484747264048) (lf 11208417415)) (node (lf 855771350710796430) (lf 6715317487938654404632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719541) (lf 8265006136212335362102) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368537) (lf 96766553096206) (lf 14564368537) (lf 14564368537))) (node (node (lf 1171471) (lf 3539287) (lf 1171471) (lf 1171471)) (node (lf 15772000427) (lf 85767141785628) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238779568176) (lf 1044920335097200652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 8560027923010472411158) (lf 1990885) (lf 1990885))) (node (node (lf 46731190509587) (lf 10603487262) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010555477762724118670) (lf 864777995108745246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 127557845942408) (lf 792724802137096230) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943787) (lf 118760409858116) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026202252887867526) (lf 684626310882066448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702859493557) (lf 7084360466799689891884) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852466233) (lf 8560172045895129923620) (lf 7852466233) (lf 7852466233)))))) (node (node (node (node (node (lf 90117) (lf 1693418338057388088) (lf 7969885242734605287460) (lf 90117)) (node (lf 31337759301653) (lf 7822104113566684741648) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702859460757) (lf 7084369473998944649260) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771155) (lf 8707610875103090622472) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 13745036271623) (lf 3309861) (lf 8781695110963702595632) (lf 13745036271623)) (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 105565532897460) (lf 954863182198456374) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 129751902421006) (lf 761931) (lf 761931))) (node (node (lf 25840603750411) (lf 3490139) (lf 25840603750411) (lf 25840603750411)) (node (lf 1417261) (lf 7895981168451274506268) (lf 1417261) (lf 1417261)) (node (lf 106115691389105) (lf 10403037198) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 8707610882799672016918) (lf 1892547) (lf 1892547))) (node (node (lf 29139004465157) (lf 94568939094056) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959233624260750) (lf 7822338308443889827870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 1044926383417786406) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 135253084520516) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7231916401692590342182) (lf 1335443)) (node (lf 101715094462601) (lf 774698303698042896) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 7896161321232462676012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8707691939896383438856) (lf 1761367) (lf 1761367))) (node (node (lf 684626317392527492) (lf 3391797) (lf 8560262128882793775160) (lf 684626317392527492)) (node (lf 1026915284114751620) (lf 7822194189957278826520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1548459) (lf 8265105220901695832128) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 8781478919489890746382) (lf 1810525) (lf 1810525))) (node (node (lf 96217938911367) (lf 3457393) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511141) (lf 7896071240443822080028) (lf 103915728511141) (lf 103915728511141)) (node (lf 680003) (lf 891797948303196180) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 9003074039953478221846) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 11543273516) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362477613) (lf 1008900880973791272) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 1044942876092203076) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 130857453863016) (lf 909417) (lf 909417)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 1286299) (lf 7084333429808762830864) (lf 1286299) (lf 1286299)) (node (lf 135802505322663) (lf 112161863598126) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 101164465455116) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 24740957888517) (lf 3473729) (lf 9076770969544670511172) (lf 24740957888517)) (node (lf 8486322024707295297670) (lf 7822284261949826400280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559221) (lf 117661971955796) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 7969732111551181389844) (lf 6510338127) (lf 6510338127))) (node (node (lf 3288473613) (lf 107212048023568) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 864777994169024542) (lf 1433647) (lf 1433647)) (node (lf 125908377247941) (lf 1098963531296833558) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 108862791794726) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 1008906378532012072) (lf 1466419) (lf 1466419)) (node (lf 5302231057) (lf 81372987424776) (lf 5302231057) (lf 5302231057)) (node (lf 1108019665060905138) (lf 7231871364596804927524) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 8707691961886615994416) (lf 4764852231)) (node (lf 990895282651873428) (lf 918813494055895056) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825655833) (lf 7896125296833490157620) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 9002749775282748817420) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552868493) (lf 3457357) (lf 1153055660595642472) (lf 112711552868493)) (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 698136016963354636) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474265) (lf 101165136543766) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 82814444134824463330082835) (lf 810737553593761820) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015240155303) (lf 7527082316872943042590) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564253833) (lf 747687708499165220) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 135251742343216) (lf 1908841) (lf 1908841))) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (node (lf 93089501971846011145191444) (lf 1008922871206674472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 135249057988616) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 1153018272636338212) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248936159) (lf 9076689887159191650340) (lf 77978150488493595035746308)) (node (lf 48932092846103) (lf 702640709391581200) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424759956) (lf 864785691690139692) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 6789194527430081380360) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 9739988966106397196292) (lf 3227943) (lf 8781713125362212110384) (lf 9739988966106397196292)) (node (lf 1400995) (lf 783709901133512728) (lf 1400995) (lf 1400995)) (node (lf 105565532881048) (lf 8265105215404137693238) (lf 105565532881048) (lf 105565532881048)) (node (lf 104576584825608356753915930) (lf 6125057700878335901710) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 43432789794823) (lf 3408225) (lf 43432789794823) (lf 43432789794823)) (node (lf 59926403915789) (lf 95667980976156) (lf 59926403915789) (lf 59926403915789)) (node (lf 141300197728441) (lf 828747553117241358) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 1153018271696814102) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840614172431630340) (lf 105564055535656) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 26941189365777) (lf 963857187447881758) (lf 26941189365777) (lf 26941189365777)) (node (lf 5167996941) (lf 882802294390292528) (lf 5167996941) (lf 5167996941)) (node (lf 130307833233580) (lf 129755660517446) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 872488965) (lf 3252619) (lf 8707655927592038826022) (lf 872488965)) (node (lf 119307280490633) (lf 918813493921382416) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957911) (lf 117659287601196) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 8707908112678497615880) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 11476770955) (lf 3408183) (lf 8707908139066776682552) (lf 11476770955)) (node (lf 30239724216359) (lf 7822203197156533583896) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564827) (lf 963882476215320652) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 96766955749396) (lf 6241820749) (lf 6241820749))) (node (node (lf 783713206245908618) (lf 3408249) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 130304812916909) (lf 112160655638556) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728707) (lf 10403102742) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 107763145932836) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136348821) (lf 11677319203) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288670225) (lf 95662746484776) (lf 3288670225) (lf 3288670225)) (node (lf 1062962225558880396) (lf 1098987171132375110) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315726385) (lf 130857722298476) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 8560262118987189125158) (lf 13221601413)) (node (lf 1286173) (lf 7084360451406527102992) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 116559910174766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 129751768203276) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 81000834017453136398098436) (lf 3178821) (lf 8707908146763358076998) (lf 81000834017453136398098436)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685058205) (lf 698139315229851656) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 8781478922788425629716) (lf 6375989279) (lf 6375989279))) (node (node (lf 97316511015049) (lf 734172511369134104) (lf 97316511015049) (lf 97316511015049)) (node (lf 25841409253391) (lf 963857187447570462) (lf 25841409253391) (lf 25841409253391)) (node (lf 56630687948871) (lf 12349300792) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 130853024677926) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 112163272900684) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 954868679756480552) (lf 12282405043) (lf 12282405043)) (node (lf 794701) (lf 82472499068936) (lf 794701) (lf 794701)) (node (lf 134706416615636) (lf 8707610890496253411364) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 8560172052492199690288) (lf 9597689991)) (node (lf 10551816850382935736334) (lf 963849490866487312) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 31339638497305) (lf 12080234548) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564384981) (lf 8781442889593360089100) (lf 14564384981) (lf 14564384981))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 57728185999369) (lf 7822131141761518780444) (lf 57728185999369) (lf 57728185999369)) (node (lf 1564855) (lf 738675560435449868) (lf 1564855) (lf 1564855)) (node (lf 140752589668568) (lf 129752439291926) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 98966650126366) (lf 131404458762415) (lf 131404458762415)) (node (lf 15637979273) (lf 891802890870751259) (lf 15637979273) (lf 15637979273)) (node (lf 15638249700) (lf 118759604551736) (lf 15638249700) (lf 15638249700))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 101716973740181) (lf 15033172008) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 6789140484234552836104) (lf 1744981) (lf 1744981)) (node (lf 7986913369) (lf 8560118002699601379364) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1335429) (lf 140753999085790) (lf 1153040262869221412) (lf 1335429)) (node (lf 48932092846089) (lf 85771570872336) (lf 48932092846089) (lf 48932092846089)) (node (lf 1499191) (lf 918828887218683948) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8560081958509419560968) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 9740061028098951421956) (lf 3457321) (lf 1153055656837546032) (lf 9740061028098951421956)) (node (lf 88255274378863047984037892) (lf 918817891967893528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516147) (lf 7822338327135587500096) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 8707601871202370748430) (lf 1810587) (lf 1810587))) (node (node (lf 81605370723237347941498886) (lf 3539297) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651596) (lf 8264952078723155656732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9445602264933595545776) (lf 1071941932995690510) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 9002839852772854530070) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719401) (lf 8265105202209998159902) (lf 3288719401) (lf 3288719401)) (node (lf 7315496973) (lf 1071953478740197424) (lf 7315496973) (lf 7315496973)) (node (lf 130307430383788) (lf 17181491270) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1153018272770555942) (lf 1409392645)) (node (lf 972861642219094152) (lf 9664004112) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505339063) (lf 7822239238048180518958) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1153051256106614792) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13624500363) (lf 3522871) (lf 1153049060304551992) (lf 13624500363)) (node (lf 88859811120682653817520134) (lf 7896017195049270280216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 855787295240175770) (lf 116561923440716) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 118757188632596) (lf 15101305037) (lf 15101305037))) (node (node (lf 9346855575561) (lf 3539321) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739076749) (lf 8265096193911231774748) (lf 130303739076749) (lf 130303739076749)) (node (lf 11953868503918561476612) (lf 738672810515529750) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676901) (lf 129753378816036) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957885309074) (lf 12080930868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783057) (lf 819754091852234792) (lf 106114751783057) (lf 106114751783057)) (node (lf 5302214671) (lf 140753058881640) (lf 5302214671) (lf 5302214671)) (node (lf 7986913395) (lf 134156391448686) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 7231862348606289805445) (lf 3490067) (lf 9003056034351061729318) (lf 7231862348606289805445)) (node (lf 10478164980977407000588) (lf 7084369458605781860368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 6125057699778824273932) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 95118293049483) (lf 3293509) (lf 9003074076237361938520) (lf 95118293049483)) (node (lf 31338833174537) (lf 7896161310237346398232) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592311) (lf 792718755695558664) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 9002893894868871446548) (lf 1827031) (lf 1827031))) (node (node (lf 792713258540826760) (lf 954870333587488792) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 91276186993368266130636814) (lf 7084324430306089467934) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15503909063) (lf 15570526312) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 101166881374256) (lf 15638257863) (lf 15638257863))) (node (node (lf 87421443301523) (lf 13690830915) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308953267) (lf 112155421147176) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256589733904) (lf 101164197019656) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 1103514964915290292) (lf 6789194542823244169252) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 8560181059691454447664) (lf 10134610055)) (node (lf 86441664369572064459407374) (lf 117657408552976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543145) (lf 123157382692916) (lf 4362543145) (lf 4362543145)) (node (lf 14564384921) (lf 82472901722126) (lf 14564384921) (lf 14564384921))) (node (node (lf 7527046286980976582794) (lf 3408215) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3020251147) (lf 810733698323644444) (lf 3020251147) (lf 3020251147)) (node (lf 1581121) (lf 882790748511567884) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 17181098006) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1220629) (lf 1220629)) (node (lf 131403384971407) (lf 8264961087021922041886) (lf 131403384971407) (lf 131403384971407)) (node (lf 127556637982856) (lf 1071946881670430756) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726091) (lf 134152767569976) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573461) (lf 7822203208151649861676) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 8781388844198808289288) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986683961) (lf 1153022670682914852) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1335431) (lf 135255903944894) (lf 9003074047650059616292) (lf 1335431)) (node (lf 10330573028832560971784) (lf 7084261372214724771856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424767508519) (lf 954857684640317484) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 9076590792574226530312) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 84122371432581) (lf 3408175) (lf 8560181064089500958776) (lf 84122371432581)) (node (lf 125906229502117) (lf 1008889885857480728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1007667) (lf 12885540928) (lf 1007667) (lf 1007667)) (node (lf 1728715) (lf 6789194530728616263694) (lf 1728715) (lf 1728715))) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577771) (lf 100066027552796) (lf 130304007577771) (lf 130304007577771)) (node (lf 1153027620096901296) (lf 738675560972320788) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852630117) (lf 9076680872263355498518) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321931657349) (lf 107213927071788) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605737) (lf 810742494416699432) (lf 35737416605737) (lf 35737416605737)) (node (lf 112713566560397) (lf 1044936279022436408) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 134154915053656) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 8707691956389057855526) (lf 4630683653)) (node (lf 972878684850651272) (lf 7527046280379342618640) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 100617327796375) (lf 7896071250339426730030) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 82472767504396) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 24740957888523) (lf 3350935) (lf 9076897063737167347768) (lf 24740957888523)) (node (lf 819750800901554310) (lf 819738700300075032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362575901) (lf 14227767374) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 135249863294996) (lf 14832738461) (lf 14832738461))) (node (node (lf 1140973577) (lf 3383707) (lf 1140973577) (lf 1140973577)) (node (lf 8707655931444491223180) (lf 774706000279437342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15369609413) (lf 882790749182656534) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041038983332) (lf 17181212708) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1237015) (lf 963870381587218467) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 1008905279020367912) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449731087) (lf 9076428662987640897544) (lf 7449731087) (lf 7449731087)) (node (lf 16443662515) (lf 17181868148) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 7231952435987167510576) (lf 2617319431)) (node (lf 103914386137229) (lf 864770298527350800) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558569) (lf 7822284277342989189172) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348761) (lf 7969732107153134878732) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 95117487743109) (lf 3227975) (lf 8781713156148537688168) (lf 95117487743109)) (node (lf 26940786647049) (lf 117657945423896) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309023) (lf 972862740790706184) (lf 4228309023) (lf 4228309023)) (node (lf 6510338137) (lf 9003074038853966594068) (lf 6510338137) (lf 6510338137))) (node (node (lf 1204243) (lf 878288799225069596) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 94568603549726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564253893) (lf 16509747227) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 127555160834096) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985504407) (lf 1335374) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 116553870327848) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718232147) (lf 127552476479496) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 8707655926492527198244) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 9002983982254581809200) (lf 13355901063)) (node (lf 999886538786652302) (lf 7084252369413516525592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107974297) (lf 105565330604086) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 101164599672846) (lf 15101272217) (lf 15101272217))) (node (node (lf 17043571204107) (lf 3277145) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745452171) (lf 954848888546983964) (lf 11745452171) (lf 11745452171)) (node (lf 1441187619047702584) (lf 1071941932861472780) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 8707601875600417259542) (lf 1876163) (lf 1876163))) (node (node (lf 15944596496389) (lf 10940039198) (lf 15944596496389) (lf 15944596496389)) (node (lf 8781505959783715651750) (lf 7896071241543333707806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 828753601303609382) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 127556503011396) (lf 15772246187) (lf 15772246187))) (node (node (lf 7896026205551489900678) (lf 6641512492847125954576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 6789149491433807593480) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7047159865) (lf 8707745998485074772004) (lf 7047159865) (lf 7047159865)))))) (node (node (node (node (node (lf 155653) (lf 1693417238545760312) (lf 8560181053094384680996) (lf 155653)) (node (lf 48929945346069) (lf 7895891089861657165840) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702322458773) (lf 7896026213243641315372) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 8781397851398063046664) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 22541666164743) (lf 3326245) (lf 9003056039848619868208) (lf 22541666164743)) (node (lf 319523) (lf 8264852997332330070040) (lf 319523) (lf 319523)) (node (lf 864792845495992472) (lf 963870381587415094) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778323) (lf 130851414065166) (lf 778323) (lf 778323))) (node (node (lf 43432789794827) (lf 3539291) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941055082509) (lf 94568469331996) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197744825) (lf 738675560569667598) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 6789194535126662774806) (lf 1892515) (lf 1892515))) (node (node (lf 46732801187861) (lf 107213926793256) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 7896125284738862252062) (lf 1450033) (lf 1450033)) (node (lf 1053954476615417994) (lf 1071947981182058534) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 17181474884) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1597587) (lf 3195139) (lf 7305703377987562766374) (lf 1597587)) (node (lf 119307280507017) (lf 783705503087001616) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104703966975552176150) (lf 8265096202707324796972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587207) (lf 8781478916191355863048) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 1138699) (lf 3424565) (lf 8707836081472738623544) (lf 1138699)) (node (lf 1026919682161262724) (lf 94568200896536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548443) (lf 117660629778496) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1153051256509267982) (lf 6510321749) (lf 6510321749))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1614019) (lf 1044920335634071572) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 91270471270436) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 864786796906020910) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288702993) (lf 11543085096) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 1071964473856475204) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449944113) (lf 134155988795496) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 1302683) (lf 783705505234534416) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 954858784151945262) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 107761535320076) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 42334217805837) (lf 3506497) (lf 8781695121958818873412) (lf 42334217805837)) (node (lf 26940786663461) (lf 7896071238244798824472) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559213) (lf 123159530176596) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 8560027921910960783380) (lf 6510338079) (lf 6510338079))) (node (node (lf 3288473609) (lf 10939924496) (lf 3288473609) (lf 3288473609)) (node (lf 26941189316623) (lf 918821190502776862) (lf 26941189316623) (lf 26941189316623)) (node (lf 117111747289221) (lf 11007123492) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 118758396592166) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 12214255656) (lf 3691421747) (lf 3691421747)) (node (lf 794703) (lf 6493920521460625080328) (lf 794703) (lf 794703)) (node (lf 2007157) (lf 7305658340891777351716) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617434119) (lf 3490073) (lf 8781478938181588418608) (lf 2617434119)) (node (lf 990895282651873420) (lf 7822338300747308433424) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953542185) (lf 112162266251316) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288921) (lf 9076536751577721241612) (lf 6510288921) (lf 6510288921))) (node (node (lf 95118293049477) (lf 3178833) (lf 1153052362329145452) (lf 95118293049477)) (node (lf 31339370061833) (lf 7084261378811794538524) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581247) (lf 698139315498287116) (lf 1581247) (lf 1581247)) (node (lf 123709958095064) (lf 108861718052886) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 810734799580200990) (lf 97318524477583) (lf 97318524477583)) (node (lf 15637995657) (lf 792723704772952100) (lf 15637995657) (lf 15637995657)) (node (lf 860263) (lf 17181311024) (lf 860263) (lf 860263))) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (node (lf 93091568025198314593337364) (lf 14227767336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 17180983304) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7231952429390097743908) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 17248936127) (lf 8560262117887677497380) (lf 1106053)) (node (lf 31337759285257) (lf 6641530507245635469328) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002839869819446395028) (lf 7822284272944942678060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 7231916385199915925512) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 9740061023700435124228) (lf 3309863) (lf 9003074054247129382960) (lf 9740061023700435124228)) (node (lf 1466531) (lf 810731499300388888) (lf 1466531) (lf 1466531)) (node (lf 516157) (lf 117659958689846) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 6493992582353198022670) (lf 1827037) (lf 1827037))) (node (node (lf 43433863667727) (lf 3440993) (lf 43433863667727) (lf 43433863667727)) (node (lf 90671650296583557193433100) (lf 7084360458003596869660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 141300197728433) (lf 882790748645785614) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 7305739397988488773654) (lf 1990851) (lf 1990851))) (node (node (lf 83418980840616371656237060) (lf 112163272884264) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719405) (lf 10603839518) (lf 3288719405) (lf 3288719405)) (node (lf 6241755205) (lf 891809493645049904) (lf 6241755205) (lf 6241755205)) (node (lf 1067481769849749676) (lf 130855172161606) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 8781442903887011250214) (lf 1409359877)) (node (lf 119309428007061) (lf 79170072018960) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669491) (lf 123156845821996) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 8781695088973470040072) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 13624254603) (lf 3424567) (lf 8781695115361749106744) (lf 13624254603)) (node (lf 88858040197222780681601030) (lf 95667712540696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1466539) (lf 1008918473160114252) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 101165002326036) (lf 6241820701) (lf 6241820701))) (node (node (lf 783713206245908614) (lf 3424633) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 130304007577741) (lf 954848888547295260) (lf 130304007577741) (lf 130304007577741)) (node (lf 1613893) (lf 10067337238) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 108862657576996) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283269) (lf 11678277678) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362477585) (lf 963865983540641832) (lf 4362477585) (lf 4362477585)) (node (lf 1062970472097464460) (lf 1071975468972752984) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 892977) (lf 134156257230956) (lf 892977) (lf 892977)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 1153040263003439142) (lf 11074183301)) (node (lf 33537050976269) (lf 810727102998806544) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 130851279847436) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 86321394720907) (lf 3195205) (lf 8707908156658962727000) (lf 86321394720907)) (node (lf 31339370061863) (lf 954846689524039704) (lf 31339370061863) (lf 31339370061863)) (node (lf 12684992669) (lf 10402988040) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 9002839851673342902292) (lf 15101321431) (lf 15101321431))) (node (node (lf 97316510998665) (lf 810737553325326360) (lf 97316510998665) (lf 97316510998665)) (node (lf 34637770711055) (lf 1008893184392364062) (lf 34637770711055) (lf 34637770711055)) (node (lf 12027664488512300269574) (lf 13154607172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 134151559610406) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517438318590189256710) (lf 954875284275494988) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 963875879145439272) (lf 12148170899) (lf 12148170899)) (node (lf 6510190609) (lf 90169080578056) (lf 6510190609) (lf 6510190609)) (node (lf 134706416615604) (lf 8781397866791225835556) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 8707746005082144538672) (lf 10134560903)) (node (lf 10551960965571011592206) (lf 1008885487811280912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825639465) (lf 8265096207105371308084) (lf 3825639465) (lf 3825639465)) (node (lf 119311441764505) (lf 8707691942095406694412) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 6346382602072256233604) (lf 3473749) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 89464347826477860678565896) (lf 7895918118056491204636) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819226783) (lf 747682759690207244) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652184) (lf 130851950936086) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 7084369466302363254814) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638143113) (lf 891802896575283236) (lf 15638143113) (lf 15638143113)) (node (lf 1925227) (lf 127555697705016) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702591025331) (lf 6715398563727063498796) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158341) (lf 7969732104954111623176) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913337) (lf 8707691955289546227748) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1597573) (lf 140753999085758) (lf 8707908128071660404772) (lf 1597573)) (node (lf 10330428896601853558792) (lf 711647908646338576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 7822338316140471222316) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 8707655911099364409352) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 84122371432583) (lf 3391789) (lf 1153056756349190192) (lf 84122371432583)) (node (lf 88255274414891845003001860) (lf 83568118530072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516139) (lf 112163071557696) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 8781388847497343172622) (lf 1827027) (lf 1827027))) (node (node (lf 81605370723245044590043142) (lf 3162467) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 90673421238059478307602444) (lf 98966515908636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1153027620231151800) (lf 698140415546802196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 9076626829067826954262) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 810742494416699427) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622097) (lf 117658348077086) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 1107982275759226928) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 127557845188696) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7305739406784581795878) (lf 2483134469)) (node (lf 972878684850667668) (lf 6420241635954756255760) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1153052355618258952) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 8781713129760258621496) (lf 7453250302387237781643)) (node (lf 88859811120685952352403462) (lf 8264952076524132401176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 127553281785876) (lf 15101304989) (lf 15101304989))) (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304812884109) (lf 116558702215196) (lf 130304812884109) (lf 130304812884109)) (node (lf 11953940561512599404548) (lf 747682760361295894) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 130852890460196) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230218758660702340) (lf 12080144436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 864790088797028392) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731143) (lf 1099009161364930670) (lf 7449731143) (lf 7449731143)) (node (lf 7852679219) (lf 135255903092846) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1105927) (lf 3522835) (lf 1153049059096592422) (lf 1105927)) (node (lf 10478164998020038606868) (lf 819734302253563920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 6789140486433576091660) (lf 5973401685) (lf 5973401685))) (node (node (lf 112710479093899) (lf 3342661) (lf 1153051261475323992) (lf 112710479093899)) (node (lf 57728185999399) (lf 8265096191712208519192) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592303) (lf 828747552714588168) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 9002983966861419020308) (lf 14967038111) (lf 14967038111))) (node (node (lf 96766755192972) (lf 10939990040) (lf 96766755192972) (lf 96766755192972)) (node (lf 91277957943850287122169894) (lf 7527046288075924013086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430036103) (lf 15838961772) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 107763951239216) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834835) (lf 13691805772) (lf 100615582834835) (lf 100615582834835)) (node (lf 16308920467) (lf 954875276826345512) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 107761266884616) (lf 1728595) (lf 1728595)) (node (lf 134705476960436) (lf 7305703376888051138596) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 8707755012281399296048) (lf 11208351879)) (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362543129) (lf 864791189248278582) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 90169483231246) (lf 15101272277) (lf 15101272277))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745468587) (lf 864776894657396764) (lf 11745468587) (lf 11745468587)) (node (lf 35738356228145) (lf 891797947766325260) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 6125057705276382412822) (lf 1892581) (lf 1892581))) (node (node (lf 15944596496403) (lf 918841536971112478) (lf 15944596496403) (lf 15944596496403)) (node (lf 131404458746023) (lf 100066161770526) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044953874094915720) (lf 1107975678689460260) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906726059) (lf 135252279214136) (lf 15906726059) (lf 15906726059))) (node (node (lf 7895918115861830975622) (lf 5756068777307456864272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 9002749773083725561864) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852597337) (lf 7305793448880598712356) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1597575) (lf 17248821441) (lf 1153051257985663012) (lf 1597575)) (node (lf 84122774184073) (lf 7526983229984559317008) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633159703) (lf 963864884029276204) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 1153018270757289992) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 9731907717) (lf 3440943) (lf 8707755016679445807160) (lf 9731907717)) (node (lf 125906229436549) (lf 10200875032) (lf 125906229436549) (lf 125906229436549)) (node (lf 94905178124558540946620442) (lf 7896161332227578953792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 8560081961807954444302) (lf 1728667) (lf 1728667))) (node (node (lf 96216999387271) (lf 3375473) (lf 96216999387271) (lf 96216999387271)) (node (lf 95119232770189) (lf 7527136358968959959068) (lf 95119232770189) (lf 95119232770189)) (node (lf 565315) (lf 747682760227078164) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 8707836062781040951318) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339658901) (lf 963877534184423468) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941055115281) (lf 819749693805658152) (lf 26941055115281) (lf 26941055115281)) (node (lf 130305886871693) (lf 1071957876786708536) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 135254426697816) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 8781478932684030279718) (lf 4630814725)) (node (lf 237595) (lf 774698305979777040) (lf 237595) (lf 237595)) (node (lf 135801968418983) (lf 8265006131814288850990) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 8707538819708075819020) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 24740957921293) (lf 3375425) (lf 7969885260326791331908) (lf 24740957921293)) (node (lf 1035927981531652258) (lf 8264961083723387158552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4094074925) (lf 14362001486) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 17181081620) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 3288473615) (lf 107212047712272) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488486540) (lf 783713199668396062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758931077) (lf 891797948437413910) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 96768163708966) (lf 1892455) (lf 1892455))) (node (node (lf 17044108140563) (lf 12215148598) (lf 17044108140563) (lf 17044108140563)) (node (lf 864788446912544912) (lf 12080021544) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61028197523471) (lf 78074452492296) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 17181884534) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4764803079) (lf 3162391) (lf 7305739412282139934768) (lf 4764803079)) (node (lf 121506572181645) (lf 7822284257551779889168) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953558553) (lf 8265006135112823734324) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401625) (lf 8560027917512914272268) (lf 5973401625) (lf 5973401625))) (node (node (lf 112709673787525) (lf 3260743) (lf 9003074085033454960744) (lf 112709673787525)) (node (lf 57727649128485) (lf 123155503644696) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228243487) (lf 1044920334828765192) (lf 4228243487) (lf 4228243487)) (node (lf 6510321753) (lf 1153055654958497812) (lf 6510321753) (lf 6510321753))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510375) (lf 7084333437505344225310) (lf 97318524510375) (lf 97318524510375)) (node (lf 15637995717) (lf 16510050422) (lf 15637995717) (lf 15637995717)) (node (lf 16577781959) (lf 129754184122416) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171548823) (lf 639043) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 117653516173352) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 129751499767816) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 8781442902787499622436) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 9076770958549554233392) (lf 13356032135)) (node (lf 999903581552459926) (lf 8264843990133075312664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288719513) (lf 918834384776822838) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905638552) (lf 107761669537806) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 25840603766799) (lf 3359067) (lf 25840603766799) (lf 25840603766799)) (node (lf 15772016811) (lf 10469310492) (lf 15772016811) (lf 15772016811)) (node (lf 1441187619047702576) (lf 1098963530625744908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 6494001593950499291158) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 8265006123018195828766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302231115) (lf 882796796832153638) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469458493610) (lf 129755526299716) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026205551422750854) (lf 6715299469142098378768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 7231871349203642138632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862825560) (lf 8781532974780047196196) (lf 1693418338862825560) (lf 1693418338862825560)))))) (node (node (node (node (node (lf 155655) (lf 17249001711) (lf 8781541981979301953572) (lf 155655)) (node (lf 31337759301641) (lf 83572547584016) (lf 31337759301641) (lf 31337759301641)) (node (lf 6936804533563976614036) (lf 8264961094718503436332) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 9002758780282980319240) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 22541666230281) (lf 3162407) (lf 9076843016143592292400) (lf 22541666230281)) (node (lf 1351843) (lf 86871619387416) (lf 1351843) (lf 1351843)) (node (lf 101717040857240) (lf 12214452278) (lf 101717040857240) (lf 101717040857240)) (node (lf 680011) (lf 135249460641806) (lf 680011) (lf 680011))) (node (node (lf 43433863536651) (lf 3318163) (lf 43433863536651) (lf 43433863536651)) (node (lf 59926672416805) (lf 7527055294175667142684) (lf 59926672416805) (lf 59926672416805)) (node (lf 141300197744817) (lf 747682759824424974) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 7969786155846221561878) (lf 1990891) (lf 1990891))) (node (node (lf 83417800140907063963435012) (lf 95668450738216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 112160789856286) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679437) (lf 1107976778201088038) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 118760544075846) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7969786164642314584102) (lf 7158066364012550996100)) (node (lf 119309428007063) (lf 819734300642836496) (lf 119309428007063) (lf 119309428007063)) (node (lf 93696104730989123407757334) (lf 116559775957036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 1153022668803866632) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1006739467) (lf 3522869) (lf 9002983986652628320312) (lf 1006739467)) (node (lf 8412526040113556504708) (lf 7084333434206809341976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564851) (lf 123158187999296) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 82473304375316) (lf 6510321741) (lf 6510321741))) (node (node (lf 711647915559436422) (lf 3252619) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304007577765) (lf 918820091125661724) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630403) (lf 1071941933398343700) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 96768029491236) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626117) (lf 918829992434565166) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416572945) (lf 864786790262095912) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062970472097464516) (lf 1044943975603830854) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909361) (lf 135255500439656) (lf 909361) (lf 909361)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 8560181054193896308774) (lf 10000375941)) (node (lf 1269907) (lf 95667175669776) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 963865983540903982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 118756651761676) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 81000833945388945089052676) (lf 3522881) (lf 8560262136579375169606) (lf 81000833945388945089052676)) (node (lf 31338833174565) (lf 8265006119719660945432) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559197) (lf 123159664394326) (lf 12953559197) (lf 12953559197)) (node (lf 6376054863) (lf 9002803822876323872788) (lf 6376054863) (lf 6376054863))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026184060967) (lf 86866653413406) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670172895966150788) (lf 11141341222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 127554489745446) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650327059) (lf 112155421147171) (lf 30238650327059) (lf 30238650327059)) (node (lf 3557187603) (lf 918839882200645672) (lf 3557187603) (lf 3557187603)) (node (lf 6510206993) (lf 8559955857719852957704) (lf 6510206993) (lf 6510206993)) (node (lf 7852433461) (lf 7969741127546529169444) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 9076626843361478115376) (lf 4764917767)) (node (lf 8117414155484147122316) (lf 112159850332176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953542169) (lf 954862082686828596) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438565912) (lf 1153011673955860492) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 112710479093893) (lf 3244369) (lf 1153055660864077932) (lf 112710479093893)) (node (lf 57728186064937) (lf 7526983236581629083676) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819292335) (lf 698140415009931276) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 118757322850326) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 12013707411) (lf 107212853329948) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221927) (lf 7822230222052832739358) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638143173) (lf 828752501791981604) (lf 15638143173) (lf 15638143173)) (node (lf 860261) (lf 107764488110136) (lf 860261) (lf 860261))) (node (node (lf 118208171532435) (lf 14362001443) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593222676) (lf 1008923970718318632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 6125057697579801018376) (lf 16309182611) (lf 16309182611)) (node (lf 1112522164304265398) (lf 7305739405685070168100) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138821) (lf 16577847519) (lf 8781623046772594769956) (lf 1138821)) (node (lf 48929945329673) (lf 702640711941718032) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 8265006130714777223212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 7305703361494888349704) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 9740061028098481635332) (lf 3326247) (lf 1153051258790969392) (lf 9740061028098481635332)) (node (lf 1351717) (lf 819738698689347608) (lf 1351717) (lf 1351717)) (node (lf 499763) (lf 123157516910646) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 7305649321597894688782) (lf 1810643) (lf 1810643))) (node (node (lf 81604190059559036492267526) (lf 3490145) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651620) (lf 810733700068573212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 141300197695665) (lf 891797947900542990) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 7969822184643240591382) (lf 1990819) (lf 1990819))) (node (node (lf 86321931657363) (lf 13086867496) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 7896161313535881281566) (lf 35737416622121) (lf 35737416622121)) (node (lf 7315497029) (lf 972874286937866288) (lf 7315497029) (lf 7315497029)) (node (lf 130307833036972) (lf 134153707094086) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 9002803832771928522790) (lf 2483101701)) (node (lf 119309428007049) (lf 954842291477217296) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091751) (lf 98967723868206) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 9003056017858387312648) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 11476787339) (lf 3473719) (lf 9003056044246666379320) (lf 11476787339)) (node (lf 88859811120685952419553314) (lf 6715425574329711493144) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1466523) (lf 13690847308) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 107762072190996) (lf 6241755165) (lf 6241755165))) (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915460010125) (lf 963856087936253980) (lf 103915460010125) (lf 103915460010125)) (node (lf 55531042086981) (lf 738672804676984854) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 118758262374436) (lf 16443613413) (lf 16443613413))) (node (node (lf 6641530511650192507012) (lf 11677491246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 1008901980485435432) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 1071984265065775208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860209) (lf 135255768875116) (lf 860209) (lf 860209)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 8707908129171172032550) (lf 13221666949)) (node (lf 51129237020685) (lf 7822230214356251344912) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653869361651826838) (lf 123156980039726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 135249326424076) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 95117487743115) (lf 3227973) (lf 9003056061838852423768) (lf 95117487743115)) (node (lf 26940786663433) (lf 963853888912998424) (lf 26940786663433) (lf 26940786663433)) (node (lf 864795044384964764) (lf 738675560167014408) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843423) (lf 9076626827968315326484) (lf 1843423) (lf 1843423))) (node (node (lf 792713258540826760) (lf 918841536568459288) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61027123585063) (lf 10603528222) (lf 61027123585063) (lf 61027123585063)) (node (lf 12027736546106338197510) (lf 13288824902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 135251071254566) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546404981246148614) (lf 963882483530252364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16308936883) (lf 1008911876090232872) (lf 16308936883) (lf 16308936883)) (node (lf 630801) (lf 91268592222216) (lf 630801) (lf 630801)) (node (lf 134706416484532) (lf 9002758795676143108132) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 8781532981377116962864) (lf 11208302727)) (node (lf 10551960982613777399830) (lf 9664315408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825639449) (lf 116560312827956) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 8781478918390379118604) (lf 15101272279) (lf 15101272279))) (node (node (lf 7526974222789667537028) (lf 3539285) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 86871887822876) (lf 1400875) (lf 1400875)) (node (lf 1564847) (lf 792718755963994124) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 134150485868566) (lf 843877) (lf 843877))) (node (node (lf 14161436819) (lf 10469531676) (lf 14161436819) (lf 14161436819)) (node (lf 96218744414351) (lf 7527091324072197799966) (lf 96218744414351) (lf 96218744414351)) (node (lf 127557845958852) (lf 891802894427799588) (lf 127557845958852) (lf 127557845958852)) (node (lf 7449976939) (lf 129754720993336) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 7084333445201925619756) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 8560027915313891016712) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986815065) (lf 8781478931584518651940) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1138823) (lf 140753998954686) (lf 9003056033251550101540) (lf 1138823)) (node (lf 10330573028832560988180) (lf 6346391609265000529936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638441930791) (lf 7896125292435443646508) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 8781442887394336833544) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 9731907719) (lf 3457325) (lf 7305793459875714990136) (lf 9731907719)) (node (lf 88255274414894044026257412) (lf 954846689523728408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1007679) (lf 954868679756595264) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 7305658328797149446158) (lf 1827019) (lf 1827019))) (node (node (lf 87420906365067) (lf 3309923) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292645) (lf 7084369465202851627036) (lf 97318390292645) (lf 97318390292645)) (node (lf 1153027620231151792) (lf 10403086356) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 7305793441184017317910) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 918828892922937388) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477615) (lf 123155906297886) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939107644646129676) (lf 882806692436803640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 129756868477016) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 7969822193439333613606) (lf 4630618117)) (node (lf 7969822186296669536392) (lf 6641602564839673528336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 78074720927756) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1155085) (lf 3473723) (lf 9003074058645175894072) (lf 1155085)) (node (lf 100617059360903) (lf 98966247473176) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575925) (lf 123158993305676) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 129752305074196) (lf 14832804045) (lf 14832804045))) (node (node (lf 1140973581) (lf 3219847) (lf 1140973581) (lf 1140973581)) (node (lf 6936768500368374268044) (lf 117658213859356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 11953940565910645915652) (lf 792718756635082774) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 134151425392676) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864788446912544912) (lf 918833285130780712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5302181903) (lf 76974940848136) (lf 5302181903) (lf 5302181903)) (node (lf 16577896691) (lf 17181818990) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1153051258119880742) (lf 1006706695)) (node (lf 10478164998020038606860) (lf 100065222246416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813337) (lf 7527136372163099492404) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 7231862344203410636812) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112711552835723) (lf 3162439) (lf 9076897081329353392216) (lf 112711552835723)) (node (lf 57727112241161) (lf 116558433779736) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592287) (lf 882790748243132424) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 1153040261795479572) (lf 1826975) (lf 1826975))) (node (node (lf 96766755192968) (lf 10201096216) (lf 96766755192968) (lf 96766755192968)) (node (lf 91277957880799342247591950) (lf 774706002561171486) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15503777927) (lf 15973179502) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 108863462883376) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879251) (lf 116553870327843) (lf 118207768879251) (lf 118207768879251)) (node (lf 8929043885775664726162) (lf 963882476215304232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 108860778528776) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7969786163542802956324) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 1153030368069730352) (lf 13355835527)) (node (lf 122606218043535) (lf 5829873772398985314328) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825541145) (lf 7896071254737473241142) (lf 3825541145) (lf 3825541145)) (node (lf 123709622493337) (lf 91268994875406) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 7527046286980976582788) (lf 3490135) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11611234443) (lf 918820090991149084) (lf 11611234443) (lf 11611234443)) (node (lf 11806208975238779568176) (lf 972862741059141644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 6789140491931134230550) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465171) (lf 107212987547678) (lf 29139004465171) (lf 29139004465171)) (node (lf 131403384938639) (lf 7527136360068471586846) (lf 131403384938639) (lf 131403384938639)) (node (lf 127557845958792) (lf 792724804284579878) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040943819) (lf 17181376568) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551489900690) (lf 5829855753602429288464) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 103916265447573) (lf 95669054717996) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 1153011673687425032) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852597305) (lf 7969876235535350530084) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204363) (lf 17248813248) (lf 1153052357497307172) (lf 1204363)) (node (lf 101715094462613) (lf 711647911196475408) (lf 101715094462613) (lf 101715094462613)) (node (lf 93694038668630720082395158) (lf 1008900880974069804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 7305739390291907379208) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 10268778629) (lf 3457327) (lf 8781541992974418231352) (lf 10268778629)) (node (lf 810742502000967812) (lf 6420241640352802766872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564861) (lf 8265096213702441074752) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 8707655914397899292686) (lf 1663131) (lf 1663131))) (node (node (lf 96217938927759) (lf 3408241) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739125925) (lf 864776895597117468) (lf 130303739125925) (lf 130303739125925)) (node (lf 581699) (lf 792718756500865044) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 9002983967960930648086) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525703317) (lf 11543085091) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703017) (lf 864785690750451752) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 140749837656120) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 17181638744) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9076626837863919976486) (lf 9463472261)) (node (lf 253979) (lf 7822194185559232315408) (lf 253979) (lf 253979)) (node (lf 135801968418967) (lf 105564793733166) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 90169349013516) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 42333143965709) (lf 3408193) (lf 9002902928456405270596) (lf 42333143965709)) (node (lf 1035923583015338118) (lf 100065759117336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094074909) (lf 15033172046) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 7231862348601457147924) (lf 1826911) (lf 1826911))) (node (node (lf 26939175837705) (lf 783715955024183312) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707709974640019669132) (lf 810734797835272222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295801989) (lf 1044920335768289302) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 101166210285606) (lf 7449944167) (lf 7449944167))) (node (node (lf 17044108140551) (lf 918841539252813888) (lf 17044108140551) (lf 17044108140551)) (node (lf 105564995960976) (lf 864791188308672552) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510207053) (lf 6493893499862860808200) (lf 6510207053) (lf 6510207053)) (node (lf 16577880243) (lf 6494001601647080685604) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543626759) (lf 3277079) (lf 7969822198936891752496) (lf 1543626759)) (node (lf 846763051944411276) (lf 8265006115321614434320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543159) (lf 105565196386356) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 8707601870102859120652) (lf 6510288981) (lf 6510288981))) (node (node (lf 95118293082253) (lf 3293511) (lf 1153051262549065832) (lf 95118293082253)) (node (lf 31338833158153) (lf 711654505716105244) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575607) (lf 1071941932593037320) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 90170020102166) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 3422724115) (lf 3422724115)) (node (lf 97318524510351) (lf 783713201815928862) (lf 97318524510351) (lf 97318524510351)) (node (lf 13356277897) (lf 16509788278) (lf 13356277897) (lf 13356277897)) (node (lf 16577781927) (lf 130853695766576) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834823) (lf 1597518) (lf 100615582834823) (lf 100615582834823)) (node (lf 64325255864357) (lf 123151745400872) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 130851011411976) (lf 16309199059) (lf 16309199059)) (node (lf 135805995245751) (lf 9002803831672416895012) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 1153040263674527792) (lf 7305658333200028598407)) (node (lf 999903581552459918) (lf 85772107743256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288703129) (lf 7896125297933001785398) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 118756785979406) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 15771984011) (lf 6641602571436743295004) (lf 15771984011) (lf 15771984011)) (node (lf 1441187619047669808) (lf 698139315632504846) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 6789149499130388987926) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651726) (lf 105563719991326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 891803996086911014) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 130855037943876) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 8264952087519248678956) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 7969741112153366380552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693418338862825528) (lf 9002893903664964468772) (lf 1693418338862825528) (lf 1693418338862825528)))))))
set_option maxRecDepth 524288 in
private def p37811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc6c4482b87b20c0c1938d45006a2f8c440882b109a20d406480a70f3a0db468148358492091409881370282340c666836d00d60492301c72f0f121e2c2ac85a3100e203430391cb094a12c4257881f23ea180c41a8511064e101c30a91e4a3eb1d8c3ea860b2399472e397892d1aa52f8e14180350e320a5a496c74f0ed520d626283fd0a1e0cda301c4c5075e472c84345598e5e1e243c587c50efe1e545f1880d0ab227f4301838506560c6c25987bb0f961f341e585a5103a19e4335865123ea20d4490c76923e120d63d88921106a24b440287fd08c611843ec8a98a3eb2f143b487b1124220d4496880508ee2afa8f9c7691ed9180e39787890ab227f45f1878b0c060bd418f879d0e021d3c3ad87cb0b4a20748ef91f197d617145f051ef89aa13e28f6c4d509f547ae25d84faa3d320d449651e78b8a2cc28f2c7cb0e021e728f1c51d0a69478649a88d6a3bf477c8f08f47058a3cc28f0c2dd05a23c928efcf271eb60b2c79e49fd8d261a7c2d446038ab220345f1872f0f1627f430151dd85060a4a4fec72f066212cc3dd83f10f99180e19b84c9098a1f542d2c675103d15664058be30e5e1e243c580e3065a03a4199859d0b4a0cd42ac86a12392180c3e545598ab21c043b591d293ef28144fe81cb13ed156625787cb0f9a183c20385590cee11fc40f45598ab21d3c8e945598ed64774388801b014615cc3358558a3bb007429380a30ae5474e6a487af1aa52f8e39787890f16202c403880d17c61a4c34f86e50b52207c19691dd23a61f328eec4a50a221a7434983ff0c321f2c8e9c7010ed647366ae8d510fde354a5f1c80d10161cbc3c5878917c60cb42ce85a506420cd437286a10966207c3dc851107da1f325f1c80d100e202c39787890f164734380870f0f76474c35986b7103e1f54262911109660c6c18f8511226a0ffc23c876b057a2f8a8edc51d0e2e14d28ecd15b11012f8e8eb8be31f061fbc7bd51d79eb21ebc7ca4be397c61fbc8eac7af1ec52f8e7ad8f471e623ad416285f3152e19945f151d3901a202c372881f098a47463ce91cf85ea12ca8e6c72f0f961f3435b84c90dca16a440f869b0c320ffc1f98511063612ca303c72f0b32167c40586a10f72181c3e551cb87fa0cda8e4c7b90d41471e0a1813d1c6d47160b281b0a38713c48d951c183ba1b5414040f78dae13c440c40f381e6003c07b491589d224528dbd1b70dbd46fe35b85390b5146f636987e5102d46ee11f84db038209ba8dcc23f09ba043413851b789fa46d64878911118946ce122827ca3631b3c40e91af89ca20628d6c6330373453c43a41b3836600440dc51ab801200142c880c68a370a1c021873707fa0a9228cc51b093e1462413c83f104b002c4138824a3531ddc2c2507d80f641f2843c3af226d218e4978862a0fb149c321875d0ab141e683c90610fe6421a82fd1a920be1fc483e51a98ff61fbc83351a789de206a8d2c7190525468e14484350581468627588148c23181c30886a0a33f0a243aa82bea33b1ca43b5519b87a612ca8ccc6b70b59465e1e58448a32b013c0da5193803e07d28c8c16503f1463e292828700a2009a8c6c5dd0d41462e398859f0a8d462617a833690b324dc42c51879a261a82469c90711a5461649b887ea3071edc3f3518182ce12ca442c04d080a06d2419c833110902d612480b4a2ff0d8c1ae84b291f7246c47d517d8eb21d841bd47d387e21cdc3dd87d2a2df007c0fe4871a2de21c28bdc2c30eb61d7c40d51798ebe0b028bbc289058545d60b581f2a2e705940f950f58d6a43d28b8c4cd04c545be49d8908832f06a40cb8026a2db064c0d18026a2d71c1c3e642638d72098a8b4c6b70c31459e0b584b2a2cb1d748b1c5270ab1458629387610ab14536121914ca2bf0a243b082c2a2bb233c8adc9271099452e121914a90b7246c42d51598d6a2caa8abc7b70f95229e35985a8907320e44535155926e23328a9c761058123c649d88f0a2a321a448548959272225247bc91111ed453e41a88f4916323dc48888b0a29b1aec8a5c4c704c9452646989071105451e262912ca1ef1aec87b5145914a24bc4355143848a092409351418ed20a447ec513f8ee21e2a89ec2f506f544ee89d87f50fee3daa89dcf6d0ff23e5289ccf731f361fec7d249238756021c6e84837906e248a89bc4c50a2144d623f90f8a26712b41c1513181ce0992897c28b051a12ca896c2f5067944ae3f687eb1ed544a62c086a0a24f1fac3f48f94a24b08cc1f58238a24722fc27d512189a6442a88fc8bf10d324e4434511d82da09f288dc8bf114724e445151198a5214ac35051178caa175c2fe51158bae18ca889c3cb22230bd426484b2a21f132c0ce85009133099413084cb036920ee45e883b113222a4886c3590932108a885c3c5084544260d2823a922b09140ed827c910f21f4096c935110d04ae09580170259231e41c88c69047208c48a86f2913f249444f510792762262882c165004d440e122827e8c37177430d510180d6049a87fc23f075a135c27e827121fb22f487dc93b10e121e64888878a1f3130c28850f7848603ac87ac4cd04c9098e121819f04c543ce38386ff048a09f40ee81db0fcd1406121826289ff140424684fea1e308f435484bb04a943be11f86c509ae09ba876c57f0b4d43ae22e84d309fd) (ReplayFast.packedGroup 6 0x90c13042678486099a153c287054d0a9614382a485430a1c15042a3850e0a8a15dc2890575151e292854687af0a341eb45e98a5617a214fc287053d09ee122827a850309141404279848a09e28bcc07922f14a3e03c928ea55f0a2c95752b980ea4ae28dec4eb2379457e03e915e9d17018c0348e8aa64f12b42548448a64b074c0135323829a028a990c117004d0fce35c81b486830fcc259433b8676128c1a0531f82e608d298ec14b01454af6038916292071a2c24e92bd12054c6e19a84b2a63349f486b5317877e44441e0511389ce444a95ec911117123d61ec81b4919b01bc952488f9176223a2fbc50f091517be16a92bc8a9f16042d64537885212ca29ac03b0a3e222444789371176233447085350a6e15442a785f70bde1b1c2be868b11ea18ca98ac0a3001e04a28bcc289088a45e2989c82511b14c4621b8488a61f0a2421b875f05790b0614482c1057e10a48bf47938d761e4a952c289254923a649c88e8a61b447c27b52ff8a3e4bfa985c32d07814c2600f81b6a46701f48b046138c2648ca983c51d0a6d0ace14282b2a57b0a143a192bca55f1dd49575305886a122290cc0790512111490c53038e5e455a8a9c28922a54c06016820f011d4bfe3158550a4d70a1493552fd8d1623d647a892f1201454e21a9152a5f702b435052f980ee458a97bc13f01194a963af92a4a5eb1dc43c452f3a3ca023a978c15d040a073a977c26903e9213e49a884ea577089c95d52ed803e04ba48dc6cf0dd1217e42f891b10854bae37f876aa5d30ca40a852e78992103a944c285059e4a221dbc285082610cc23c82b506860eda972c50f077d4aa63a892a8a5c716f496692dea5a718ac96952e18f3a1c1c3f340938e4e024a96fc7450b7a435a96ec7070f394b4e28f82d325a5074607e81d0a5a71d3496992db88324a4296cc28922a5188602080a28c3b18743478620a5af4a7c32252d58e5224b2969d2750aa14b461a892cfa1ae4b36089885111b54b2e35c8260a5931dac963c6f70f394b162568378a5534aa43f352c38ea24672960c4a306f14afe01d85f302ba14dc0e788cb10bb24d442e52bd88320aca95dc641087207da1fbc35f09650fae1fb83eb096510ce216843306514ae61b2919ea56f1c0c3828026a56b10ac25952b3868604a293ad27511bd4ac62d0859b0d414abe1af831b015e0c02221c43d088612ca956c7530ed516962d287caa55702a40a48128a5531be43b552a78e4e1daa049c7710f19024627784b2800302440008092a54b10dc16052a38a3a00c429b52a18ee21e728c8c21f23214a7e3a8876aa4cf499c3c4529d8e4e4a4a94dc86910e547968f288cca53300c43265297850a1d2c20e82b2a52b1ca4949c7550ed54a46142874d05654a3e3aa91a2a51b0a24160528b89e21b5c40b5289868a0ac2943c367233d4a1627892838dae46ca940c413091149fe30681b086530ca418c84b2a4fb455446c527b801a006493cc60f07fe06d293bc7e70eae46c293ac907111949ce34b85a6a4e30cb42d180f0a4df18ec31cc6390d4149b6194825b246149ae1a382b0a4d31e2c933c7070f95193628e87210be214da325c64b0d2a1932932c66d24c7177432452618a3e15440e6841111b9497e3a4862f0aa12116047844f920e2112226c44d094e113a92ec03f028e486a92dc7cb079e1f3a92cc4e52269222e4458851924e214292bc011001a07ca92ac00d03e9494e14282d3056247f404744119236217a206c41109421032928c6b1249f1b34372515380fa454a926cc5f249712dc25c8c00a4931a34923c4eb102d491601f80a3002e03c20fdc1fb1d5a083c7b541fb841a084c75941f783f600640fb5243a486491479882df1ed9491617182eb1e51490e6ed8dd305c23732920c28700920a7a91fc4d70d8a46da91ec47708e62ac291dd23b1d663dac1018ee6a47748ec756820b1d4d48ee10882051dc539ae73487a31cd51f5635886750dc91f3e3ea86f90f9d1e4e00f80d511311e3e3c986f70f1d225e4928896a4731f1c650523785e20d6291ac739054d48ce30486a0a46302a4076522f8f6e1f32916c7b70e6a1f3213fc4a5093e1b4413f522b8e6a48a63769224a44f10cc21684b2858713a427682c2a44b1b3c372522389ce111a910c16503e932b62e485d10b9e32b290fc731227d0a4e141803506160a4a90ec1650369486e05480f0a23b091488e86a0a4331d7c1615167903a1baa376c5250d621acc2a3427da2ce09f2375c6ed0d1a1baa456c92f115909961218264a42f1b4437252158492090c07750798152049a82fd05f20f1484e14582f7004d472e02e91caa4231384288520f86861e72906c74d21af147c2a750bba1761fdc3fa90a8a17742ec3fd90d6a417147c0348550a4130f2c2595207881e122a902c7ed0fd6428a901c04f03614806144875b0e2147fe02d805d208d47f6096883ca3f705b431c85e8a3f31d6c03782be9b77050c0a28dbaa3ef29443e38a70a3eb023443fc87f23cb24dc41f48e5a3c223928e5c51f0a9e2f8e04688d791ae24d441e48eb8032007c093488185ea0de2426c5c50ba228b241ac92f11d520ae3f48f628c0f3d8c3f48f608c071b6440f45598e5e1e243c585870ab2168c2cf880b100e181c8e586030dca182c3ea87cb0e0233a425284b11aba1fc4415833707fa)) (q (ReplayFast.packedGroup 6 0x93e99688d922aa16dc03188e1111e15a479592d30e9a147c1278f29069a0104051927b076f351471f8f370fd23ce479d850f076d0d368aa834d1d5200ec8ed85870b1e4dba418c58f23b5093e16a931d08c627e208acf2500c64cb4470888f1e5e08bc9af8f30821f043c2b18f2c821f4dec7974003a6f601b480889272662043c2db8063049e000c7e48d6b1ca5000e2a4852d0ade018c2db851f00da249c99882850e9a4cb446c88db11c24554428888f1cba3afc38b92ef02220454001835123b64c1c730858f0bd6397c33e926d1c7217e473385591cc5093e1278fc70ad23f0a127c0630b6e152428f806d124e0a143a6932d11b2236c4708851111e397412785691cae3afc9be424fa6ae20c4127410f821e3f142b18fc6821f3f8428e852d202201b414280611cb6158c8028e59268a029c01b92ef1d864d4c9b6815b05aa043c0fc8fe7008210e448c90089cb70184142900d1cb6400c80792ee9fc33fdc2b18fe09fef400c2af8ff6a0230894111900d20223fa29bec0a702214dee79887ef26f33ce479d88070f463cd29bbc65914d54dd679887fb1e514dce90688e50ba54dc62f98532a6df3ccc922c32d24890ede24483b709154cce27584b29d8b0cb41dd4ebfa2aa0184142826903ea07dc910815b08260ad408188251d7e395c01d8e389d7f4b4c0198ebe9d8714740308285266520c60368223124e396c053811104d207d4910815b10623b0a642cb8b0382321272ec06d124e3974053811104d207d4910815b1d8a20c60198830a6db01841428269021a07d40fb815b082620bc44682b4a6d721a48785369894609920e8c20b083228140e882b4a6cf10ac0fc536580ca17ba807c5bb22c61d64807536387fe185a977c51d014e4b4c01b92ef119529b6051801103ea07e4274910314d62804368865b14d94d863ac9162a5df213c410811102b64bba9afcf290bde3b7a9aec6b10c3149e603092789fc315a47fa4fdd9fba1ebc7eb4fdd8fde1e8c3d78fdd1fc2201c7f1535b89e24d6636b9102a6ab1acc2d350118fe2404480988070f46403a9a9c28526aa4d4c28e8ff4a6a7029c030934526aa3fd401b9352a6af400c7e38e5b26ab018405381370b6e4cb498e88db082621440fb826902214d4e96988cb025a2084159815b26a3104c0fc5333814e00dc999534f833205c2969c03725a54d363909306a6970d141585349893e114299ad33502254d1e34b86e8a68b1d0c3a69004a687131c280534185ce3c9a99fc3cd02e14cf61e88170a27744ec7f58fc105a23f4a99dc6bb04c14ce646786f123c54cce99992d2a66f1bbc8f1533590a220a298cc0370e824b4c93e8550a3571adc30c869b0b513b0636b827a9adf1a5c3724d6b806e4b4c3a09318920701bc89c45b991ce233a2d9c6d104f50d2e1a58f2c869b01841428ea91c7e3b7c0ae8033014e20921a5cf2f0c563b7a127cfe9201a0b547e3424d8b0202d20b0cd6d0d41057e2c891e2821f16dc2d985b9200a35ac6b78e591fea3b047e280a70a3a4b4c14280611196233c410884f22b605840af91ab021e093c126834b069a240a999c82111954cc673a81371c7d39567f285911ca94c8e3a090d6a01701841a287430561402680487e920154c7690692dba4ea4a42969c59123b54afe2018616a34b1644299517ba2f64832803c7af1e4d3a3e8d28e8f0b76401a944c0cd004d49e6996874d068a45ea936c165244207e4930c4e924bf1b4488152538d6a132c13252058d6a09828d2c5b70b6a3a52445c11311160ac28bdc8e1111e0ac289dd13b1fb20b347e4513b85aa0b9c7df513986ce44c63ad82be9fab3f543d79004a243081495f45a58e5e169249dc06724c124e602d92529133090c44c493780d24b4a2acc7710ab124d6144917a925f44ec89c4927807e4c8a492c06b263924661169278922f016c9444911829249b2487c51f24bd241e03492da920b1fa490249018506469212ac23d04a909ae11f826a84e308fc13848ff8d7644c214bc283052d0a56141829484af08f412b4259847a0962128c23d04a1094e11e82528a63147429845338a3a14ca464c455224109ce11f827284df08fc137426d847e09b215ac28505690ab614282ac8aa3147c2a842b1850a0ac2157c285055d153628f854c82c723240b148b3919222ca43dc8c910f521be464886e905b244441648bb9222243a432c91110c920c645d8830908f22ec423482f920e20ba46fc90711bd238e49288e29127249444948a5925e229245ac9391169214e49c8852916f24ec45b48a9927622a2473c92711cd212e49b884a904324d441046f392321bca47ec9170de51a2e482868a9173240434548b791fa1a2a45ac8ff0d15127645c849c90ab22dc24e4853916a12720b1c85502c520b64298162801720b400548299052002a410c821001520be417800a906320c400552698e5e49a2997c7070f154cb63a680690b6e435a965c24325954b7e03192dea4f708b493d532b8d6a485a994c66924a14a46034929085870a241615235850e48d28fcc28923f10a4e38f8292a3f714ac8fd520d80d248328e0c245238146a629491a8a3731b2c8dc508789c2421a8c5c5252315468e03c91a2a1eb090c87a51598d6645620b8c24702e10c061458300857f0a2415f42bd85120af22c2c5290b09097e121825e84c3) (q (ReplayFast.packedGroup 6 0x139440e8516a5bb49dc3ab92dca7db06ac28053eb89ca14529f4c3b327cf138428b53e58d6a4d0a9f1c1c5084509660c28258a7c3047c92f53df8eaa0af29eec73705414f6e2c286a0a7b3037c13253d790d221829eac33727a70be43c453d18e5e1f349e7c7070f1143e626f847921f14f36026829ea7971cb415053c98d6a09929e3c4df08fa14529e2c05b0e9a023c46b8550a2bb1c948ae53c3843a48829e0c72d277f010c151408980ae04e404453bd841a404443f8000a77700f49b691490c994ee602381b704860974350510580e644129dbc74d05614ed68ae813f23e94ece22780009ca7059c1eb488580ea394a307c60f11094bb603992ed03f9215638c802f107e20f48c2812d12020a5472f84bd05e221529d8c02f027e47d49c853af8282000242ac74300b6397c15983c509b20d6444f8854a73f17242e7939ea75b1b3c40b53aba5e619329d4c15914554d362fc934c9ad701d46b5520fa41e0ac29d3c70125b94e960168fc2a747012415153a18e720144151539fa3c649f693e920ca73b22c4319539b90fe0a529bbc04d26ed23d639288f4a7331b548815397801a0a929cac72d12593b7e39c80511dbd4e4e15f911325194e4638c915ca71f1ce40288546a71b137c89a51a9815a46a29c5c77906014e26018808ea70f01342029006a70b0ff4152538386ca4aaa9c0c58723c54dfe1098000a6fb1c948f191dd0b0e0c0c90d537b80a23bd2935c74724d54de618280c8a6ef1cb49bac3fb05494db61ef936ca6e3161c9b7c72523c54db6391829482bf1c940af535f8e5a1daa9abc745005605042da91caa6a715fc3be53518796112a9a2c74705614cc63a3805b02760d44990c08d23fa0ac298ec0791de90b0698982c10dea0a9415183e9062e45fc259842f05754c4e19183f5053d4bfe3b082bea5df0c5c259450386460c5c1f484b306d2140c1df52b38e8a017401585b50282469486b526d80ae49b2940c47f078149ee3969292a4db4b7c8d2c8d701150cbe1fa832ea2ef2124064516180d6051c0548e54a2bb00d418291dca02300ec1eec3dd0529403e03284190565402641a88b8a00f1cdc15250038796139c22550018d1a19227ffc6f505453ff6264912c9ff7038c2d54ff783ae05c27f2c04300de3bd27f0c72d05453f7634a86e49fab00f43928fc307ba3f3646a883305293f0e2f993069e5b01b4051432f865e0a7a77bc72523ba45249834ef58eaa1cb476fd28d057e0a9488982a29d871ce41524ebf864a0a8a754c06d0446028a74ac51f262634ca749c043053d3a468c28459052939d603780a29ccf01ac0514e65833a132c35d85009cc70db495548f5807a4c1c14a85eb11e939862c892d322ba032272fc74305ae0ac21edc83f107a4614096829523ba0ac415984bd07b60bc426c88531cbb22ac21145b180b60b5c98045ab8b561a442d84e5b825a3954948801f26a139663a68069068e16d48bd4e5780764dc272ac74d00d204b495982b09ca70ddc3ad91769c73059499092209ad70ddc8984d3380ce4bfa001c0031ce934be23e851094db18ac77b477586421dd41a64a6b8b0e1e2249dc851022524660b2919491230f2c20346278ebe0afa1a5c6150811093e17e87108007000c1a58627119a3ce4127856d0eaa3cbc3f58890849f16dc03188cd1e721d2486b88d922aa01bc798824f1e5e15a41178f2b25a638fc49390068c4f000c79486270ada1d5479787f91123467479b46279e523cc43f893788bef18542a345ef869229122c6c6ff0f1114c61fc850b09150ede3bc834d81560c021a5c34b1e59093e1278f308697000c0379160849f4dd43f788cd1e71043e27185168007043c0018e8d0f5e1eb43d38e911d26045474a410f8006043c7df87af1f921eb43d38fcb022a3f32087c003021e3c9c3d687a71e6a045479941d18e9e4a82087c10f03a249e41688f3083a3000c793410f821e000c0e8824f0ac63f52127cfd70f5e40320e8c0030ca23f7479841158e4e24b2001ce7500063c9207dc62b1de9000e001856d1e5e0edc08a932d11b24554001856b01f605340e8865f1e5638fc01b91a483a304c499688e1111e236c428874d0b6e01849b9858703a2093c2c8858f1cbe1c9c496876b1cc21bfc1a8878d056a0ed4940424f80c2395c053859302263fec1a88727125a3ff20e8c24f069903ee1db8115265a23648aa85b7000615ac2b2856d0bde07442c68f2b1dbe0d2c07d8ea90bee3ce43a88acf0cc61dac38987270a62163c79945f78fd63cdc79d83ff0bed03ee3a6851f00c20a140ae820501f516362f7856b0ec602042c68f2a83a34cb4470888f11ba10443a680611e523b7c1a581d08bdf01b4536892726610ede001856d1e5e02840ff8115265a23643a685b70a3e018414280030ad615942b6876301020edc11182291e5616347548edf0696057407dc03b104a03ec49d458d88a60e149bb9373145a16342c482ed112229ac31586270c4a34bc69988b6876f000c79487f90fe63cdc9618f38869b3f943fc87f31ffe4b0c800424f8b22163c72a8e5f0fe61c9c94f8e64822b000c087c5651e59000e9bd8003021e04547928f2f1e6215a499688e1111e23643a680630a3e093c098813726623cac76f834d007e249c2f780191e5224641db424f8ad24cb446c91551e564b4c127814d1c7d) (ReplayFast.packedGroup 6 0x33e466e8da7028a091c1248ccb1b5b35c48c7857299b747942994ccb999601740158249048a0b6c9ab808d276a36bc41f86ef109653746889321025e0ddc6c14ccb80ba00ac12382490b22368c8c78d7105b64ed437785c123952996a848d5329be1c9c53287610ed529966d68a651992541c293869f048e1a4c34e82492a3e0a1c8c780270b52335c026859119961584a728cdaaa3f537ca83951f0ee21c9c34f84b1094a1a4c19b855d29d5547e5328d492a3b1e9c66f4dad94ca3344664950729be352434f84b1048e12ac349869d04920b34a5f8cd5231e4ddc2b085a919ae332c30c8cdb0b2217cc08a837b19be0d1c6204a65aa0e352434f82470d261a7412481451b5a0b3c17294bf19da35ec8c793770ac216a46be86191a3a36042c885f302b229926d6cd49028a541ca6f8dad19da016ca8e9515011a20f4096926b022a33ea6d6cd49028a541ca6f951d022a00ac29382470492547c1438027009a548402d808d107e20f48aa812d24d6369469385911cae15846d65521aa3e09241238527050e009c0268d7d1a3a1644a91883f22aa395ca9055238002083ca90c5611b01547e015951f1afa358c8ae914902bd547e015805b011a20fc41e9185025a49ac6b9915d1b4954762ae9507aa1235242588247094a092467c8cdd1b0600ac09f82cf00b6541c6d1918f066e35c41828a2302a64ed43779320aa0f016c167813f00561644046883f107a455409691e30dde245c15895071a21546e1728d9aaa331d4440d551786f65322a8ac02b006233ca8b5d16b0f15544e3a291caaa230b6c1728d66a3b34764064550f805e00ac675550d8e661e2aa44c04d2911542e05392ce97c72f8ca8155098f5e3522a83c34329914e4616e9390aa0b14f4013550380ba1542a80c247048601340d854ff880a06daa7ec771240153ee1658d6492a7194412386930d3a09246c593631a3e18642f9820512a625440135363848e090c349869d03624d8c0d754f9a34a243aa7bc299066d53d602e805b00b236346bb91531a6d53ce17582e31b124dd46b254f1a54e537aa76c05d05be53b2a77c2d329db084c04754eb8b521e3295bc24704924adaa74c3511aed539e25884ab049209143a7875506f604baa72c6190be62f52a6bd4d70525538e39b94b8a9bf537c6a454e18286164451d54df8f5a3552a6ec0a7026a0322a6dc09d028628eaa6cc05d04920914097837719da0b3c3a69320a9af220c22793aea9ab478ca69d1e501195346123824503fe08341008d671a6210d40f954cf8d8a524a68dc04f1a3553360979186a997532c1a483451b09532e34f86990d261a746838347230d53261248245025d531e6be83451a195316123824929894c861248245025e450c1a181312641531615182870df6009a4ccc4d709f5265e1238249132e266401354c3848e09244c18985004d5306a5e856b297f52fc16282db19a152fe6b182cf199d52f6a5e82dd05a2358aa5ecd71058a360a136c1c304d952ee3b0807d1dbd52e61fe82a0a96f031412b54b5915a2302a59c7770d4152c6145828906f152be35c80b10d4152b635493f483db079c0f68026a95717743358618a9131014a4454a98a4a14a42d354a789d21b540f791b2a94b1c0437a87d0a94715e42b8875322c55286354948ea93f13a40ed8278a93b1b540ee827aa9371b540ee91b2a93313a40f58278a92f1aa4a4791510dbd525634d86970c91524e138831590e21b7a188c31509220c42a48c66d2905523e26080bd04ad52363b98584a917175c32b85fca9131cdc15346878d0e16242fd43818da6205a1bec38109520df2a43c19f25955176265945ca8cb1f94a3254858fae205aa41c19f0c315206993837aa8ff13bc40c547d89720e8c27c547b8fae469aa3cc6b5221d51de0708260a8eb1b3433886e4a8e71f3c0c28ff1279a3b32a38c4e5103a51b2a37c75f057951b6261847f0a2951ae03a82baa8d30314189546785e204341ac546583c6112aa31c6cf0dcd51863b4839f211150fea1f8804a8bf12f4148846d07cd51760ce825ea8b71ccc151544989c251228a0c39f22811ef63de85e8a8b31ad448d54578ed24202a2ac7bf1ca5514e3ca91b09237207448d5423821a508aa28d44d06b1513e39982a0a89b21e4450544b81c24532a24c3b32269511e27c849307c951162eb86550c65510e39787d10e0e1e32a20c6cf103550fe41c8932a87b1f64211543b856e488a697c4df1a5d50e626680df04be063c0cd93d90d2202540139213281a052c05a54378d661b92a19c0db286550d617a83b109de0dfaa08c465282150ce0678026a8630ea43b49060a85f1f64464542d907223baa15c4ef222150a60718158a84f1da440154258d6a43d4280804701a6063c013542389b61b240e587d904e6108ca10c8ad10e9507e3ad82bca83b1ad4280541b80ea0dfaa07c4cd281d50662f08170a82f0b248145415856e04741bc486f90de23baa09c8c7126550461d484f8a81f1ad49ec540d81be097c19e83370336501aa05c6cb021a09caa04c337280f1ccc15253e7898a0ebc9f354058bba191a210c2ab0841500e6b785aca80301d401353ff89660f5c9e7c6f9279d4fbe26293eea7fb01ac09753fb87fe1f3a9fcc6d112294f8627693e0a7ef13141da93eea7eb05f412a53f3881e4fc62568338a7df)))) (q (q (ReplayFast.packedGroup 6 0x265c4cec0432989265e4cb8cf90f4633ea4cbc3050f4e35ca4c9c1610eaa53c20b0ca2b094a12c44ce833701963524a6f84ab06f227240b094cb03a252f44af830513264e4444188d3132e4b4ca634997808a530a4c9cd11068a360a4afcd63068a34120b0cd49139212ac2588379132e12944ce83370196090c0b0899312be0c140628d6d134e157c4fe4161819605844c1c24704921494022802682c335244e481430962265c252899d066e032c34f824704861a64349869d049216a44c18027141652f42b28d7f058a05824e4c4ab09620de44cb899d0196352467a8ced19c633ac162813d068a149c12382491392261c01349c9813a28924cbc99d1a9212c42558a2b06f2265c6768ce319d60b142db83451755265e25584b114560de434f8a65094a267419b80cb1a921a4c5f885a9176e16444cb89c9060a305e04e94e09393050c6b18e8b1a0a1d342db80a7068a4b3a4cbc2470492009c4cb8c1713912fc625584b106f2091c1248045256e009c3858bf10f3a532a60bc3050b6e34125f8d4c1130d2ede6b48d0d1afa0c142db834517e128ae25284b1133a0cdc0658d490d3e1a4c6748ba1176e33242d494bd0286090c60b8a0b813a282c51580c51445305ea5e8c16999352f40228c179a8a0c14a614bb7a9be1294258899d066e032c049856b13f92e8625884ab2a2d2a4e3d78cf894cb1294258899d066e537c34f86930a4a1bec38494ea933b0924123918f0d3e1a4c2d480cb1a9233a41248247050e010c013918f1a9a1a4c34e8591131a351c16882cd1aa6352c2b693770c32354468b85f31399260e2938d4e8de30a1c021802682f30b3c3a691ca8197032c0bc89830b821bc24c1c2470492543c8c795148de305e453286f119ea35240a280cb0b0e537ca848ccb0e4e260c3a292f519f5260e02e91cb21ae0b3c16d82e511c233b46758cf1108e4ddc947808b19ca080467346f19a9254245328ccb0196164437894df1a921e9c08a8da48de305e40158d49028a032c2c3950914ca332ca6f84b1048e1294124918f066e024c3d38d731b520b6c02e91cb0dde4ed20bcc0cb0b0e3524a848a651996537c2588247094a0924664859119ae463c19b80932a39032ea6f8d492a12299466580cb022a5472065cd49028a537ca848a6519961c9c0658cf502f20b3c9498cec82f301746a48247049205e4675918f2a2a33cc046883f22aa478c3d386ef19f6472c2db94d919c505e602e94df1a9212c4252828f005e0cdc046883f107a45548f0936f19e61e9c67d80930de233b4996874d2642338a065c1791a92032c16d84a509620a3c19b82470492260c5d089852a0a27f2065c179005635240a2950914ca332ca6f869f0962091c25286990d261a7412480cb066e058402e8a9305ca52fca888d6705124a3c95288e11a62193c6ba88470c5e022c4ce8c1729a2009c68d89fc95270174015814526ae02346b9883d012647844fe86f11a4d032e0bc8d4929be54245328ccb0e4e1a7c12386930492463c2d480cb0492091c8c78287048633fc5d08af7131a15c4013804d0532348c5db817d030a2a4c33c8bd499ff0b3c9498d7e81971a7c3498249048e463c2d48179005635240a2950914ca332c02e8d0b11b2236c47091551096239c42394dd0196023404582cf05ca07fc69c85b51a4214cc2f5817f2a0233fa690cda51a42343267fcdad1a3a35ac67f4d398492091c8c78287048a174c3548c131702272c2b886c5004e194436f82992926242c630848d10d24fd2685c69f0d260924123918f0b5205e46a481452a12299466594df1a160b9434f86930b52537c6a4950914ca332c3938a2b02a6539c3b54d219ad635f2685c05d0492091c8c7802b1a16348494e8d39241a435c99b8d7c9a7316d42db81150d3e12c434c84ab0d261a74124824506f65332690d37700ba2354423808d01160b3c94e81ff048e091468e8201041e34d46c092bb03ea361c31187492a05342e02e8249048e463c0158d971b320b3c6bd8dab107e022c69088cf22b653746858d6b0f4e3672690c1ff0492091c8c78d97048a478c29986ef0bd6540ca8086231a4207d41008d389b57455442591e329ba1bbc68590d71ad616d46ce4d998492091c8c78d97050e090c0468ba115ee263441f802722aa013414c85331a4206145db417980563524a6f950914ca332c393869f048e1a4c1248303060a366441f883d22aa47840bc8d67231e16a40498249048e463c3d38da51b5a36749a694b91b69359e34f86990d261a740b08d6700ba349c94792a51a62243c6ba4d2780ba52fc69341799b3220f48f0883f1a920c14181802b29be54245328ccb05ca4ea46d5935702f235cc04989fd0de2349e6b1932d0e9a4c8468246f18a4a091c12482892a0905e69ab851f22aa0c0c015869f048e090c3498249231e16a40498da523c61bc43908db5291205e46934daba2aa0c14181869f048e090c34982491ada463c2d48da10a3a478c37887211b565224691817995ee02ec0bc53a99a920b940a28a650d3e091c349824900ba35b48c785a9275136666a4830506060514a848a651996539402e805b00b235fc6b68d3d298a4a3c0268d991a460b941068000a9cb35240158145011a0e7c6a44dad9ae636749bb8d269997091c1248cf919960c146d64179a2aa20940bc85329997) (q (ReplayFast.packedGroup 6 0x32c67c801d001a00ac0539201054a0fec1fe8d250f860804987834302262144420808a99c729146648d371b1a3644a7a82e30e82359486b873312a62384065813519de211c006802b011653cc1008d1e9993332417582e91b113326a8d8d90948b33244698d7712a63334065807900f601cc08a8ce31b3229146c682cf1afd366668482cf1a0d29160658073095601e42588379026a16f452294cb29d129160a78a44999335dc4a980cb11a612c42558245254e1d4c3aa874f00fe0dec66449538092254a6bbc8d3253a35da6cbc4b109564c3ca0d92a49aef52fc6bb8d650592334a6c7cd450592351a6bdc07b0c8935665318d549a2b345466e8cd105aa3352531c8d30d3212ac5318d511a75298e34f86931b020c9c024805114c5354639381151a974a7c40d4d31825e0542505c04f1415333e6988ccf19b9350e3f284509a83011c0a84d3b9a76333269ec8d3199934763ad92a09a2b345468e4d3b9a8a0b8c6a94d319a62360c1648d709a630b5c1718d629a3b366c16b8d7a999f33441658cce9a2b0bac1698d8299d3078c11a499d843a028a4a9c73306660a8a469c99d11a64a746a348d391a6352c16682c712a526764698d4b1aa60b8417389539a8a260c6a448d391a608bc4ce8953254a4a748e64c17a2862fc60a3814b0195254e4ce88d312a6027c95b92a6933b026446949539456305c4c18d4491a712c425586930d3a234c5f8895300d601bc038806d06f234d469b8d011a7a0b4416283451a7e34c408a93770a3635042b58d151a86187c2de8d3b0bf231124a9cbf111a6091c12280cb007e4adc4ce8ce91a5607d40f9843912a533a66cb91a31a6234dc16e8d3e933b0ccc4ce4bf19306234c12382451a5601b40fa81f3087210d46a28953182d260e0218d8092a71a6434e85650ada1912469c95300520114021803f0082260c5f883030f0a33a46a28d4d0e4a164468e82971106234c9b74d1d9a2e0f641f093d11ab12fc65f889529307254c4c18bf18d3e0114349803f14c716a43c7498392a6003401f80cb0082010c02286990d26298c5f889830a1e4f9c37482bf1a8a34742b68c169307003401f80cb0082010c02283bf068633a44c18d1d0ac615b46a78d532286019c3a08d030b6e04dca854d1d9a2e3534349869d0c3235442f982051406174456a49838d3e129425788a713052fc637a8953007e01144fe878894c7254c006803f0196011434f8693076a16a44a980410086129425789838f121cbc903495383761a7c3498a6312a624945f8892701464adc6ca89830b52264c3c683b10ed64adc15f8d8e9327091c124899293071a6434e856b0ad2260c2af8647051234726cac24704921c24385802697e3025c4a9892500de298c25884ab1b1e04541c183bb065a01c40378bf119d204dc6814d8f982e351268ec003182f351c1658d5292a7298c6ca895300d601bc0388d97182e15b40dd86990d3a191c9b18d1d058a000a60bc1150e4e01c4037806b253e305a4a9cd9514c606ec34c869d0146032c0a38d991b2e15942b6864726c6347400182c512a6363a6ccd2b7037612c4123869909561a741248289254a0afc013837f0a4e193c0018d4905ba04546a94d9594c636544c182891b3136560378d98982f1a640dd869d0c9e12ac25883791a1236346bb8d931b2a305c1a88dab8c5e311a6cbd4bd1b2d36662b594c11b2f3644a7d8d7694c71ccc6c082a30666032c0378a630ad628aa6c3c7570f39298e19980cb00d601c425584b100de0de409a8a631b0e0454a65809714ca29126c3c0cb00de28aa531c69f0d2616a4065806b00e204d46848cef1b1636342db8a629b030c9ca2d4d1d8d3a1a4c30c86990376191c6c08d7f1afa347431585f3040a2b4a6bad1e5260135b639b93849acf232c1a18d669ad31854a7f4d67825a0ac269cc4b1094a090c12480ef01e6012419c4d27848e0924144807d004d348e392803d23ea4772690c36d0255346e34f82430d26092407980ed0096169a685c72d255933fe1758207000133ee164808c8de3091c12486f094c7164404b8a6299e701e421a82ba91170d443a385bb111533b603b94c899d700340974ce780ea04ba671cd93059e361266bd1b9199743f427d4cc982b204aa532ca65182f16ec2db8da897e3340c6748d4f1aae351c05385b50e8a018c9684bb780fa4bfa549c4ab0d322062532c69f0d321a4c34e91870b6a343a515cd491aa60b446a34a0b848e090c93f49c9939235dc1748d8293930b3c16b8d90937f091450a869f09621a6425586930d3a0dfc5168a25021a34248c394cb0b6a01f468749a78eb24a824cbc2090c564f1209ac0cb1a9233a409a813f1a0601ac666498d807a1c944c6915c93271bec37e8026931b45248f141618e82018c05385b7259d032e6a487af29be058434f869301960a244c185a9131a04546b58d491326050c2588247094a09246d18591132e149c0138043066e35c418294da932f344412382491b4e16dc4e58a63013a009a4c9c98d29be542408a8cf8931b352406581610512260ca6f82470492264c3998043054a4adc013928d21f226346a6859119d1263634f86930b5226341d489be9327352406581611326265c34f86930512260c2d494df0962129419b89a71526305c3d38da4934f091c12480270df61c243c649978606) (ReplayFast.packedGroup 6 0xb6c9da493d99be50e2445c74d12790186030888a8d0f090ca5746838d061a1a6c1c05b29dd35fe16e93b09afb018c9714793801e1e4a6bbc4e313f135ce02e90d69ae313aca324d658bba5242136c6c904d9358e25f93f482bf00d40af4d59807a3bda6a7c03b1f85351e0b593669a8b012c938424180c24d2a0b1c24102c520b6120882c9a0b13046824d3f80ea4e0a69ec03d26dd34de03493b69a6b00ec9a64d2780da4f0a692c4cd27b1347e35c93ec865f01241974d1385a2402a488c04712213446271925e8fe342ec3f487f10fde429a47fc24311fd343e2638262854f1ccc15345f78e6a17da686c5271a4d342602892349a0f138ca4d4d058d5e52da680c6af261a52da67ec6af09f6447ca5b4cf98d5212fc33286df22a252b267bc50104ca02a40cb4cf58d9e491a199c6af066533c6266942499bf037ca2e4cd981c2521a60bc81f01ed2fc636086a90dbd2e868d6826e94cb132c1314a318d92070c13749f9876a145a345c57d0d561a2a4c7c37b06fe02a4a00498789924fc4204459f8d760992199c0bf04ad0a9e0248333054d109e2cc859f0d411096213849308490b0e16191b292bf016c72f48f5a2aa461447a45f7809e17da4a0c03d0e4a4c1a49fc06d02ca08740fc493d9a6649d48074883848e092467c45ef8e5e499a255c5b524190aa6039812e805300a466682a9095601ac5f844ab855212bc04b8cf7048e092425580270a4e17bc4c744ab89560a24a5889871a8e340c1a28d48855333dc2578d55048e090c12482a9019648540768cf50b0e168c1818cdf127e0a240138c17110624f249fc2a90196091483c82a9019633dc6aa8cf5242a168c66f8249048603b41818587095e12c412384ab06f2220c4fc895f127e250401349f9895e355467b82a9019633d490a85870b46092412180ed0606337c5d08a6b0aca1ebc6d1488394ca29ac44142a999ee0aa42578d550d321a74038806f013201ac036864713f204d490a8cf50b462e8400149f9895612c41bc8245144a27e450a8a31038634dc69a83451a012e86124824301da0c0c90a85871aaa33d42578cdf19e229ae3928ba093931c9401e8a6a855333642b182a9095e091c1248cd919ee54246c88da719fa34146c18289004e305c4e48d109a0b33f493c8c171a2133f6037806b1b0649e46884cf7801a00fc0654cf58486092419980ec99e336846be92791a1933960348d12974300f45d04cdf9aca362c01e8d1e99b300a46664a6ba69a0f847e645ef9a9e16dc68142a9805215b466984af055229ac2f74cd18e9a01a4096920e94d71d3c6844a65827a3432441c13d1a09210601e872523b917be66c8cdf1cb23342014c02919ca353a014c5ef0052474c25785271a4e15746788883228604c45358d4d0a4e349c1248247004e0a1c42082430062023441f915526421bbc8f1858701ea0c0c6918d44908321046be48838a4e00a4693888300b6015c68348838956149c0148d2709620de46a48249048e33c401382871b2a17bc8e9855d0ea612bc3ce8a649083090c1248d631082220c6914cf18bde474c6aa855d0a4e00a46938d49095e12c4255805500ee0de4678895314c933c63a992a094cb05143d38243049235cc6d2802f1a460234181883f01ea45549b848419ac635f401794d326dd17be42084af1a923394065813519e201546aa91d30e4e020467a802b011a20f409685ef00ea35fc93592f51b5117be09a84b10956343c0a981151b5229941bf85ee99e327f46728d4923a635542ae81150f4e36a2672c02923a6091c1218d25005600b469e95152a1e33942b3937719ee33c469f81b7080a33f269fd1d31a7a3494015802d19ca54542b38cf72a1e4ddc678861519fb1fe467e4d3d9a4a00bc6a289531aa9349669f8d4923a612bc154805d096212ac122837b1a7a04ac098808d107a04b46924d3d9a7a15240a28a65239534fe6aa811523a534f63a2874d1b0934966ab926b1a8d347e2578d550486092407780ed0b0e0c0c1998d650e4a2e868f1914923b927262db898e9107161c4e4402980523522422c9fb041a21144414029a3a60aa401445bd8b6a544a154c7551a1100a61548d1f001a032c6aa91d30e4e12bc692800d1afe00a46c28ba10e8a341c09c85bc8553347c00680cb1aaa474c39384af055234963b88d249a271d348bd42a9855200a40068ba11a7a343c72c8d129a7b016c09c808d107a04b48f0926b265a36a2692c78901d21e2a68fd1d30ea634269538d54941b1c949de49fb8e4a40424fac9f513f605fc50649f5830a06044fa4cf9850e01240134cefa2aa4e0407a4ce382720232535c05b1a8d272618180f4937f16dc8e549178e9a245a2dec5bd239521060658077026a02042578153137e12ac0658077096201f41bc89a71aa912be6aa8d59148a34f44e4884112a6032c03e8a451a7a21044a980cb1992272403a807909621a64255869d14d60ba46d38d3f1a22338c2578d9706fe36bc3278db1069236aa671c5b71b4d29ae5228d3d139221044a980cb00ea1ccc00682a30606332415283fb00f2015409a8d8d1a12338c68f8cef1a6e029c2de802d0402364c0458771107e212c53580c8908321046c882e31ac9210617482db1ae112be3b88a45095e1a744e4875b1992468c67182e905b6369c6888d3f1ae2017409c873312a6))) (q (ReplayFast.packedGroup 6 0x6749d1945cab731c043b555b78f1e3ec2adac2d51c1156ce17d80d5049956c6a8b95af8e5a1ca420655ad8b6e41da5c9c1c503822e4aad5c7070dfe1f9aad4c66b0bba569e29c9168ab4b1cbc3c555a3916624ca40ad47f102a1b4cad0c75f0fcd565e4039596ab3f0a2c144837aab3b20dc3d8559b8da6206aaccc4072ae20a8aacbc371089156562ee866b0d6e14e430b55938e4e1dacac8c6ff0f15563e0f581e5004d5636ac3807906f1562e26d9010ab13011c024840cab0f0dfc1bc95858eb64a328c6c6b72319560e6ed8dcf05963732ac0c00d025155fe36b91f4aafb003c051538b815e4e2aabdd527007e005c0764cc18cc633029f1c7d927c555e62f286a0aaef12e427e557590ea55ce4318216a74755c49d18406aae3101c39b840aaadf1e3c7ae556d89d211226d2c3cb1b49556e178955a99bb1b2432b8cdcaad74b8c2595569808206c29fad3f50625559e03981f2aacb11dc043821aaac7163c69e556189c6440aaafc6b70b4d557636a81ef0501556e3cb9336aab31f642eb8655039618ca413c827011d555e9fa830ca8370aaca0d4e8d85c240a26dfcdbf1d360b7c74655559bf6379c1708e00aa2354446e98f3f05ae3db2aa9c6630435554636b9118aa331d3ca8c554b875a13faa79d11f09f5505e3ec85d717431b245d053d7a7ae086a7ecc6ad2a953efea93803f29e537a66f48fd9282e384a6f4cde905ae0b8c7df554f8ffe17d4401554d8d5a12ecaa5c17f04a955261658f3eaa8f01ac0378378a70b077ca1d4ac7a70a2f3c23b8ac6aa8b1da484455439c3a40cc1648fe2aa6b13241f495349bd337a41658df8aa8305fca45553f802a00940d8553d89c6145255ec46108ee2af2a9dc2e505d20b3c81c4cdd8bae2e82669ce3105ba37da664ccc919ba334c1738cd4aa73382470e82d11c6154de1e58446a2f701b48bd5535863e12caa99c2c51b9954c636b952fa36601cc881552d8146549c020825eaa573cf473c83511ebd54a61a38fb4aa4f00fc051551d89925472a92c7cb0811548e03681f29a9724b46a5552185561184810551f895a0cdaa74d4e91c11481e3938729240d365635c8d94aa3b0a6c3948408aa371d7c03a82beaa2f1dac496875110293cb692b8f2caa2b17a43505513aa260b7c1698f24aa27373c1638dccaa23544416a82d31bb554467a382eb1b9d543e7cb8f990f3e3e52a85c3cd09654c560359314aa13410470482df1fa1541e1708f24aa0b01b40fc49878536261aa0dc4612835540600881f8a9ff01bc31354fb86fe0de43ad94f580de4a32a79c01701dd53c62769110a22b195c88a54ef837646ca0d5c6b9035553aea37915f057601e432554e99bee0b2c718425182e609421a9c3530932107aa73c3670891539640f8f76a9c30f340b28406a97352e4647510d8dae03dc94591b322061e543eb81bb01f24432a6fc7e51035536e45e84fe84a302dc12854d983ba08d2a69c69f0ef936362648d8d080d33a623d8ce8a9a31e6c8d34333a76a0ccaa66c04b01d9532e2e48cbea99313bc3cd837b298f1d7c75f54c58ed23d6a49ac4f10dae24d2a61c0fd21fd5306254833ea97f46e465f54bd89760ccaa5ccbeb0556313aa5bc227236552c626b9010a95f07842aa864a831b230c27b4189831a00140c454ad834a0f34a1e549188e613faa41c28d26a55196351910ea8b70be4259532583b24c92990c0eb2641514645f84fca87b074ca0c5439848e0f34888536782464d9aa12c81f2515506e74d946b2041500607e84dd1b554fd644b886ca7e3440c05491f4a7db01e415f53e78dae245235ec6bd0d414f663e5840aa78706540d38026a77b1f2c206482b90563d829dbc47308be2f0a9dad11f09f942ee35b90baa76343f427e53a989ae11d46658a30a72343f4138538588e611d454d53838ee20ce29acc58123e924d649a807526b14b1e37a92c6a70312cc17c879ca6e312b425184b1049d2a1656c81cb15094dbe25684a308114d9e0908026a6c706440134c8ba36644740fc4b73957a322c0e18b72a6af0134151486590ca23129a9c3cd004d4d362779358a6971adc29c8d970c2d4cde8dc84dd28a14c8635d82669b6b1f8c6da482b90563d6a97fd15d001a01148b18576a5df0dec95d837ea5c715fc2c08300a5a30bec1c152cf809615e2127d12f049e12ca95ec0491fc14a9603a92a4a57701d494652ad899649fe1328501008e486a938d11f09fd499e7a38f4f0fd23d328e3d1c71c8204dc73c52478282390291ac4b307d20cda90ac3cf0965483e37c86f50fcd481e6c6840ea40312cc89782f90e213f0e2648fc2a3eb46cc88180730251472e87e84f6a35b13241f492eea347012c2a3518f803e07e28c3c887052945ee0358ec0a2bb15e495e856ea28701bc15d435589320d5285dc5390b4d429e0578300a02303fc3658270a01f4a2c6c380f6a0170a6419d4fc386723bde1f484b29d7f1b5c278881a835706ac1334e8b8f361c4272fc3e9067d36d63ee871099ef1ae467b4db188e62eea6d7c2f926a536b633c94829b571b241384da989ae09c26d3c1c104d5369627484b29b4706eca1e4da180923afa68fc4cb1a3d366e0e58d998d9209ba6cbc69b0b4d365626481ab01d6099a6c9c7691f511cee29d873a9b2314e430e4d8d895a0cfa6c5c3ef067d362626585009b0b) (q (ReplayFast.packedGroup 6 0x5a40d85679850e59e2b64c6790aed5b1e2b985250a761c42b62c6a717b148462619210ad8702bc25956c18d52284ab5fc011079a0664acc41ab899606aa9a7c5e1269d5af66e88f5b05ae3cf26d2c2451b4933f62608cfcad770c942d55353a78614026ffcdff26a55a6625d8256acf30a2c19c4ae5a92e2b9251cd67914720e9cb4c4a3994722852b5cd58924355ade3bf80289fef1cd492d485f8bca3fda0e6c85f0399409ead79026ad6b179c9ec56b38e521cb420456b18d4a3282b57d0fd2aed2ca635486a70d4a2ca2b56c6590cbe2e3ab3ed1e9100554ee35386a51399491e260839b1a01409e15196ac9faf59f49234e119fae409c1648e109bff54ec6ff82d105ce37ea6ffd53b1c020b347104dedad5e37fc1628decad5f0b6c1678fc6ad5b566492d840cad575a244cc56a983760c523afc75f24320b0ab53c0bf15c15a9606e8026ad470f2c2758446a69f0f349a756a18e664efa7fbc3cd1fed5a7e26b84fcad3b04f4ae6569b8d521a9c5955699942e0e6cb3c5549aa923ca2900c4c924015a5e35496958d4a2cd2b49c4bb0cb22cda9b1c04726c55a46275881aa7e713249f951a38e62468ab47c4a7093e103ab46c041081d59ceb39847308be2d02b45c1a100a55a2625d84b9160938de24f84069b6f36dc71b4ad38cca2b4a6dbc137027636da71bce37028236f2ae6d5cd1cf10c56362831504dd5a1e06080bd15cd5a1626b93909def36d440d4ad38cb2197c56943f587ea3bda999c3cb26655a0e90791569807300c5299497162d5a0636086deacff2a3c22f8a90aaab59fcb41968105960b8caaa5683acfe0bac16a9554ad0337ac16b8fc0acff59fcb4082c705be5552b40d03905923882b3fcfeb1f920b4c6f7567d828605146db54db895a128c2075247a48e37429a9d353204240a41758df8a6a74d4c70982d51c154d4e16b82d320c1327632c865f19392fbe87d94da973301cc03a953694730e8459d4a35897226821c3ca35070d0d26897935309650d161a483451e950e1e5cc8a39070e2e7a5cccbef174e0e745214a35973228d2b3dc7010dea1f2aa92c287051a5492541c6650cbe2a0a50cc65f17210e4650c8391072a0e9c59e4a199432286c1c78a1487232d741c88b428b3f03842cf55258e1e1bf4a924a978cbe2a5ab3ccb4316a60e7450d566d8cca59b2b3bcccb04e159d626e94ceace72d0c2308b6c87171354abb8b5a870f0e1c1c58a28ace31a9cb37c6a5196559b632f8ac2a9271b1426b9492944f11c422e8a26acd3102c3db93d9aae24f6251ad669146a0e6c5124b9987420e541d38b98acd712e4520518f802e463ab34c389071e288ab33c70d0e061f9a51cc391070e28e2b32c6b91a49598e00c800d036d09ce36481cb04e5447e682911f2aed1f4638686fb0fa127e627284c513f1598619e804d280d597e9d0944f2cbb49042d5565b88fa1462b2cc291073e3f8aaecc7c72bb1595e32e81c32aea28c2849c7cf2c3a424ab2ac47320d12dce92093cd04bd10f621e917e950b2a145b956538e4e44fa926d24d21fd5876b0e8c729acb1ae46b2484580622112b28c07303e92e4eb2084b2824b0494ab34a8597262a12b27c0e50336097ab26c4390909590621f9640abd7134caf5557d80d655f40935581801e5602b25c22323655926007800d024d591eaeb9504ac8b010c0514125803e006409256438da651fab20c16b28431efc1eb442189b6508212cc4bf0d5a09621aac2ab08c20d54210563f8576450c03c8230ac7b395443e562f8d76066cb175321899a4c82b1dc1bb244558e616b9032ac6f01e48ba4b3382fa2ccab1ad3dd289e490468495bfa79a56fab19c2911e4d58c672192411e510f9625b83e481730bcc05c8312ac5f039c13053598d2e4d62429c2f1097a214ab16ccb70f0630b2b15cccb202158a623484feabd71154af55627866e1dc43998788abb312fcaec56259eba3d7c3cf8f5aabb35764af456238042006c09256218fb21954400561f803e0064094445788ae108ab0ec7c71989577e25f817d2bbe358a932c7e524c9586e3e085e507ad581eb0d960718b9586e234845918f15866273913cac2f179c3e15615803e03bab09c0af06790cce25d8332ac2321a4af44b3383022ccaaecc1852bb1583e01f80eeac1b0f4422549398e9a24e2b05c0f706da4d6aa6fc4eb29bd58260c287c707c9581e22f8c52ac0b11a427b555d89d25572acbc4ad2b2d55ceab9886aac0711a427d560189664e2e1b9938aabff03dc94590f31b0d45ae397916aabfb1ccc1ad55fb856e0de2afcc2f5225a0ce4afbc0492beb1cb4152532786ba4c9aaf9c2e320c10d6e02182a486af0d6c24a8356abe31ca43b587010f9957bead3869b237d57aeaf588c8abdb1d5495d55eba96a13daaf4c4bf0d5a061412a55e789a613ea6cdc4db1b35579637a87ccabc70b8c85955e180a23b0aaefc86b114a0f8aa10c1cb0d92108ca10826eabbb1ca43e655db89c20ebc28955d9a28a0f92aebc0110032028aaeac33d0672574e0249006aa9355247b655d18d2e16a2ae7c049008e101aae6c13b1ba13a2e3cc8e8aaa03570ca8080f0ab9712e418955c9801a06c2ae3c40b009a1022ae2c7a120c9570e00b800d01e157062a281ad22d156fe35b85af0d36187aadec0450b554e8e26593a2ab7756640218406a747) (ReplayFast.packedGroup 6 0x131c69749cd8a5246c24e5c0e30b51266e16d82c505ba38024bbd2fd2229005600a8fba92eb3f047e982cf1bd522de81082cb20c11a0e2eb817f0d0622da4b2c47d210d253e8e596d4929340641688fd08e131494295819f2f0d169e08f97608a53169c4f9852913951c0e2c8858f1c9514a629385a70e061c244f986510a5214944a497630b5202dc07189770d521b7c485886904ae13042e2899a9293169cbd58709928627ca381c5a713e6250c2d389f30e0616bcbaf4703af62169ebad85a70e065d744b245a78b4e52a2381c7030a4e19ec33a866f2eb654fc29285a70e122794757858f1d6d1c26012801d03ea25d44e6894f2eca273a381c7090e065544b8386b31292173c4ea45a78e121bec3bf87890d66169c01492ceaf63272c4f957af89ae5bbabd5c7090e065eaa440c3af11015eb62638510af571e74bd4c11f26b55e9eb6a90fd133127b60e189ec928717142e8894292d71aa4352896aa7af3f640bf93d6a36b46d427d5783922a5e0aaa8c2452aa125de36186c512ed5e9635b861eaf4713ac36b91b3251610e428c451588f21452bd0c4e509655e7e356979d8f8e445abcdd5e910de17f2bccc3d72c014cde08693368b5f1c2437d85290a4a1aec07085af1a4a1e2abcbc0e103555e563bf85aeaf2717d47595791872637a2bc7d36d10355e3635d80e104cd5e2ea098804af1313bc89e57878d72187abbcc4c32ef15e163ce8ebeaf071c0c38687e72f0313c4a4d577f8dae1a82a3bc6bb28ed10861e284590fb2108281fc461055640fabbecfdf1f9e0b3c6fa546d898611fca368519094e0ed4acc577b814208eabbcc3cb08f2102abbbc3cb08f2137c22349cd939a05fc4a740158a4a00547c249e593ca05fc4ac4015804a00540d889e50bf23af2b85cde505923d42a89d5132e15169e38486fb0a5214942d385a9065a1e2abbac1bb21dd5dce094935aae9b1a643734e998b6a16dc74c4527ae9a149abadc2432eb5451e1d79146aee32074a3145278a4e14942b750dda11a1ebc86e4e7381fe39cabb7cee51dcd5db63668646aed71e2419d539989c64e62b92c47f2421220627088808e3f1c7cb924241860e0902bb4c4ed29355d9e0a3833a936f27943e389b6aecb070c75357638d66277e4f985c513bd5d862769102aebf17144b3575d8b82259aa54c6b329515d6e35a92ceaeb31b8c350575789da46cabaac3b321f1446637186e122315d4e43588350bf55d462618516ae9f164c7be574d8e061bec3b549cb8b8a172c4e552cf8d9e44625dcc03f259d14de217853695f706040be8afa95e72ee4579817f15195d2e02b813b01195d2602c802f040e0b7c047574780b64bdc8f28594ae8b088ca8254f980b253e2ba1c4c719ed26362c8898c8b2b1c742ca4ee5ae863b943168f90ae8718ac3148ef08beb17d475785f11d7117d62fa85f31f015d0635886e4ae7f5cfc7ad82e11ea55cfe16e82d91ed949f693e9562ae7b22ec36f573b807a4c1ab9cc0511a1a52ea4cec06d13395cde03185b72645165601b8594ae6b175c804948aae67104c311893eae630174016820d011d4dd6aeb81b48f6701349ba46f3850a1ecc20e86f3111e0ad29c4c059040e4e22418c03110615cbe46b854cae5b1014153572ba5b6482ab94c14924355c9e0b2822103f14bce97992a29ad301446b448878056050404645958b2a478a120c74d058a09044438840ae4b0c1c8ee42c3886a0b0ab91c78314cd5c86263825eae3f0fbc729571d8e5a0c9c150571b8a1e0ee2b8cd58305c60b5c7924d4180823502b8bc17f2ae63f62b8ac4d5072e13f4248c49106b1556e086955a9def139c77b55e788be579ab89c6d109c646caae9c0310e3a4c1a9c0c3fd2ba5222e163888aa6db1324888938090ff21fc9b65509aa120b4c1638df6ae2303842d5570f8afe16b297bc02b059e4bda67dc02f19f55c3619292bca4171d34905570b9e523cfc1648dd2ae1300f414b5707a7c21e72b82d3b521e15c0e35986e6ae031a6c3488616adff5bfc6f88e23058e380ab7fd6ff05be0b4c7e556ff9fda0b2481d56fd85ca0b7c7ed56fb8d6e185ab7cc06f057d572600c95c8adef038c1da833aadeb1e0c5d256f38382136c18a461b8d6219a430d4e5f899212b472f56f19ac64a6c51856ef874655dab76c4ed0dae4d6c8d981d326cd5bae22a84f8926323dc4984a0f8b8a283ab01c4b72c055ba636086590dbd5b9e25f8254adcb01d48cf5397857a0aec37a9396adbb0a7c150800d0dea4a32aacc6c92ab136b635c8daca9db00bca76479384861e4ab0bc4bb2db909ce26d8272a87b064ca1e4d77898a35da1eac3d52c2d567e25880290efe129419e43db80720f6a42ac2d710a9396e0398e5aa6fb00f49be498fab3e263aa06c4cd28193a560338e949c7301cc71c51218a3a4482680c4c11a015b6629f934f004d384625d96d89bdb37b470849878e52261ab71c0f5003e06c24b8c6a912e15b862608256adbf0b9c17282d91bdd5b762608c10adb7005c00680f4adb353cc12b485f8322217ab6bc7350a8d59d607e9674adab135c51856d380f248828f5c4d723d55a7600b800d01d95736362886721f604f413851a38b46468a6ded1790c891df6ae6969d028a36f217fc2ff0ef95b462608254ad9f2e941d08a32ad9b129c24f840881e3007c00880f0ad97))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec70888bd016e43ec13880f902a525ce26b84d312e526a632e89a89363198cb8b49698cc253f2400c801282613fa4b1c9550cba27a24a8c4f1225d252e4b1894b12a1258e4b1896913613f7e1488fdeafcb5df44d057e388de3b32bbec78313a12536bbe894d205e0b2470c57e1afbe2642810c9751c160b2481057df8e0a1bf414482870ed6477a4a6c2db058a381a4a5c94d030a252ab8cc789067d25a60be8968aadb0a2400d8023051a07d4ab681f8a8071acca015583ae32560c7a382c91e61258e0bf818112c526a636481c32e850d461a889a8afbb0f047b057db82663792b42d68509fd5f661848f33060a3d72184c30b06123c9abebc9b30f8e2782beacddf0b6a375a22bc3c508ad46866da91a0a1a74d9c9ad50b78ea64be2852d0d3214a1fac85b50d38fda1fcc86957d3ae462902be8c5d10b8a2802be7c37f24aa0de2be6c7112b1e1d3c2b740ef802e0034077510b839611643ec84db2215505e32a94169997332c137543b879650eabe5c6b10a72229c33a869b0c315ed600b800d2f695f261e5847b081502fe35780bf1c215f1e36894f8af8b13541c4911eaf8713b492f57c18386196c18a57bf89da047c13c57bd82ca1402bddc4ed2ebd5ee60dd826aaf6f0e248f757b58da24c9408d827aaf671ca48ab57b18cb61b7abd5c76b2aa95e9e15e9554af37045c00a548b898e1ad49e4948b0a0133de881952f19ed5e1e36094fcaf071f843ed8710a9175c4cb5e8d1090eb522c43a8a30aecb198c23a9716aec71b3c40e84e5102d219610d886509f55d8687d90eeaebf1b4492f801523655d0e26b9575aaea09bab9dc4bb08ea53cea798fd8a8c71ad4a3157298d5a0614bcd4cdd8386337243ac83510e95bb621a914286630c7c19884b297c700bc0a28be2adb3027c04c8026a4d70b3c93554d58062016ca6a56bd8152011c00a56a5a206599e24f8264abf74e84b5085aaa91f0e84938948eab9f122c7a955cd8e4a17ccb9d4ce380ae338a8f2c7251afa4794b9d4d139a2647f4044558f8ee21d64388553b9d0e04ec6f154fd8d4a1b7a88ec4f1223953e635986e8a93f1d6c1b385370579520e99987e6a20b1dcc0568584802b00548825451802a5d0a77bc0151ded50ce00a96eca8230054b6c5353802a4d4a900c01524014f0e00a9482869300541a45363802a4d8a9b8c01527854dae00a958ea64b00549924e8b802a3a2a9b3c01526cd093e00a824ea51300549b84db5802a36d267bc01519ed263e00a898e910700544415255802a53f2678c01519e11bc600a86f083db00540f6516d802a45b20cbc015032d484e00a9432927b005449e4e39802a38e288cc01524251c4600a8710804f00540134e918e86016c16f802f22320acc7488463011d3a4638c8e91107d446602d871905be00bc444888d230a113c14a846f011d3ff61969728839b0164100815d039a35f277ac03129f1215602d885515e5063626a889f03193b0e3d08fa0937f04ec4df4dad809a3bd26bacd752749246630682211231189e313844b057535f60178059011d35060b2821d008223d267dcc650f06300249cc2131271336e020806d02ca07e499481b497831c9c3c54b998eaa53d257dc15f23ca221a579c05b19f52a362c78bc093e705a488e849f0a0118e612286b5265618e48d949cd89ae12ec354825710d25734a2849b788ce5e9a4c4c17f04a5261600a84e705ea0f2c88994390492567cae78027173257ea4bfc4e52b3525c625684a3080d258602893a11ffa3b0a4aec0a71af9256e00a80d12d49256600a80d92511250e7718dd304023ab2422c0151a82009c06681ae8fa31f44548846915191f46237847517691c2657d8af28df7005439994fc8b5f005444180ca8a5700c466d808c8a53004492a4527847610ac1194525ad7a14946ed82cf1e8d149617482d11b9d00564ac897f0e1227cc4a1870913e6211426b91190a4a005435484bb292613ec07c84730a4e14a4b7789848a5314a4a1a89888a4f211438489f32232009635484d70d8a12ec1cb91b6802b005429291190e1227cc42297af12ba00944b89492804b00544ac852901f250d44ad8960802b005437d80250d1a443c38487d1139a207c4db8fba804b149c38489cd0a52207c01245258e1227cc3629119002a149429588c511761b7c35485af1b5a5d7a293c0150ce6149a88cc6510a4d400e23d90029c030e9c27f496b8c5e3e1a2d7c70913e654ec2d7896a93db12dca0849df874255da4e2c4bb2bcd256670080148e131c2400a470d823e527a384c67b0a4d1bee68f80150df61c343e68708908b27344e24813a6d6242a00ac01513bd007616f8844802b149c33786750df61c343e5801d0d9e1ba435a8014804b206440984eb2ccd00762939119004a007412281f512b225fc4f68d2aaebb1b4c322434581f20d12badc62f1ead52a626f94a8ae1711e48cb56fd89c20ebc89e49679e9e3ed41a88e8692b7256c0868966868b0d14a95555181be0cdaa9fc4c11fb152a623c9350a5fb4bf47ed8fed05ca37c297ed2fd1c460b6c83152fdadfa0b6470a52cfa9d20b241719054a2775c2c79d4e8d85d60b846fb48b7a27622dc16c82dd058a40e245bc8b7058e3a327e0ce4d1e6a0c2c7d54eaf817a3942700c5291d7e1b5cbc149e58cb2525a4eac5b71d0927364e689de939f) (ReplayFast.packedGroup 6 0x47f46f181410f4621528fec87d1ec6052c3d18fb506da15a47ce887d1ec61fec7ba92e51f7939663fb8fb890fb21f46f18e591f221ebc2b28fa690fb21f47d3937d1f061c9402d82c5028a47f4a6a8d231f6a161c2c7830301263eba43ece591f221eac43e87a51f5e0d0c4d38fb4a6fb49e472c91618aba3e4243ec05b058a257c096887c9cb339648b08de29cb300bc93c874d00d20b1472c81451f6a2bcc3a7883f107a4614096871f05623ebc1a192a090fb00bc38c883d10fa02341d291dca2c3458493cc7af1f4d458616292791d0e5bc4727803f22c2051c43e88cb26fa5b12b78c2c5131a5b162b58f829a831d340348d41111223641599733241547f60a28af323fa49aab3cc7fb1f39599e3fd8f74ac772bec00e8e4f2c475af475d55eb80e601dc77255db841e082475d96bd1de1576613d82790d1a599a979c03125e5001e018815b000e23d441f808eab2f18348d153ab80624eaaaadc011001a07e2aa8c2472426567aa95c6c30d822f72a92c4bb236d54062778816a9e711a48da52658da64992a78c4bb117a22fc87d886921de081412a54ef89d6565aa06ccdf2819447636b911ca82f136ca0b49b7896e26da4c4c6ad131153660c2979ea9870914a78538985d64e229f1c38d2ab54bde02d92f6a4cb078c932526b80b649aa4cec04113394ef626295daa723137cb8553538e4a5c22917c729245d4a262549288a20b1674882435b8e5a0d6a6d7c7851b5d443626c910c991754bc645435589b20d5240ac4ef10294b9e8c79500a447132c9a94d85896e57aa506c46327c500d601a8d84930f0b7c50647c38e4e261a1e9c3d30f85277e26b89de8cff21349118b4f0d4a2f94b6286a915fa19fc36c80e1289633640d58bd1153a2ef426b84b708ce332c4db81c117d22f14928c81f2379488e3548afd0d4a2f944c896c50ba228cca3b859f0352127c8ecd2832f364d6a8dad1b50dbd26e61e881d524452696145828d2f41262e2669550883b47647db841d0a0e5f8220ed1d905123d2c24f801b004613c427588091f6a262c4de841b083a3dc477681f3043e140435a881e9317476427584ef103e0a247a584d1134a26e4155898aa3b35f84385870506d61e7273bc03523b24772128c25104650d161a2952b1d0a0d1c73b52478e4a5352891c67b0dd5368e16282dd20a925d64ba82c505b637ea681c455078a0f924f0c4bb09ae1b1427e81372721258e098962305160a3436280fd2986340c73c8e89096a258c25949d189765c124d9c4b9298525ce33894d892c7141c40f4951844e12224a5c4bb0d5e0952436c70b0dfa43dc3c4461b93de1346009802312c6134430d8669036221b44a586692fae1bf438787cb1d7121b626889630c3619a4436845312e625b2436c6fd0026008c387828703624ef230dcda309a2258c4b6828d050e255443684750c3626cc203817309760a2414684fb117a22fc87d886904aa19fc4ed895112f646ec8dc8ccb137a58ec4d649b392da258c2688da312aa11d430d84c913a2268230dc9550dfa004c011870f0f9a06bc4d9861b02fa5f5c76649d1894a13444aa847512c621b4366896d19fa53cc4e889e10d661774bf786a092e725cc4aa4da389a225544b186cd2e82114c4b1896d12e721b4a7989e090db135c269897b2fd626f2268c96324a2278437e870f0f96258c436896d224611ec26884530ce21b3425d86ad09f622fc434825502e6368ca1b924689a31344a4d8972a247114c92889e1097626ccaf495d910d2124c89152518ce24942436c96310da19c437e870f0f9a1c143b5892e90db25b4a9284c912c619c44d0886d23971acc9124da3851a0a1c9734d918d265d324b1c9e912da472c6d189631b22278432a94ee9b231b3c33b943692c7368c8e586fd0e1e1f344f4896d0026008c0d7896329de19d46c854ef93665f5c4f085d72e51368e8e589b312da27443578da31ac65df44aa4da392da27a48e589b32de225ecb3c849f08d21b3c433886b1152218c6d1895512c605f4a7782169b4726cc23493f9137a4a0c26983c51b455bc64e886af08d212ec26b96f112aa5df443488bf13315df6af489e12e331ac4b5bc677244959e64e8846912a225ec26b8421137a13ac897967919fa2682b3cc4bb2e3221a445f84f7070a5adcb3c51cb93d225b4bbe84c912a225ec26b86c923965c6443390fb2daa366c1378955137a06ecbf6571993a21abc25d870b0dfa0a2c1438257016e5c628e5d77d099225444bd84d713d225b425d828b050e5fd4071833f066e1dfc1c28991095e4ccc4de8d9b08b6472abfad77d099225444bd84d713d225b425d828b0036008c4a283ad2fea25540fa96d5038643ec69588bd266613dc22e89bcafeb25444bd89e90d92135ca92845308f65fd4665577d92da268443697f912aa11d44b689a1074613fc45f88692a9a278444bc6cf0fa921b61d184bb13a23414062911f10da125444b977d06255fe636797f78cf650dabfac1cb1379491e4d08991248e2742bf9c6d12365549614682872a495fc63599216afdf004c01185392b4e5c0420181aeafdb0a24146828708f654dc24f9525880e0694a9257d98cde1baa71fc6cf2e810c26bec8e4b061238fc1838e4092a309144a854178396505aa79c4bb29e55fae2748289051a07bc6a157e98cbe53f2bf3c6c50d52)) (q (ReplayFast.packedGroup 6 0x1c8c01794ed07be0b7c9cd4089830e02247a783db0ec60204099857702f218349c78f38830f02247a783db1f220204099853b02f23ce42d887b300ea01e47ba8e872a763bc4b9b88d719fd05e60448f4f07b63e443a082e3005e26fc743807510b24752044c1870a76022409981790f663ce20bcc18702f220f4096895f068620fc8c2808905ae020443e802f120221547b183030f523ef47d7850f0b4605441de418785ae04cc2fb8fb90fea3e74306855b271e3e440c38f3882f302040bc8f3915e62154a9d4179811205e4099408985ae04cc7ba80891d223d8c79c851b07ba393c19294891cb1146e099883d025a4d943fb8ef11f7205942fb948921ee35a21eec05b110d02267ba813307ba393c28d802b07b63e4402e8d7f1e7216c403a80791d0e3bc4103808887bb04cc30a83dd07b701f41ed46159eea146e7a78e911e724e1c72c43dd8a360f747ce45b190b23d8c0998d5d0e721ecc7ba87a31f6a1eac7d792550fee3ee42fb94890f761ee4213881106610f76099959707b9146e04087630ca215da1edc73f0ab63e7409983db0c2a34721edc55b1f3a34743b08133009e357439a85f70f523ebc92a918b0b324724369916285071fd47ce41878e8600bc1ed41798e721eca099c2831f2204cc7ba818702f23e9c75d85691bc60bac02e9731107a478499187f70b6a3ee47de8fb50ab247f2141c55b030d04ce6898f6302f23e9c09987410a363e42099c1871a263d8c75d8d5d05063d3c2b48de30b6200b479c80510e724c4ca5d82c11b420a8c7c8807500f2393c18b8e871de2527c099820124d916c60c382831e9e344c7b185691bc605e47d3885902f23e9c1718ebb007201d403e8e87137e3e42208c303052f49a47d7428385063ce414b8de302f23e9c1658ebb0072061c2ad8f9107b721544df8e86852f15a40c342839a263d8c02887390546357415291ad1b023ebc0bc8fa71f7a1e7c4068fb4830f05e47d38f9d08223dd414b81791f4e344c7b182831f2210447ba851b1f3a061c6f18ebb005a356c6af871905c623747a7805b0b620f6c41f883d037646140968233052a0acc1ec8413090a143c7de48dd82f23e9c6898f6305063e4403e8859a2721cfe3d18fb48a371d0c39f8f4f1f6a01f489c441182f259e47d342839f3a05e47d3966702f23e9c75d8f9d030e378c6898f6305060a5e79c80511ada3472141c45300ba1d042a4820f005a356c6af871905c6023c41f883d1f7a46148f0850f052a540c69983d91dca0f6c7a784350905061e7ce8d131ec605e47d38ebb008a146c79c87190abe3e443a087fb1eea3ef49bd850f11b223744708859230a104444781871de2088c98284891e9e104c1659290830f00e4141815d00ce081431592f11d2a104c0528489090602841ec8297030e0c0c05d824b01da393a9bdc1791f4e1d040228d131ec634cc7788ea902965cdc743451b82f2146c7d351a5825209d4b61451b9f3a599c28d8d1d8fea3ee2689c17924f1140e1bb8d1c87bb1eac7d7408985d235746898f4f011252ec7c8408985d2022441e91e12e6d05e68b085031d0e018c8d28f631d7604f42db85491aba15ac2b38de31f3a00b40bc820f1e9e022c41f883d230a478486b854d0dde3b9403c928f26f63dd479c82d907b946962b391a4a4db49b47da51a5a34a4ace2b58de2a34b3e742818ebb005a083c8d292ab9d0e0204a9d9161250f015c045883d23c24cb49368f4f250e3ed28d2cebb1f3a083c01685031d0e015c04092ab1de201ec03c8f911e9e54ec8d2932ca5573aec7ce820f005a140c0dd80811f3a39542ae807e9cab3a1c02b808100fa3e447728a05aa7616dcb97808a922302047ce8e872e1a393c099855d0c963b940a88a048a073aec488800d00e601ac03b80751de2378c7c88f4f040200b4aed8f391caa3d8c7f095f50ace3e74af5850311ae482a72ac02d059e4df2488d2ab1aba244479c855d1f224dec7a780511d7615ac6f1802d041e39547b18d812e1a3f84afa8faf1c9e0c0c19183170a0620fc41e884b23c2482c77281412566164c7da80c906da029409782750691140e02d8d5d1b06022c7ba81310a0539564888f390ad6378c6ae937b1e9e0b3c75d820f005a016c4cb93c51de2188c047883d025a49ac7da82cf00b6023c41e812d2522104c69b834325da09dc13a81d1070a01440968d3706863f84afa84c92d8a39549f89612ad8b13240ac8117063a0d2294ad2951f71244675d89111e9e3aec95c8f63007215ac2ae8de31f220b6c0a285bd1ad63ed2488d16100720a4e43e8f630ad6378c16489110262052457985bd1c9e20fc7da918506da07441498faeabb715ac6f182c9005e01cc03b8ef11f224df64cb92ab8ace3e72488c87d1ec621547d3856b1bc60b2402d855d1f222444311920b11c2223c4238d37110e0d0c9558e4e922321f47b188551f4e15ac6f182c9005e15747c885671f3a265c778937d1d76059402d8d5d2d8a20f4443808f1c9e07fcaed8911244207e4274912ead8b21547d3856b1bc60b24017855d1f22159c7ce89971de204b48f08e551cb634dc90680a903fe0d0c2da8e4f1f6a535c0e88faea6fb21547d3856b1bc60b247ce805b0e564c0441e91e1241a16d46a2c92d1f69215643e8f6310aa393c05481491a8a47f63d48fae90ab03e443e8d5b1abe) (q (ReplayFast.packedGroup 6 0x20fc8aa8d352529031e0448de3000e3aec10682011eea4a3c778408980563e0c0038ebb007635747f2806f1e72467c1a180891c9e04447438137018e3d8c4818fb50aca25747c840c79d0e393c0158f830b220c14a6e915b119e057a044c02b1f0635747f28f390e4a01bc8cf875529ea139c20980071d7600fc04492b91ad60dbc0a3898f0aca028c7c8856d03aa3e747788067018d02267438089039e15947c841cf9de2017c0158f831aba3f9479c87250eaa53d420980071d76152406381798ada3e72063cee5224102260158f831aba3f9479c872500de001c75d928f1eea15947c880c7044a3e746a780891fa9031e0158f83124e15b47b18f9d05b23f52044c8cb05b247847b192df12063ed2003c755051200ac6ae80070c4602246f1856d00de53d402085651f3a467c2738ee502ca08744ce8d270876009c71c910305f61a543468697096602d412d8845257e4712044c02b1f0635740408031018e3bc402c80891e724ddc6d693871eea01d47dc82072a761c84045883f22aa478c099c58f0b223ebc4a98e4e8113031c77880810eaa35740998f7502f20b6c7b192b901120af421784291f7a5c6c97492e482f3001c0638ef100b200ac7c180310c4605e474392b91ad63d8c7da81450b7a48cc7c8417980563e0c01887550276023441f91552ac64a9c7d7413380563e0c3928031040e0b7c01a974923ca3ee441f85eb22aa4614ab1841123b9031e00386230eaa01e406391631f21031e6ae80791b5a3ce49478f750eaa4fb40bc816500563e0c01880810512152402e8afb2c76393ca9d8047011a15c441f822111e900d6ba482df10fd001e0158f83000e4ddc79c80352dca467c5db8e8700aa031c7c8403580563e0c00393771e7200f49478ef1006a378c2b68f9d0aca3e4403381111d0e16dc2a688d922aa193494a4111a57235ac7b187a71f6900d60158f83000e4ddc79c8725007a4a3c77887551aba01640888e8725724aec1b78f630a6e0b6c01a8145011a348c727883f060602a4023825b19dd04460158f83251e3bc402c80810e4a00f407c813b01123d8c0ab82db19c6348c41f8303060e45547d791e3145a161c2dd80931f6902261b38fb50f420222003c1111bc63dd4144802b1f0635740998f910ac201f496c8bb71f3a36b4209817904263ce414192b91ec626340a28e4f26fe5af4023883d1de208e442e8059000e073a141c02b1f064eec7dc87251bc6084c743953b00ae4dfc69192f3107e0c0c2f591552ac60a5a099c02b1f0604446f180311eea1d5402e81332dca4fb47438ef1040e2812099c1111bc601747ba8d5d02f204cc03a92b91ad636b47b18fb51e721d145f141339eea04446f1813302f3357416f82e51e723d8c0268fe12bea0d8c1f7911082673a1c6f1805d00563e0c018953b0b6e5cbc0464111851201bc020919f068604440b2899d0aca009c09881191f22029474380630b6e4b342a6411180de467c3aa94f509ce35747f28f3900823dd4144802b1f063bc422583d1004e15947c8806702223a1c95c80a91ec6393c16c898c822300ac7c180c78b6e153446c91552ac6022694e8fae805702247d3802b256502260448f910056378c09980c71e7205e446d88510f5e3d8c1498e8700c616dc1ed806d043a267449381311c9e029c08882691a4e45cc311841305063d3c165972a87b70f6c1418f4e87b702240158de30ad23e747728ef102f2238444780c71e723e4409982cb26ca5cac3fa8f7508263ee411483ff090d0a0e0158de30f5e0a0c7b14293818e3ce40158de30f5e3d8c42a8f4f0507240c39f41798056378c2b48f9d01123e443a081331a665cdc7788e87133a052c8ea40c78266031c9c38fb8818f00ac6f1856905050226015855f1bc500ae0448fa722c204cc0448fa702f23ce49bb8f751aba013c1498ef1263a3d3c169805b050a05942b38f9d04260a1c0b98d5b1abe147c1ed8e8700e65af400a8e4f014a02c401593af104e24e49e2883f107a188c312884b025a4a442098417082a07f441682770c264e3c2c38141018e032426082f109390f6e0bc8f3901123e9c6ae8133009e0a4c778931d1e9e1d342b38f9d26ee3dd4169821307b63d8cb868e4f005626fa1edc91702724ecc4464293826602247d385671f3a05e479c93771eea084c0408d5d037608e41498f910c963b9449b8f4f1b5a01d44888a9905ca3d8a149c0890aba3e9a0c3c7f91f7105e60448fa722c200bc0448fa70ace3e74040817905b60b2416f8f631e9e3dd495c928f1d0e3bc4a9d82091caa4a1a0bcc0891f4e159c7ce805d0a9200bc0c38f4f02f23bc47728209011e20fc41e918523c234cc2a687451f6a0a4c2db8e8685274ae41bb8f6303a21c7c7d74179830e3d3c144813301123e9c2b38f9d00ba05e42c3802f0102013c0b2928f00f23dd4013821329da029441f883d1096461442782931d0e54ec2db89bf250e044c3778f63071a4772149c28925725af47b18e4f1b764de20c3c02f01123e9c2b381871f3905e601780891f4e159c7ce855d1f2205e47a782c9030f265c3a68ef1137e3a1c039829282f304cc0448fa70ace3e74027855d1f2217dc7dc81791eea1cac2a385eb005e4a3c778864b1dca08240c382db1ec64ae472a92aa830f082402e8d7d17ae20f442191e111f615342df866682f3) (ReplayFast.packedGroup 6 0x49600387691f4d04460038fa700563e0c18183271e720b8c420410780b601647a791531de1031e0038fa706860d9c4af8f4e81273d8c044c00724f100760158f83007a001c7d382cb0e2e23648aa918523b6250448082950b0e17ac181878307b21f1c7d794431f71001e0038f4f01123ce443e8f63003a378c0638ebb0082024c11489251d0e00ac7c185651f224cb42db88d924fa45547d78d3d02be161c727814d2489024e0638ebb01123ce400e8de3000e3d3c0158f831eea0b1c0498f9d0aca3e444458d411de1031e0038f4f01123ce400e8de300563e0c0638f75058e3f540bc40c7800e3d3c0448f3910fa3d8c00e8de300563e0c0498f9d2b9a232c8f085651f224cb4905920d1d0e188c77285b500d6052c1118fb51d52575cb2381f506da003c218827723e9024e00e856d1bc5022600e8de302f2024c75d93770111024e9af874f1f6a00746f185651f22001c7a7802b1f0616d490688d922aa04cc72b40899eea4e1c0c3401d800e3d3c0158f830112024c00e8ebb018e4e5479c40c780b61c941648d74803b024c044801d1eea001c7a793771e724b5406381151f5d031e43e8f63059200ac7c187250ca2016c0188d5d1f7217c494c93ab1ab2232c46a81ff04120c0c185812d108e20cc7788e4f15e60a540b2804702620f640d781b50776096c12e834306d60d8430b82ad0966177c2098e528127022400e8f75000e3d3c02d802b1f06024c7d7871d024a3d8c083811126ee1bf43948f391f720b242f89299275635644658209061604b47788e4f2d7a031a092c089003a3dd40038f4f00b600ac7c182cf10fa35d479c93771d7504467da80931f5e1dbc0158f830e3a001c7a78747011200747ba805b00620a1428e8d5b1abe041c9bb8f39059204447dc85f125324eac6ac88cb11aa0824096882310660ac415987b5052a0d3c42988ab08ad044600e8f75020e56e41ff95dc820f001c7a7808900563e0c0498faf0e3a3aec9d2805b1aea0b2479c970d1c9e00c410788d5108e050404540938112194400e8f75000e3d3c02d802b1f0600c404982c9059e3ce47b1937712a65c741938ebb1c9e0f641fe85f3041e3ee430e8d3511a2235442d88470312022c05e813125022a8a049cfb5011200747ba80071e9e016c0158f8301263ce49bb8ebb1aea4c04390883d1f7204b41fe926b2e3a3d8a049cfb50112001c7a7805b00563e0c3928d751d7621f47b1874700622bec9988e4f1d0e0cb40a480931ace0eea044c0071e9e016c0158f8300623e740448f3910fa0b247b18afb1c9e041c7da93311d0e05242b08f910b6a339493e83431d8a3eba083cf9d000e3d3c0448f39059200ac7c1874f022a24b47d786f72ac615844658cd11f2102260448ef1003a3dd47ce80071e9e016c0158f8300624ddc2b08ebb1f2208040888f63059e023c41f883d22aa04b469a926b1f723ed49c081151c9e5d1c7d740899f3a001c7a785611f2202240838f390e5a04447b1926b1a89044600e8f7526ee3aec39680071e9e00ac7c1892d1f6a16d490688d90f4245543b58faf1f7a34d4380850f0b4a3ee2083c0071e9e15847c8874d003a3dd4113805b00563e0c018887d0e4a0b247b192910826121c57d89bf07b2393c743829501520524039963c81133e742b08f91000e3d3c0158f83111222348aa844f11be48340448f391a7a170c5794089911a113c4449155000e3d3c7ce85611f221d340dd801d1eea016c0158f831ab6357c9bb8ebb1a6a14d47dc871d2702538c7d78e4f064e4bdc7b1401d800e3d3c02d802b1f0600c46ad8d5f05a6007479c8089111222348aa844f11be360c0478f9d03fe08341038ebb1de205942b0860f1f223ee4905920d0e421b1c8f192a30afa1aac2f689768113001c7a782d300b600ac7c180310112232c46a91e1108e360c047808d1f3a07fc1038131024a3bc42b08f912416188c72d4089803a3ce40038f4f05a6016c0158f83006202247c885611f3a4a647dc81110dde1c741588faf068607440838fb5080a49ac75d8f631cae5c342c88e4e822300ac7c191e31a9e163c2c88ebb1f5e5cb47274089803a3ce40038f4f05a6016c0158f83006235744838d3725223bc41a18413011223844238d832e62023c0468f9d1d7607fc098804d02ca183c7dc8721254617ac0da83ef08020444092c0812a75044603991a5024902260038f4f05a64a4420a84131a6e0d0c4838ef1003a3ce4905920d0c4602247d781d112ce3afc97640898d8e016c0158f8300620a146ad8d5f0e3a574c8f185d70d5615f404488b9107e453c6c18632820f0d0c0038f4f2e3a0744a948f62811315f43638ef1050e00ac7c1851d1ab6357c2eb852f0d5622e48a786331a9e3aec088804d104a029408380151d0d00760038f4f05a6016c0158f83003a3aec044883f22aa46144208303012504462ec81630d15031e7a78fb512ce4d12049c02b1f0634f42c380071e9e21f47b1805b00622becab18e4f1f5e011c0498ffd1f6a4cc47434089800e3d3c02d802b1f06007475d82d308a600c40408d832e92023c0468f9d1de207fc0b285611f2254ecb1d80132ada23d431188d92415001e0448111018e3dd46f180071d7600ac7c1898724f63ce2088cde3028a54ec95c8f62818f02246f1928f1de201640158f83018e001c75d803b0116)))) (q (q (ReplayFast.packedGroup 6 0x3942ef4523a01217ea28fc6b5099a43d4069850101ca147627885d886670eb41994497892e25f443686cf0faa169c94281bb10f6210c328867b10da18d428e940f0a46147c4ee89af13d6255c4d184d50d8e11d4a3e863111ee231228ec51d12dd21ee36787d50cde5e0431a849713c621ec4ab86630a3b278c28e8956892312448f7487f8d6a133487a86250a0121ee4be932b12dd21b624b897d128e21b42e797f113a521b632886750cf621b443d895690fb1f1cb94487b8c6a278c28ec51d0a461ab40bf97532a9921b64a3867b0cea194431a849712fa25bc35a928513c6255c0dd8475075a13fc4608863042e05cc0c08d89136921761e5847b1ae121661ca91ee8c6b270c31a891b0d6a25ba42ac86f1fb118d6bb187d7103a1b3c24b851d0a46147c4be971312361f5437581bb0d46278c328866f0cf627ac4ab863502fe23cc47485fa8dcf19d43734851918e5eba425c6cb01fe0eb4b4248458d6a1b92420c0a10465125e4ee86cf092e2102421c9dd10831b9435985c113a514860508236892f19ec4ab866f108627ac32886c9108223e443d96d5092e1a8c48d89c2892f1b2442088f910f608fc29084971461210e33788430d961b244ec484391e619444f588418a46147c0e186308c03130c90445ff8bfe1a043004831900e0e0a416c31d07e90a061ef8280904f532c53a4825875213fa408d0b31c620b4c82a45218a42148c45a47bb88be118c22c8ab0850b146c9b480b484ef09dc14247b5831e146a3b7c0472c2a06c23a3c6d10e8710448d942b1807a0ac239fd3b504ad1c7e12189f30d411c661bd814b07051c4631686291e191c3e17d80b48e171334132470585ea0e0a381c4a722651bf67868f150c523c3a377c2270872121a345c1472a4d193639787730615004e00995508c7f004c8ec462580265af230dc0132f69185e00991a08c2b004cb6c46138026563a307c0132f0517b600997cc8bbf004cbdd45d980265d7a2dec01321a516c60098cf68a6b004ca45452f8026261228dc01312b1141e009895a802b004c00a44d18026514224ec0131ded115e0099432889f004ca0844298026488a20ec0132d8d105e0099362882b004c9b8441180264daa200c01326490fce0098e8a87bf004c9b343dd802636d20f6c01303d90f6e009916c832f004c0cb43bd8026484a1b1c01312790d460098cf0869f004c71c430b80261c42013c013004d0c1619882a2856325043928fcc852f019494b42958d1a46ca009c99100265f7a146c2db1c110a261678df6850f0b3416c8de6839f207c84741898d6a51d20bcc14b26b504de1648f448037132c2cf401380361c2c38286fd00260ecc1da879d026e073c4c881790f161e840c441cf826e1c2c382801b00260ecc3ce83b50dfa052c3c58287039e2642143c28921ca3a9482b85bb06a1073e00d8013076a1bf4385878b029a5f942d581370ad6073a09bc70b0036004c1da86fd0a1e143428381370f162644143814d051a44ba143c6fd0e0a0a2414397aa851b1a7c25785ad2fc904ce3b4904f1c560b2480a40139382004c4aa813300360e1414a84d1281e28d44bd84d709fa22f487d89db0d96135c144828d237246ecb6a826f135a26f44f481bb09de350a149d1bb21fa43aa099c29300361c2c38286fd050e276c4f7861b2e0e4f84099935b135a1e2c4d081490f2e3f02149c01b0e161c1436c97a90525004e009829593de17144ed40138d9e006c38586fd0e1e1344a3c8133052a1f343c597d700265f947d6401381c2500c0099476852b1ad4b5b42938f3a305a099c86d02650a2e7f78e25059240f2142c7031c890a0e0538e7682670a2c14380df0265008e1f9825e8027004c01187d50cf606d213bc7032e9d0976a8490411fe60b2471341cf85120a1c79d8fa905963d420c4c289050e415c80e82c91c65061e8269013059238a20bcc289050e416480f82c91c69058e96794e91fa20b5c80c41378d2644ba010c4c92665006e4a281371382006c2e8861a803704dc00d84ef048644bc26683c0803704dc4a28385003600840b1977313de26b44e0896312f5058e09b83bd135a270414684d121ea090c194841d0f2e276a09bc945026e17444f74137826e251440e8d6102c613144d2416392da004c01089a101da3aba09bc4c704862692099c4cd067d049674497db1ca1044634984b2820f4e84026861c818f3d946f282cf1ea1024e96c8dbc811f19bc927408985324f0a02cc7eb000d00ae0ae805f1041007602f80a72669001e0158f83000e3e9c00e8de3006202247b18059107e45548ed883125a6161c7d78e4f065a1e3a02cc007005600742bc85731f06378c01881252e963a1c03b808f00b63d3c3b08058811f001c015801d0ae615e46f180931eea3e0c7d393891de218fc01881252e963a1c047888703fe0834727956d2c45024e00e8de3000e00ac2b980891ec6041c7d387a30f523ed47d78fbd0a1e024c41f883d230a04b408880c70771024e003802b003a15cc0448f631f06378c0188125011a221ca9d8e4f00ee398a02cc05922c618fc778401d8126001c7d391fd13063ce40998fb512063d3c00e80071f4e00ac7c18125026e3ee43fa89c91f3a3aec2b18f912e6e3504743814b250a348209bc77100563e0c092872f227e1e24181858714d504ce00387a31f4d) (q (ReplayFast.packedGroup 6 0x440c2548d332d490bfe2c182fe827f04fc6e951339eda1e8c7b84d398da6537c3f28d38a25f19ac9315121900e4bba867c7f1219d145626f8514a2372edc98784350c9543f61718fe2a1d701142a346199eb23d141678dd88bc7178c30c80a2a09b41343ce505585d20b3c82a50d385d20b6c80c50c18a7a15ca82cce8d1c61415e88c8336a09b0be49c1504189be466a1c0cd87070134e61bb844c826b00a409a877f1a712d1e5b587c7172104060808b46a03f59a4a544a978cca2a5a80ec68d24e540266ff8bb70aed40062568171223139569508e549ffb1b4ca6f4fe58aee15c4395892c9fab1cac94f4fd189c6341ca5384870a213f3623f95f69f830bdc05a4619808a010430c4e559caa1e722f1c06d00e250121e9c5e307a53ef690c86469f73155403f4fb5867a3d3c3c443d38fbe0f4a0f9d25701de07ca7c8c0fd1f210b467ca8f4505a23d620f9d61503e53e9e819908905963f8a7ced5491f3a0b54a834f9d9e620b1c7a349c3808a5b5a408c8111386389c16b90409e2b0ebc17a84c52812451a0fdc1fb1b86374c1088dd88a8315047ba458d8dea163234ec69d1e2917e6bc98f9b0bf23de27c8c0ff18913e0e12391809eeb4f5419d4f638d4e2b2a7a7c33d0e660cda79cd19b0f093c56b0d84b29873174453042818daa07741404b5d96ba30e45bc4b5d81fe04045ae4f0f8ade01142bb4d978d1e365a73bce7725153c360d295a89def174471a4ef18332569a757c8071d5d357e3e48d5e8d0b1a14bf44c3189a613546184ec583da4a1275dc65f16593abe6d7860e9d5317142e88a6e9d4b21a448597e89d2b197c8da4e9190422122745c6a916493a1e35486a5164130e607e8c389cef19049424e638a7e15d2527c2472af12846022804f0465280e02781b693eb27d45088a0302fa293a72dc6c50d86287a72cc5770ae2395e39585469cab0be419e409185ea0242727c4d72c0538e637a85469c6b29bc2df8a669c671224b664e09903e3e7a6fbc33d0676013488c4de78dea1be437b83d723a1378e3bb8c5181621612557caaf0f771eec6284d5b8b9a356a6decd8710312abe3dd8aae83e307c40f480269b771b6440f91bd090a3dda6dac6c517012abe23a8469155d36b66b58d7c98a32ae42378c509b1748e462f4d1d88c62efa52ccd1d14b1360e34790009aff12b46c54d7d879611423c2c7870f0a0c2a6bac6a514e135c6af085749387270c4084d698ace16aa140c4ed0501359ea598dae9abf150cb7d4d338d2202d2579c1e11a65034e0698af29abb0784323807104652b36332865f1599356e32f8ca89ab312a4a9791189a9f171c2e68c909a8b19cca574d43a83e51bc4bf4d418b8a287a69acd512bf134ce0eb80269a4344642594d1d8b7e296a689c33706761c9c9e9428d851a3f4267fc46105561da44e64cf7803200340da4cc180824dd256ccad319822b62678c47519df49c4aa64ce58a7219d42b84ce38f8e20124c6c4751319334607f968492bb2b4c4ae4c238cbe308a39fc4bb0e7d2f8e35286a719610ca61e8832897af0f442284af381ca009a559c181042d2a8e3cb923687cb1f1c0c083e48887110c3df95a0946b278422b4a058df24cba4f9c3af05ea13148a383370e661eccaf0861c93e303bc83c49efa7a257524f5c6772e8127a622f91ec93c714f42d549e1899a593a4eed62f08ad276e480914c92f71b144bd49d9875e5c924e9c76908da20124e6cf3f27be3db24e4d29b2941270e17595b4937f544c4df951093830c5c19184b2937f1cb46a549bd8e021c1cbc249b583360394b9049afaa7e330a4d6ca730b9232f24d2c1f925ce059490245df82e2009a24bc6b50bbd00ae24b802a803b125c00e46f3892e1bca414c4971051002e24b800a9043125c41048fd892e23f2411c497104520be24b882e934714fc30e49a1899a258a4cbc4e1098a0bd495a908693230824779498f8ade1d748ae498d9566119454c49858f9e3e6a4bed215290525ee3618b8a828727340a189e092ef143c794496f95a619f47ac496d8cca5bca4b3c76928be11b4a1f49638d6a4f24280804712bf13a43a380a924bd257633e8f9e92b7122c226438f89ae0e24b5791b886a722a488384d3071e0aac1a949578eba255a4acc7e52951125e4ee85c5092d148633c852092af458c83e895580ee3b024a3c8ab2205251625d81cb0d92332a4a0c4eb0fba206a49ec6cb021a0e5cb4249398f2e1374a334937815a009a46dc4e30daa236c9cc49278c5a430248bd11b1a0524462ee85392b4e15c40d181930aaa009c2838581237d241e25b95e692030354073802691ef14e4b8085a88c7f13c431f427984c6521c250849f01b2033413c4285a8ee038435d962f031e0a1247ac19d10be517428d81e1012a08ca35cc6d50bba1ae4121827b2d4a4bec0f648dd8f5e3d5a46dc625236523662f281e7032a4cfa46bc1d503be146a13cd43d1156100413c48b991565762142c265093e22ac13c96a503b20a1420048ab8236045c013488b89da0f7c13c4887823652622d8c6d70b6118d631a935a892f125c4f84197832e4b2a142c697050918d608d86348b63131c27185b090f7138c14a9342884b0aac21245ff830217fa436c6b31235210e2bf830a8bff1f1c2ff4635822e065ca3b463187b6009c2a286188bbf133487a80d30a02) (ReplayFast.packedGroup 6 0x3eb401a8f32aba701ec0fa4d31801e00346984ceb801e33aaae6c09d012e009aadac16524055686a35914302a1402e06d900aab2f05249ad53f5a7ea30f41c98bceab1f4e3c13b54df83fe537aac6c2cb205906be00681aea57f02841184d2f876a34ba20bc79d257d09ee200868f0d1a46cc13d84a7023622ac20b8170a6d74614239936a90ef46e4086887721f6227c45e87972e294ec61cb93b0aaf356ec11855779a125972a0cc3d103265062ab9ca4f0a0d4b1624592c4aadb0e6c1c48baeaab3141ca524fd38ed211b47e9555797760f145e15551814219e411d55498ed242aaa9dc47907965acc3b592930ea24e42a94c92b1005338e3318ce2aa130ee40aa4ecf9d9e3b243f48eccaa0f11dc7b8550389820954b708173016e2244a78d3a10b5553b633c934aa28b1f1c0c295e9228a517a7e9d06127963f4aa75c461287953a61cf94c4939b143c4e649b18382118c4d854df8cba2b62962c17d05224b1475654bb81420542a16d4d9285a21baa57d3a712814e963cb93a4a94b16ac2d685450b02009aa4fc27121f622f4b7752c5a79a3ca26d8c4691b6126a623a89a884e74b1422841b9aab206e41395499894e0f3e25683cf2f9d522e1ed8232a8cf519c65b548987620bd4a06524988f64922a37c7690b761ec2386c3b105ea1c3239fc6af0e7d4dfe25d937ea8a31bd439987272f4d22c63ec846103965564458842490df12fcb04425984b221bca6c526da94a4672386c70d09da49b29dbc81f287d0d4e9fa8c4f17d62e5c26a935b250a4f9c07c81bb276e323c1a988bd28a1519e2e08cbea8a347bc4f684bb18e6337c59c5443812a009a9d1c3cb274550fe36b84f12bfd492653283cb221e067426596692491340e0c28d02a3ab13ac8cb935123aa206aa1ec7692a9d50ce45488c8a837231ca08c46928f9502607c97b9046547b623491eca80b06440d080269a071f1c68153f587520e5c5d7494588be25129eac5d70caa21f23ffc8050c5a1ffa9e9c00b03154f162438518a77702a4097510da3de22f488388a922194ed645f88e929b14ece6f18ebea75f441c9d2d35b01f248da9cdc397071a2a822cbc0b70b2d34ce36a8d32a7130f7467a5383899636240ca851b04c94dfeaf4846526194df606295571a094dee3ec8d84a6f30f7440d53758796103a9b8c6af2d313e9600391271f361fbc7d24ac39f2a1fa47cd4ab18f4e3e8a50bc48b142e122253dca7b15860614558536b8ed25e2a9b4c5790ea615c291ec7d108da48f29b3cabb08be2b029b2c39707262a42565cacb0b822b429b1c243099a0242982c0d321e9358e0e193051ac54c969928d62a5cb4b941805345a6621a04b7943b786020edc95a4b6f838a070c5b741a7a50a221c9ad81e50a36069c455533f8ba2299a99ac5cb16554cc626d87d9174144562e38ca890cf4454433532f85f6009a992c17d08de55ca991c467096e13da98ec0472dc5162e88392368a4716442c58522a22b23c488a468390ce1a0c435531392fa12b49b6530582fa55ca41ac1c503862db2341c835047a1a0a2c4c5892e694c06615914f18994bee36097b0a59b133406f92cca5ef2b4c33e8e08a5e70ea45d652f19b0e1e743ad9390a5db11e444852e982623aa2972d38b25694b566828bf692bb1b644ae52cf85b6404a966d28526b6556c1a7825ea57f460c75f52b5ab563afa959c5c117c14aae4558ec0a54713246d282f709d60f2c122945b05360a641ee84111d7e36b4760529ba4d62dfa94cc3b52f594a5e2089284a52b1d5c4be528785f6285a1f1c49907c54a067c181b4a4fb52a49c8807903e949e615c96fca4e707143ec8632a4e3138c06f8d25076a5c8434697ad2a5e46448d9526d823e5634bdf526b89ba5f026dac6c31b691bce35291b4840712ec35486c509ae1bcc36f91b504060c52931c3a309fd495e1cf9632a49f0a44187511f8f060e8c25c911f092a47f2905d20b07e548261cf82911fb5285e2739208941328240628a16a48f046408e80268de712ec92386f31332219c1059760a48f43c425d86f304222662922d7af15fd48e624496731eed48d63e8846b2479488e1d982f51316037c8b052138d862e32906c5c1166133e63628cf8a4170ef47a751fd9a0a03149fa498b898e037c4c596612e4147962e591d98b8a32ba5c0c5c51701030606096a695572aac2c251d58eb64fb28e8cdd123773aac1008ee09f7b1e0c5ad4d4f9f7a1912555c77b0965204e32f8aaa8407080c4094a599a9e29621f2c47507c90d4e22d8352928b136c4a248f78d6e23da8d2c2c9248d0c1639983048de71aa4a78406580ca1bca88dd11b29d535fe2648d7ea343194cbc345ff8cc617fa300c4df0c011d1e2748746a30b11cc4124035805e00d28c0c43b2c6d1a2e035868aa2db0ebc9084135826204d28b0d08705ea13841d7959f098a48d2886c4f12219336e1a1941a8bdb1dc42f64ccb89ae332a3a5c21d19b518e636686388de71d2c379470983fe1c22297c4c90a5d454e35484bb236932462e28b1e90b717142e58c908017216c005514f89aa0e24abb514d92d24544aa64ec581b6033c7624c5b82fe316a699c1ed2365236625c97b691731b5446c88b901b2033445581ed04f522e636a88d9034e22e40f688ab1a65069e26581a704bd44e629f8052a207134c26a8c369a67))) (q (ReplayFast.packedGroup 6 0x4d6c8c6c9e30a7a35442b9514d8b8a316280bc5c518cd3fde38095e4835b06b46b6c5c518d52cb69078ebe8f831f041eb4b19a1ee479257cc5c718b12b0e58a949718011afe45b8e931bfd0d1e27197ac835b091427886d7035a0d1ca4d935b250a54bc08b8401280a026c59684c308fe44d411d9597076a0fb425985430d7e1034b45860b1fed1afe14e80511a9615ca2a1c95726c23afa1f6d35b0dae13c4853938b21e63afa1a3c1ad2f024f9c94289ad0376174432c884d0ed2557452b41ad8dae13c42a182451d524a14a9783ed099206b435f83b521f2144449a8d4728b60d1c20b8ac30ed20e4c81482ab157d2b0e2e28a94882f1b5c27892a925923afa1a3d28509e21b5ca9781f902da4644229955b259a24d46bb83b5037609148f280e3068e1adc3509525082e35b4a8c96f7084e46ac0ac865101022b0c35491df043254ac431890d0dbd2b0e94281bb0b8a2be21a3c6d915a619f47a28f59068e3e64403879d2592001cb3d8ac295f32c645978af90ed2557235fc3ed035a132436c881f297d06b69ad811709e247948a68ec52b4634cc1da900b0f0e3abc75f93a7201647943c3829909920cdc25686bf035a156420746bf8f96103c1f8c04102b10fb6a39935b022e4a1436b84f1048a0fb48f2957709860fc41e584790c0243e4208956b2b8e475418092af0dee565c8cc915687e34d6c08b84f10dae54bc942955b202e18fc9e1959887db4d6c08b84f10dae54bc942824523ca079c69985072aee130c35f86b7231a17740d685452ad6187c1f883ed00a605e428846bf89e207bc45c91e70b8a2b346108cbb0d7e321aad1c6d923ca207c8a655778b8a326aa92c69b2a4955763ec8461084a568c401542788c2509a35fc4630d7d549635b85390c3d4bc697887790c014b26a8c92c8a97f13c412280f72516361c3ab82f912f925a67f0951291b71aec9a188db04c91afe260953f2e2e21a40dd890b23661afc4b445438b8a150c63554bb872e1b04989c65922154b962e58c648cc31e743ac86448a873aa4330854323c9311e46288bb2dd231322a1c54309e62cb636c93b68a87006c58592e5097613cc36c881f0a862b4c623890b10d24c4c878454381ee4a2c3ab86a9165a4e9c9508c47121621a412b80b70a854c4e556817f18954b960f784f10daa13cc12286d9103e03dca5d8aad189630dc269973aa5c34e9c6f19514a5ab4b546214c478d521b7c5f886c3188d2cb6556865b1899198675484f30db24edc33091e4935f17145964661935e198400d84f30db2207c07b928b0eae13c412292e109924c4a970c4d5072e4b92330c4f30db2207c07b801b135e1b5c2788245229a52ec33049afa3ca13c427982450db2207c07b928b0eae26bc2649313229b038c264928b01ee1d5c72a928502f2190c3208fe4935f13cc36c881f251603dc8a691bd0eae13541cb89af1b0e4a843bb90baa29b13cc36c881f251603dc3ab92e109e61b6440f80f70dae13c412294bb09aa45343618ad12e7632eaa5dd18d0afe0e02972ca7f166e1b0432d92e50c6a479a330d6972d1213541cb8a7f166a19848db86c3166126be25d84fd117e21a4569910b0d8230ac4d78ada93c7046c455850713c545366d6914d28e717145684dad8b8a32ea0f7c4f12aba3ff43f281ef1b59519e17b824ca8a3171c624540b8d522c529d2c39722154dfe32c89aca6fb171c59853499cca5ae4a2e52e5ad125a5c8db52c589722a92885c6a92a49414e0238041029d405e1228d4725ca12ca7e7c4e3048a10ac21c850b09664e2c75f494f89ae253a72ec3c509b2214c72e4b9389ba502a47bd10b2b465882318d28906f5177e35b8630887712f4357937d0932577a1f1c4d726fd097604d82290bbd085663982150766519ca2583b507c64a14acb817917264d6c5f5824509ca09742868c2d16720a4423688f7237e14e42bf92e30b561e2c259944f1782514421d95549c0f4d847f248f7998a5874a3943e3842a0ed41f182150766313a12ec0f71ad6210cabb825c90874a8437a913e87c730b465f93e3172d085610a8ca686af0754b0643538a72210c8df42518f523db210acc7308d2519c12888f7096e0e141d88c4f23de230443188bf114622f488384d521ee2ce45f58269250a06ec1a9935b197e2b7407c879702fa0d5c1ac821505920f8a47bc2512f5230b412884b7070a313c26a91ef117a441c9d28cbe84a312dc1c28b9709ae13e445e90fb04a20ec4a5f8c4e84a330b4a338b9709ae0e1425b84f9117a441c12888f7189e2fac14888bf114643ec65f86cb1c0e2b744db829304de331c64781bb0fca3ff41b3904f0b3d381e829946691ef30b41c28cbf021a2a8a128cb9716722fac6168251258a2b72128c385197e1b2cb4280f9096e135c27c88bd21f609bc0dd88bf10d257a466294bb014219e412848438afe16acad288f68e8713a43a145438b5646642a188429beb381c6fa901705ae3f3a829d47719b205ccb0e83e6a09f12849a44e2f802200340fe4b93a50a13c4122850f0a124d6c94580f727162e4a703ce2f05960b8c7034e2fa0a60b24717503ba076576c17082c7209d576e80a82d51f9540ee8558fed059640ea715ce2b05aa0bac7014e2ba09e0b4c71555d99f2e37741078eb6abab01cc8c982a89d4f3acc75382091b8500d67b78ddd1dd6) (q (ReplayFast.packedGroup 6 0x1e3c26e8315037652a4403950e8cb706ac31b81ad150e2afc28acd9b039643ec48496e90d021b749984267898614520d5c63704061db40d691e50cb6130c3118c8309ba070c93586810d522e843eb8d5d09be2cbca5493910a5201e40fa801f048e0d2413384df25e2206c34b91e703561dd485d426788f20f2c26186a32d2e4c841334d5d990649ac3548d5d1a3e365458d4d5da4d61a946ca8c8899ff118c1c54c83990611e4261953b169e11dc8f94c838c4607dc5ba81c508c60e2c1c98b4e87173bcc771850f1dc1099e13393d90e0e0d32101c6370eda06b41c582031592320c26a86c1072e19648858a7e99072b2468f839715ae468448988c709fe23f62398a9c840723f458c8c830406479a641c65b0d8213541cb910b15dd23f658c8e8b25350e2e31b876d035a23f41c5939b15921354b4484fd117a43ec518ca8723722b421c5c8fd07161aa49fe8e8b160a0e5c26e96af2da90e2e935838a91fb28c49cd88fd09ba2b246418d1f15ad320e36086a50ca64b148db4a3191fa347c26e8a3121f6242445e926b23425ac48a78c2691fb2a1c1c58d1f25a90e2e47e92fb1226231c1c58b7e965f05cc26e86c10c4649ac0e186812aea2e8422987d726a25b4c8cb46378c6e2c0e2e28cbc93572c0c9f18b2e8cc3284c6828ea514e118de2e589ab0cc24b243b68ea923b211fc5668d5d0986139428883b510ba5a5c2e2847f166218dc6418cff17b518de2e284dd0d8a5fa4610890b10d2242487d84c12dc2095405b8636959b217c0ce945d019a036428d8af3012a08c2330c9ab25923aa4330876c92b31b14b4b86df121621a4b798c89181254fc58d4661a3ca512caed83b501c6567c8f286d309ba2b342ee86b71ace198432895a5021a2b4459886a912b119862ee86d31abe183c330897eab4b533c35491e6959b1374b4b95a5021a2b345688959862a5bcc0dd8958abb7576c3548b3127c62c12aedd5db2bbb171461055db89ba576c3328315299e5bcc0dd810d12b3256464355dba7c62b42ad2d4cf2b47171456655998136510aab7c625047127365ba8b4f0ed2118415589ccaab3197c60d4d4fa2be353a8b4c45304613576369885f0bba1adc0d2866d22d235742ef95590492109a674c1a50cda33a2ab5c10d01fa29baaaec65f184d28fe32f8a3eaa0704346104c47988e171c6ba54519d1613745f653fd8d522bba9e9c15527fa05629e1c6a90d4a2baa9d1c4bb13a213f40b988bd014243ecbba8236a68b5f4cab752d58d4a2e424f3c0e3067526ae3b68ea913564b2496a8c9909ba1b142e28397268a5a4c27e88bd117e43ec434827121de040c0848b2f0d52080c4e8969902ba00cc32f818b10ae279c41053458d8a442c59b4c998b8a326296ac76d25923aa44d5957709ba1b142e28397268a479c35482030976274427e85cb117a22fc87d886904e243bcb4c81030212057401981730cbe062c96a8857104256a44e35345872e171426e86c522162cc296ac9d727a54b260d68e918b8a2e326a0c5c51711311e3528cba97db533c5bcc10d193526ae00d91e491fb0e5c1c68b5291e317145bc482f8aee3f542b8458b917a03e42c548138b8a29a23fec5d11a811db60828c2e8de702840ac463782e618ca147c3cb09960674a2e88d72af1042e74894dc820b04140d6828f02150c3ea02823a851f11fc14786510cbe312c0d2977b1d510a3e5b092c90d8a11fc26184e50a222ec41c283b50ed22fdc31b8b0b09821bcc35485cb034a1b7c621890912161adc87d8869112a5b8405b8633092a136c61b83cb2a7622446a9828f274255acbca830e8de711fc26184e50a220ed45fb8bb10c6e2c2c26086c518962fb4bf48909121643ec43492d52dc2095405b81730c66136c61b977924d2540a31bc47f0986139428883b5221e0674b9093a30d1a58fc0a689be8c6711fc261826f04e206ec07c82312af2025404d84ad049a4f0a2edc8f51d5109b601993d282f7114c8da410b84da042c32c8c4c821706b4082826d16c21b1461f84d702f651445238a6519be2fb4623810a84db04140d68b6104da197c6258f0d0a9509b661f826d0a97172c621426d89ae1b14732817b9616454c2398bb082eb12e43794105820a30ba085cc3f2f5e2fda082c1ad10262ab48f292c928962d8433286c50b0e04c458586a92de61b7c61b8909121643ec434854b06060ed4071959f0d5226ac62492f11ffa3134be0826d091a042c082825504ae05d40bd882122ed152e33292c923ca2d84362944b16161aa436f890d23d2242c434890911e243ecb798c3717ee1304b708255018602ec0b981752ef21f1423c83cb098655c44d584e518924c0462681c304da042c417854b26a214a4acc454b8fae0f7431b86330ffa1db42a585db0ece23f2980c4790da61f948ea4d95838619949a24bed8d4a312a313c6272eed204e0d68ea923ca1b6440f8bed187e204c6ca955c90272ab45b0930109925e340b9881316c21b1423a89a92e8631340e091bd186d2fb65f69797187e55765b08aad2603080c5854bed8db2207c4098c3f16c22ab462584d70d8a1a94a7e96f32f82244c4638bed237a4c02a92c4b907461a9491f4a9f87462a7a5f6d7af17d9204e3328812a97f0c7c18e85aa835b06b4966c5c518914b262e88a468a8301442a04aa3871a2a8a8d5c6d709e2) (ReplayFast.packedGroup 6 0x15c1e0881f284a098c0ed81ff19a65da45f286d9103e26b49078653227e38a486a90c329ae404a14ec05704c64d6c0908123061d076e1e581db08f64e14760823b02425012131c6d7055a13b402b86d926b652dc14e84cb04c65e0448a93492d06509214ec05727ce1b64156942500ae4d6c0918121280a1b5c27694b7053a10344b887b70ce60d063f383c129910a7636c82ad284a1b5c276829d241e352c36c82ad053a26b4360805726b62b4c36b84ed296e194440f88110cfe2bf436f890b122621a446383cf294228ca14ec0570db20ab4a1282810fb60a741f98c16839b100c1a041879c523c8476b9013030e0732299c2fb28090a0642f8280830f3c641b281868a5752b4336865b050112ae339809f046d0f3e5cf8b9d138a2bc21cec39d074e197c6064353a05e386416b90848583197c51742b187460e7c51442ad80ae512468384ed098644d4122845726b64a141b6835f0dba3afc4be87511dee015c04f90c0843313bca1c84c90762038c156959f0121015e1ec81ab0db2086440f805709de50e48f284c91ac2024475482ad89920bd41d880e312de21c419e8f4f079e009a10cc05707b206ac8f2916101c63aa20ccca5718120e745e2416189ce0adc6be4057a3ca0f640d58ea912de058432880570bc2573202bc2191d52058436d865107b206ac0cc83b3070a2cbc6f2805701f205241b28f5106a62a0cb368a9705a65a1202bc2191bca05843288ea907b206ac0cc896f0262161c744815100ae0374ad185eb0a720ac47c285790ae2009c295970d00fa44ea0b0c19904323aa409883d903560d0c7cf82ad029a052c2b685631ca23a247d481611f250ab610c8f9f03323aa42c38b2f07b206ac6f282ad0bd614e43358f85006214cc46591e1058204740a4836506da28c47a88fb709563e4a160cde50062161c29988d5108e232c8f083b302623a240a8805701ba14ac045861f05823ea4b86856122763e4c1b392df1f6d187e24481f71eee081c77942ad84323aa41ec81ab033225741d991bd05590b066b0907f05ae0b8c7bb8f511e760adc16042ad92ba379424482ad1eee081c2e2936683333aa41ec81ab12de25640cc86510bc3568c158c5e11de1066610c8f651f3e06642b687af1f510ab67cf8ef30c8218eca80419987b206ac754815701f208646f28f9f12de25640088fa71eca35840988b2f0db20ab48de867d0bd61adc29c85e103323e1475e861f0f920ac41518f77130e3cea156c48924723ddc172867f29260ab4a67497ba6d215e43b587290e4e4d2a156c4db177d086675483d903561b6415686d90432207a30cc489125d086610c83d903563aa44b78b2f076618640fb934f12b125be17d81190b02034405a4959ab9a055c0ac811d0a0d0f3e08e83ce8c33086475483d903561b6440f83b3237e484220ecb371b362c6a168c6c112f50866ad186d91d520f640d58219055b5d5440f425380b60b248c382ac84333aa41ec81ab0432006c36c867d165e207cb4b83b304a625bc4858869083a0b4430c86f52576193ea7a81568c334a4c7ca82dd05d23cbc9df8dd885a33d141688619058a4f04797441d97ca2bf454e953f1749094e6ae897b0dbd090627783f306c2485210ccea907b206ac36c881f076643e44ac853b04321d8c39687290e4e16ac05b82530ada2e642b281471eb23de47a28f2f1f2e3e1c1208e7e84a70f640d58ea90766484422991fd21f2130c00d969709de434c4bf92ef0fae536c0b9952910d2094c8f3421992b214ec5978ea900360f640d586d9103e0ecc90890f923fa1bdc37c84532d2e13bc10c897f25de4b1407c836f083a02040a395fb23be2f9457e8e91299e123426d93d7151d107620e863d0af108664ac8b2f1d52006c1ec81ab0db2207c1d9921121f2114c26186d309de201c869809d012e264c10c811927160d2210cc097013a020436c881f07665a5c0aa91d71d4a02dc2b185e50c9e06ec74886c5062a1b7c24684db12162434434886304ae086453c50d382ae056408c811d271603744c9834892b30f640d586d9103e47f475483b321f2006c36984ef165e352c869897f253649ac4ac52c582ae53d41be529b86ee0dc4a7d8156a4d7477c9df852492b33a444ac8a9ca1a713bc40387db21a547f63cd87e112fd47ce907878aa37f56541ff95a891d723acb284fa789c25d4240ac367102927de51081c313ed368e82e8e0f05d641ca4a4cfa71292368c7d34aa187520e7c5505151a2fa4be287ec68b2b793db617282e91ed9434e94492eea0ff0b841758f3b1bca0534afd4f199e3241fa669d0fd21a6334a87ed08921fa3872861d69715fa2f94a95961704ae4544a7e50bb80865a3282ad53920aa58e48444f63895a128cae34ea1ab5a3a8278cd2cf1c513a9699795869b2b130435482549acf13b41228d6701ed0ac61ec83f9142e0ff41b78f3b1ea20b141584d67a5160dcc3cd897c9abb46845f889ae9907430c3178f1897431b5cab04b2f87b206acbd48ea895a70ddca6392ba946314e48df85ab22c615fc37a878a90e30ec417a84c929ed1b7603d85428d030bec126465b8bba5702101c4c123f906ae0d581ad0c6e080c32d876d0d0228c436e88712dd128c63548a7e8dbb1db40d581ad14611a06be8847909be130c31186d92896347c94c8f63150e19f4569895d2a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6402b80351d522994098834319d209040e385eb03fe02ec8f341c78d8a135c140827121de06646048b05133e2e9422d81c7075238444e880330b8a0072120c057006a3aa4a2481a504810d76b748ca4830f061c65281cb18f50a0687d88bd160a27146044241ab52216a0c3c6c5121243ec877826f09b631ea09cc77f0052109a083c4d316e900d602b81871d520a3c1ae84f3006a041c12082812d5a2e54b39882502710dce3d58fa88483015c46288bb04820a0633988f484834b54b569681172905ee11d82310ca25aa201ac057030e067426582430db213bc01a865102f613cc40f82811d525174887947711ea492406c868d102e51fc90791570a8e09042fa8f6507362f92140c6510186556447a85c7147d05ee01a8651030e015c754944911ea327201ac6c500ae061c0ce835d09ae00d425c817b221e1a8c18a91b5014206ec8b4417b86ba0a0401ac35d09e600d4362818700ae1b64089881f0dbe242487d92491812366c61540358d8a061c02b835d09ae00d425c8281221e2b34351817a8503311c160403586ba135c27986d300ae217442f84ef030e132c36c8113103e524c18a9643102e03e40dd803528ba23d4566851b045e18f403f828125350d7602b8187033a3aa4a24947710b50a3e23d828e82271a9461340c38cb2308a05dc1430d52135c36283a32dde17144e888bd117e43ec43490ef04e25b8402f815d018602ec0c58113109e215a0edc4c10d520e8c91f418783b6061c0ed805725d22904a248c1109ae2c14b0b86c52d2e55748da834188e62e920edc1db05a3041c74842ada30a2d3a0edc1db2d2e3aa415682c18d8a1b7c4288912855b015ca24957684c7364c5e841db8cbe36b20ccc6a91609061e0838b5a82eb067426583cb08f656ea01ac175006a194402b86590bb626b201ac03502ea066468f8d75055900d60ba8d1f03b6061c0ba80350cb226b402b885f0d8a135c2e3955d13be22f487d827101f2356cad9861483b7061c0ba8d1f020e28620c3c19902ea015c1319465030e48fc23981da84c70e9c1d08ba482eb00d402b826302ea06649bf885f05823c3471a42c189ae1b14b609689142628fc330861514ce0b041cd84fd117a22fc87d886904e25a6407c80b70d01098e0ba96c104c60ab60c384731465098e27981071472285423984ff118a396cb9e41758332050c9be40c181825a1c5aa403580ae00d423f8453020e05d43288263033a399468f82330376286452c86c5199612e4aae426382ea194402b803508fe114c0cc86c504c6069411981bb18725a246654263833205d402b803508fe114c61c86c50ca25a24b558ccb117e06ec434823302e643c450985c71d7505d602b803508fe114c0cc8175221e347c351818704c62f420c3c6c50dbe244c46382ad2d9e13fa0bac17500ae00d423f86d9030e06643628057006a11ec23f84532d2e1b7c48988c72d560b445e84199820e1ff20c3c66d1c1105d602b803508fe11ec229810726fe26b436081870332347c0ba83411d161b7c48490fb1b36300a1a0c6c12d12135c665915303962c6a0baca3927fa1b7c48988c729222d4c5728a1a82731b040ba8139177e505c5e541398d8219fc26b8315236a072c09c417596862d2459d8b4109a605d2187cc872962295a131c05708fe11ec229826305a3311c36286df121243ec1568c9b14c2562c63d42ad8d8a1b7c48988c709ae46d4700966a84c7015c23f81072426098a14ec1cb199506664d68659188e1b0413186df1212244c87d88c71b3631ec0cc949084c728e496a86df1226231ca488b7e83b712e45d241878cfe26b416886df1212244c87d88c7030e2efc6cd8b42830f13fc51c89991b3604e625c8b9c8247048c82c8e268247048caf18ff282470b7c7469018806b015c01a823b034206448848239020e061c2618139109a13bc09186d323fa078494689be824707f4091807912d1061e36c881f078237947bb8f6505ca213209cd53b00ae21741e59385030e501444893a12f9200d4b3d91630ae900d60ed810700ae00d4732819d28ba570c07882310ce607f201ac0570cf204e426184e100ae44d40ed8107109a19cc02b829d0342088413185671fc2544c1b3836525264a743aa8729241e4a3401a91a72d3a40746db97d284c7490ca88935707de0d9c9078262853b08c40918e2f204d04e6328810702710a061b3835d102a2a4c90a41db80ae0f2c9c284e70ca2041c09c84c3226a061ca02867903b5098e8bf8699234d076e1e584c32ae2139cb3493d9232e4c9c383904106ce1a6424e41398db2207c1e08de51eee3d9451c82e50d8a19fc5e886df09ea524c4898139118e5bbc511418784924a1a091d2432a2201e40fe928d00223ffa083d7a926b6015c083917b0dae13b4b258121280a048c0ee84ab0501048e156810722f6015c09094050db2509436b84ed2c96048c90793bf081a25c43db834082474f9c02b4107855a015c36c810709965e049ad881f1acd041e9ad8057053a1b64156942504c6076c2768121024650140c394ad07be041c187852b01e644e2187c6d712ae398ca8c91831345041e1fe8106830f048c02b8121280a0a7436c82ad284a4a9413181db09da09a4122881f182e0f041b983f5061e4aa431181dd030e0f3caa1839d073e28fa1e7c65f17c90c3e15686d9182e) (ReplayFast.packedGroup 6 0x486090866d0bba1b540ee864700ee04a4aca8581015245ac8cc41218cda177436a81dd0c8e13b48e0807702420f6cad343ef83920ff41f78b02883b171460e43fd883a4f9c1fe85cb19010ff6bd481c904f24a140d681bb093a479caee823d07f91276bd4854b083b072427886d72a5e4a140e9803526b6045c1ed840101361514283965f00a50ff626c83c50d82116432c87d91cba108c344939c87df527408d811707b607743368840872b06eca19435d8ed259f20e4c1c9083a1b641f7839506ba29c21cac6d903920fbc9f3978107fa0fb420e89ad250a13c436b8245006a4fc41ca84c72e4212cc729964113790e561ca8e34883b1b641fe81c9250a074c9ad88ab033613c436b952f0a365c849db43958ca61b0435280350a96171c64d924b072a30c48db43fd8db207241f797a91ded0fbe94281d309e21b5ca979781048a0a1435d89dd26b22404350914b0f7a50921aec5cd2229098e234948e8393098c61381c904c60fbc53883fd135a341c1ae43fd8392098c53886c113ca2cd21f7c263039200d440983ef07fa171c60d43fd8d52171ca47846918cd0e762348913118e498a131c1c9073a0fbc1fe840304c50ff61f783fd035a100eaf488691216197c20143fd87de0e740e4935b0ba20ff2201c68510f90ff625d81dd07fa57a44358869114a22fc23484fb092621ba1fec6a5006a28dc52686c30cbe1b7c48988c72bce29241d184ff08a634e21cec1c9006a0e741f789ad0d82194c8d0890b10d257a456143ef839209b2140c7c705010e760e4803514e646844858869142657a4528435d8b8e325a131c0351a0e2be452541c986ba072413182d083930d74bc081c90713171465c41c987de0d74bd481ad2f024f9c0e497a9035a4f9c1fe839d0712306cbe28ca887130e242df8c1487131354360838926250e765f98c33073a31021fec6c12f524d6c08b92850802026cbc086dd07fa13541cb910b0ca214f42b843fd8b8a31121f7c35d16690f3e45e910715450d76bd481ad2f02479caf48869121646841ae8263074f32f42df8cb486bb5ea40d695e910d222fc9f39781121646841ae8c98873b134c22a8cfc86bb241c61a914f18090d062348e9485a332cc2df8cba85031164b10426d8ba2283a131d28526b6045c200809b1a0e1b740e991aa84833afc9d39798839332640e481cb8b8a325a0e4c1c70b8a31d20e3c3c508b250b20cec1a52aa1066671796db22de03d20bac5850d79044e4b78958820b171451e4035822606640ce83d9006a06b40ba93fd0c6e0414b748913118e453c5bf80570226069423f955107b200d40d681750ff906761ec8035035a2d6c0bac3d9006a18dc32c81748333299402b417580ae044c532819d0d5205d41ec8035020a3a2c0cc914f117a43ec8dc8b30833b044c02b8a6507b200d431b86c10dbe244c463890b10d2041426e83150392533c0848103021a05d408985eb033a0f6402b81ff1602585c12a8257133e09b20ced14f28a105d61ec80350c6e196402b847f0226343c0d281752aa21aa49be96c082eb0f6402b847f0986044c01a810509ba069431b86c1299e1b7c18a810d121206ec0e590fb02ea05ecabc84a7079614440a685cb0c6631f20bac3d9006a041426e94cf021a59d4537411387b200d40d68057038e044c5778e650b962e1a089c3d9006a18dc02b82810cb2044c0ba83d9006a041426e81c70c6e1b0402b86df062a244c0e588c7033a0a3c63d914f18110676582914f1649044e0ba83d9006a18dc3608623020a044c9bf819c8227044cb5889b31ae906761ec8035020a18dc0ba86c10dbe59d44898a61118e453c520417587b200d431b865902ea0f6402b8281006a041426e81c7299e0c5408681bb04820674598417587b2015c14080350c6e098c0ba4281a8ca5a5a131c62326fd05d61ec805708fe00d408284dd038e18dca679675062a043450981cb033a05ec0ba8a54838f0f6401a86370c4606b408282632d5a2fc448988c716b6453c5bf83d9006a18dc31181ad04c65ab45f8890b10d21aa45ad96d102e6071c02b84c308fe090414083cb09be5de4b34967b27da1122140c3d900ae00d431b8623038e06b413196ad17e2242c43486a916b65b440b9824108fe130c0828e2f28da13944e6851084c70f6401a86370cb2098c1ec8035020a13740e386a90c6e015ca678bf1062a04344858913037621a446396d1229e05cc1208c9a84c70f6401a86370c46030c08284dd0d52540ca67424188fe4afa0e3c3d9006a18dc3608623035a071cb568241292e2882120c3d9006a06b45ad41c78d520f6401a86370c46041402b84dd038e0f2c23d824104c64dfc5f883151216244c0dd8869118e5b448a7817314c2130c80f426393925002120c6a90c46030cb3a8a40838f13743548623038e4dfc18a81cb14ad071e35486592ce900d601a82d0830f329428a8c7a806b015c01a8ea914ca0694120818709ae071c23d82632dde22f487d90ef03761482131c19904c65ba461542639226231c1a096aa838f061c26b824107b2015c01a8a650bd60d0c0ff81c72dde22f487d80bb0839071e0c38057006a3aa453281310686071a0c3c03500ae3aa4a24818708f6139c36c881f034a56c436c881f04c5061e1208057006a3aa4532944905021aa40c3835c85032c5c28a8b228483)) (q (ReplayFast.packedGroup 6 0x1f1c22c88f6805715f464d401d8056007408580c28057007401584d70216062c01a8a3b17f6580c45e90fb2022304a061c5bf0b9a28f200ec02b0216062c0058c1907de007420e86a709ae1b14aae8035249653ca00ec6a7006a492c362824d118a22ec36f8651003a030a126ce4f07dd0076050819f2aa208cc229801c805700ac085c5cb0316048401a8b870d8a042c6328a6708d20e84160968482170934005841d006a04840c58b87097259c46328cb309ae042a20ec19f0cda3594965804b019a2bcc42043fd922e09b2126c5cb0499098e3608262868313545b0424d831632d40c5933f001609340cf92cb006a04840c58b870d8212e436c878f103e3ec467d829d19020c560a188d70a36025433c8232858303fc657424d8b960c5426b86c50972062c01a82c117c6318c12694f28583062c32c966f05810c5601a812103162e1c36c87cf16d62e443e3878f103e1e0c873426d89a65baa131c65929e5093632f8cb083bb2dac1488b4e8317062c75441c98af24da43b5418b831630440c5800b28ee00d436c93cd03922f44148881f1e75062e005859f094612d4a3b818f2c5e03841fe86c509ae062c07c827121f622f427e83850de5062e126944302a1041633c81a28017002cabb40bb847208c433c81b68017041400583fd03161b1407c84d704e243ec45e80352f5e580c05d418b8d8a03e426b827110e621a487881730d5243ec45e9699016e24240c59603006a0e74bf48bfc8317135c36280f9293d050e0ea9418820b13d4362800b01f2135c13890fb117a00d4b019244801704140058ef682171b141a04105801630e4005826d0316050c08284d70d8a12ec35480350746042c8db89d10cb205ccad489ac8317048401a802b0d52171450f826316c9042e0a184d72dde171445f8a692c22293200ec1bb1995002e005885b003a002c085818b0cb232920c5c65102b9007600e800b10b500760058c110316007408586a90d8a1b7c48588691b2a05ccb7080b70739062e0058b24803b002c0908b7e8017002c085801d08ae194432c841d02bb0284488401d8216002c1fe801d02ba1aa4bd788bf10d25a6405b80a10772054a0aec15d0b96062c58393e3164d062ebd788bd21f643bc0dd86510cb20c542ee86d30142062c00f824903ba49946a78fb8862b26ac584401d87fa042c2f58315266a007422bc5cb0b8a304a05dc5cb17f50076354834309ae1b1409881ff0b8a02ec1d1911f2f5e274445e88bf030605dc87d886921de09c4b4c89c700390c561fe800b0216479c328831512de19640c58c2a87df00d460043158d52135c1d197af13a222fc0b988692d3202dcaf7418b814214e4ad485710aaa0f6a015c12108c9002e015810b2d36062c2f585cb0015062e090818b0b962d520c5c457223e00ce0908b808057042c1fe802b0d5200cc0aec5c5160100ce01586a90956135cb7788c123d2028429c867926d215e43b18469100a1f1495394ec8057161c2f5800b8d8a1b7c48988c7121621a426b8315292607fcbd7800b096e0fbc4f6923f21e25a640c180a729ba21244c0802a8017017c01a9245132a43c4b4c803302ba062c053800a87fb0484748439d8cf257ba085c10b0396197c08581cb02163a1c01a812111e21b1436f890b10d20e74af4914c873b042c648429d88aa0a72085c39d02160ff427d85210806171460d452182160e741fe84fb080612ec35484d70d8a1714bd783a3117a22fc4e890fb10d2060c0bb90ef04e2095c05b950902620d0c4eb801c89f713ec01a865f202d13ee25d86a909ae1b148a983150dbe114c0dd890b10d24c7c12a43fd873a26bc32f83fc895700d42e28b0e87fb048425583fc88af04842e58ae6873b0e74090845709ea100c6a044658b8a2d5a22bc0350cbe2d9a1cec12108ae04849e184f5073a119227ac1210b8a2ba222bc03503b717145b2410b83b6042c5948651024200d422b86c50dbe242c43484f509f63034af48bf889f734146ca8c93030a315a27ac1db0216172c58e44578b962dda0edc10b165219440ed86c509ae1b7c48988c72c06194459486df1226231c090803507fa5bbc88583a91735076e0858b290ca2048422b81db073a1b7c2e58db488af00d41fe8b51223e2d8a085c65102163a1c09088f10d8a1b7c485886908ae0724af481ca88af3244085c6510216115c255c4d70d8a12ac234915289575a541f7449d89d6114222bc4570215119636f86c308062e2222bc1210ca2076c1ce8bf1080619cc5c7439d9216244c43488c72bd22d641d1962883b7048457581db234219cc57641db82420e74570410b8ca2115c26b86c50b0e048401a83fd0d52442ca4986df062a242c02f886921e25a640ae8033014e076c4ca810a88af048401a8b6716a2115c8d0867316d1115e1d18913118e13fc2398b3e87df135c36284b70dbe46d44898465118e0fba1fec03516222bfca928ae287df135cb778af0839300d462f41a38a7e18749ee805282430fbc77b8121250a074c36b84f12a5e4d6c9f38d0703920fbc24e8245006a0ff40ee869b0346115c918919910863afc87991f283471a6c0d185450c3a45acaaf43fd8cf20722090c1c907de00d41fe812126b51276a4389dd27e10ff60e4803507fa1b6429c8679131e305c917965326950ff6301928a83bb1adc35085810bbd) (q (ReplayFast.packedGroup 6 0xeec4e7440380160d04bfc8ca68373002c6879459172e313c6628c8f01fa06e21d3c00b2996297a1a0c341074e09c400594590b8632da1d3c5c119290d060058c9b28b232fa168c00b191e030c5cb42718016516453a426380f22202130c49f2365076e17a84c92986022419b41cb81c6451a02bc1f10c91002e00581cb00ad002e0058d6c83073e440c141ab8fb251144988280820f135c083403589ae0d02005c03503b611bc0ff83d9001636ea01ac1db23ca06ac0ff80351d52002c36c863525ed06ae0d581db0b8a2e344db8cbc8357002cabb403584c2076a005c1ab1d52002c8f297a9289600d4071821904e2098ca058ab718aa25b45b5427189ca0b443cd9278806b00d4138426184c2479a1c4d127000d0b4617a83af098a451cacf8f388357076c0ff81ab04e335b4131c1db1d5209848f2944b23cd09863548261250a06ec332932484c333e47484237a1ee2b2a0edd4730397002c75441ad88861c0a0c1d56b148d05de03681f482bb49049e68260821b3c941678dcc821329ec62d810382fa06045904025a23a17a2005c61f021a002c01282f50762092c36c8103098a14ac9f4908713b213842a089ef02120574369867323fa1a7425592ef0c061e644038119239a19240ba8af301b627ca0aecc550a2a31c2084c00b0206150430f840305a2187c25f800b004a040c4ec8541098a0bd41d889ef210e4fa429586a90cf227cc05b80db019e095c084886912165ba41d34103aaee043430f800b004a0ec405084d708ca117c2398bc50c3e0284086800b004a0ec426b846508e60e240818bbc821b002c01283b101421c3432d410989c21b4c8fe8af3224244ba081c3b10c650096081800b004a0ed42728541226a4b92012c1030eda042426e86c50c3e02843548025070a043427d8659299e442c5bc410d8eda0434328865f0cb2453426e84bb09fa274445e817321f643bc8dc81bb18d2319c11b92650905043626e86c50d52533c086815c804b0424081876d004a13ec8a681030eda042401284fb09ba1b1430f80a1001612ec232845302ee060c071815301f24ec4138417789ba1b1430f85bf02ee19440ae41838b8a31820bbc4dd0c3e0e5c9d1402589ba187c3548659299e04340128c9a82bb4e9462c41098206002c0d68109076a139489a8b6a8213040c00581ad11e21db400581ad021213ec0ed410989aa52ec30f41038016040c2a091e48207098c96684dd0c3e100c25f86a90a4204c40ae8385083a072c234863b1c2227440848103021a060c0bb89d71042172c8bb441d814219e420e885b0cf2028420e84dd0c3e12fc1ec86a90c7619b49d1810d090649942e58caa82bb187c20180a10d520e240e5857510b60574652457589ba19645f6438989ae194a131c00b04c60ed405083890cb515061da80e30de50e261da84c509ca144429580a126b64a14bc08117082e100436e82270aea036c29e854084c7098c1c488f10c3e098c1c4867f08060f6435484d52c0622fc43496e702e63504aa885c5090649945c5467f8b8a2d7a1c4c3d90c3e4d6cbc093e7022e046c33084030711098e30f86a90cfe0e1413196e91226231cb1488f084c7188c30f84bf07b20284354935b250a4f9c49a81170236100436e8417090619848608573271e555434082630b8a30c2340cbbf038e2f2a33fc0a10016196c050800b26b64a1408b840101b60562336c4d504c519861ed84832aa1196e2e5815901c62e02329c46908c91906241823a8c7b201c324463b8d8a135c31d4025804a187a31dc4692ced18de33c948a8c6711ec297461fa3ce2c64005460387621b4ca1a8155100e036c0678af30c910576335815c84a700bc12945eb8cba49ca2f0c6b72949177e2378ce28bb7139ca4045d189ae13da2e6c4c32a75171e1da898a84db12dc136457d8d5a55022a5c4b723d90a3e66f828e8a8b036c438453f898e236a295c4c51a5d1486181800a83570f640d544fb87b218da27ac16f0f81035e06b9466895713bc69a446589765f9a221c4ad088510862098cda835b1c340d6400b9d52172c005842123b1115e2b890b70af110860508679083b14e44bd41a3853e49049e681a287df42947d743159a12538ca2792412b7d04863b585788017002c613865f0242002c18a87c70d8a5fa448691e913a62e9218ac00b07dd0486090800b16b50b06148846d12ee495a0c5cc6f05222f920c3c5c918d5002e0058ea882f7274c57e410baade08ea005cdad0cbe002c01a8d6d0f9e19cc7cd87c71b5900ce148901a8017172c005810b289600cc65a800b289600d40bd87cf1966002ca2580350f8e030c640847d049a2f620bdd44b18c900ce005810b289600ca085c0352d2e002c090817b097a062c36282c10dbe100c48588691b2a095c0b980b719861084644847d030e042c62542c1966a2cdc090800b006a05ec0c587cf01862c6c23e87c7006a2bf4126c46d05221da47f893cb215d062e5c88aef172a1f1c0c294d911de20e4a2f8b4e82f75a5c5b586c5162a130463886df0a2a242c4348d9504ae05cc05b969718aa11f40bd818787661bca0bdc76d02171374050817a803b598c11c816503f9002e085801d00161734530400b8016062c20e8121003a002c0c5819f25962dfc18a81868317007401a86d90f9e362c40f8fba821700740c58c948187) (ReplayFast.packedGroup 6 0x2f422e5c00b011e329a2e1c00b194e170c2e58ca509e2497c2ec80b10c71172e00585c3194e4cac36886b50c46172c278925f2366176443f8221243a0d3c3c992ac8b97002c2e18ca72656181427885c58da2497c34385d88b87002c64d8ca726561b4435a9205030614044af8c5f093e09fc63d91b3015206ec0f68ca50d8e06ac33a8ca08b7f21fc94245758fb21954a228931284d14560059225194d124e39392f487db4f84807439ba05638541699062848312ec986954c827f3d4c09f8e4283071ad46c4417b801605ec663817b03060c0c12086cf166e31c45ca84d7092650420bdc18302f613ec005824d07360fb425f439b8016093423484bf172e002c26b8215060633f465b8beb2c6a0e6cb1944bf80162ce21f6d3d5198905ee0c1830302f609069fc93e1250a0fb40e984cf26b613c412284b3284209020bdc1830d9e12fc0bd97192fee4f5488f8cb282f7060c25f971915de135ca088b35118247a40bd44bf8d9e2c54bfb911f18c9071e03b93608307002c0e38cc7038e060c25b84bf0c364fe49f08b37191a31349ad89e9022e22fc4518d030cc2330a25fc469166e2e5436791eb092722fc43495e913d6330a0e3c00b030611a40e38215167230b440f84fb172e135c4a291eb191e22f427590fb1b5603e42498c4f05ea0de465f8beb24660ea47504493872e3d920e3c1830926186c9fc93e10a2a4a149ad81bb03a6045c455809b038e19dc25f41c78aea152c62581c7186d15d645e88bf115223a4a1794d9191114568818469096e2c6c58592850fb20f144f481bb296a108a249c18309261452290cee512d6001a249c4690d9e27ac290857517225364a1688ef0926231c4f68b4e8aeb11a436491eb27aa22f461390fb076236a407c80a102ad14862908b6117224ed42a54521a7aa312c43b8cba8a2b060c57786cf13d6135c59a817b1266231c4f68afc82f71f1c32a817a89fb19ec20b857689f75ea49db4183801631cc58a8c7109761b3c0c18b6b27f24f84942935b18aa440c6178c6b037603e43ec845f13d20e5c3cb883a8307300463884fb0306145427e8c2e8a2b002c63983b1177a0ea433d8f5889fb21dc63544fb801627ac63944bf87b61902255c6b3139511b60058b352e322ce2232d24702ad115626b8cd683b3005c4d6949d03b2526a17fc80705fe183a219cf590fea3d6a1fec6cb19a10e863f28482872b0e5486787f1215e1fcc87043958f8a24143f890d10ff242c20a2c00b1b6231742368bce827b04f40a28dc086a31b4c31e42d197ca1f1c5de429d9ca64d8a140c41d0d6a005ca3a89ac84db002c84941878f8e0ff200bc00b002e51e44134017802e061c52841838caa31ba061c6b5244900ce60887831929005e00b94590065005e01986b52d6e005c16884b708d2030c0c18c8914e22e443ec83948307060c14e83ad04da2dd44ee85cf190109b6140941304d90a760c18a5714420a042698a351266506c52040c3896e1b24061829d1911030e36484690186295c1d68cd1190d0b460c18c7b14c232840618b7f13ba062e64a85c31935005e01986cf0d6a115416880170066188c0c183510f9e10cc1d086b5078205747b0818b1e4d11665c887c70caa259c5a7418b8f8e062a219cc27075a1f1cbee43518d9e139c35a8243099a0bd41a890f521ee45c4048919b00320adc0ef85e90d4246a489e91a70e0610cc035867b04710b4601986cf0d6a0b4422ac6770dc90b46019801705a230441d286b50f9e362c1e0815d1fbe2f42201c96717a10b4635a84cd21ee45c42808c951b1632840b986ab0caa445c474892b13a62f4200bc033002e298452083a30d9e060c27386b50782057451991410522546495397f72e463f6a00bc0330d9e060c27386b50c46090c26682f506a243d487b917113c20244280919b002e006415b85e9277216148d486f7227a469c3818d4b054a10cc0359555146500ce005803318e509360058c72806711541268183080600cc4ee82d08067002c2638b731a1e2fac616878f2c5a58743e7803288ab09340c18403146a0b460058d0f05a23312126c403030611f44b28d0f00162fac616961d0f9e0932201c00b0306100c51a8ca714ea509461693e7250a1f5c1d08c8f03763612201c1b900162e5c65384d7096e11a4b158cbe8307060c20e840328f230ba201c41d28b21074311840308aa1074a3c818318be2dac36480fd08b243dc9264459a8f2173c6324455883a51e40c18a508887002c653441d8016209a138c5b32366076624f927e8307060c20e853527f207641388c37187e1f6425b8455072b134c1d684f9117a0e54942441d8016313c0ecc18303b2188c201d28503a613c49ad86b50da2090c9f891f5290e02c435087bd137a17a20ecc2710306076400584b709e60f649f39285191e581c0dd87d9119222b446088588683002ca6541d98306002c9f3928526b6329c64781bb03b2134426c83c508b21f642118cc5115224a41404271948e09c40dc818327f24a1452b839703764dea138c183037214d453041b9801629d20c1c27103722d8452386c9096e060c87f427184e20d042e48b8c868309c40dc84b7072e00d4a0090fb117a5812138c1b91442152c46091e9117a441c1cb827122e2290449c8a6e84e30f648fb8a710caa274c51941b98682100c87b82710372)))) (q (q (ReplayFast.packedGroup 6 0x12c62e08c42894b13a492f86d12366529c30f443da50a074c9ad81172b324f84bc086dd27f213f220ac4f10b1a4a8475f90f3241e1e221efc6b10dcd042e0a3810a876f0d041db4357848e26e421e8356876f1b7c1d981b8868f09141af950b07bd09f6a89919f2485098e8ae81eb8dea56420cacfbd170d047e68b8ccd040234aa00bc0cb0b5e12c425280290efe0ce468d4015802a138c36a91b303ce54bc9cc8535023e22e4455851b042a005c0ac411f823e14d40dc411f802a14d429f8cac802f010401f9720802b138c00a89ad002e047c0ca9285231e55fa0cac11f09c6131c0ca908705ea07ac072827d1116034c1ef8262832b065408f8015135a005c9ad928500e60d7c13e81f8832b047c27184c7068e06540f542958caa1b020f5c265052a1a34a974195876e011c0f581950b7907ae0f583b7823e00544d68017268621ec35d92e683d700544d68017008e16c490e9284823f4a149ad8015135a005c0f281eb13b62b2c29a84d1023e5c84069925d076d08367b78ddd041a3ada1dbc67d03f611e442c411f83d6134400a89ad002e07944ed8acb0a6a131c42c88570829005642d935b002a49c408f80d9019a22ac1db827c802b138c263825f04ca1a34ab091b3022e00540cd955a90b7138c29a84c7110e216c12f82650d1a2454ab091b3022e0d3c20a8041042a056242dc0d9019a4a5a14ac25f04ca464414a48598cfa537c3f0898484fb138c263824304fa138c263868d1f064d0a42bc0af1b4921467a582d71bbd213e32b81c30c71213630183a30c75211e2db85d2904b132425983490112036c41248418f5a1e9c3d790da90773f241678dee907313249034827854a5daa412c4a12a3d0976111825c902f0b6c1648f5f1e964ae440b92931d0a3e64393872b1f563dfc2b0858f2ac63e3446785b711ce174a40bc21304123dc49478eec902b3cf46e885250592352c3968f26902712ec9d4400b80162cca408c00b2aad1ff600593f48feb002cab64215801608523f8c00b15091f86005961c8fb7002cb1647d18016581a3e0c00b15791eae0058ac68edb002ca5c470d80164dca385c00b17e91b7e0058c4e8ba7002c2e946db801632da333c00b0ccd1b660058c528d8b002c63c46c38016323a360c00b15a91af60058c9e8d53002c66246a7801630a2352c00b19451a760058cc68d13002c5be468780162ffa342c00b15691a0e0058c6c8d03002c62e467f801629f2336c00b15b919960058c068cc3002c616465f8016307a32dc00b181d19660058c248caf002c54d465380162f9a320c00b177518f60058bae8c77002c5d1463980162d32319c00b1785180e0058bce8bf7002c58945eb801632fa2efc00b17bd170e0058c3c8b2f002c5cb41ad835a469a2bdc57b0b2e170c1658f110c56426a2ebc48b0fa21c2475645cb8cea1872011c00d0032008c385407b80f601b42b945c3a06a18ac77f4597a1460b2c81b457b9fd229b47f3452d9f521ebc7b24523a5f215da28acde504023af224dcde513223e7a214c0a9028e583a201c2f52c4e44b202bc7e500ad08fe3f094d0832f19bc36694368057002c653802b0cde1b34a1b85ca806702d4ae6402b8016180c5648ca7194a145433a8ca109362dfc0e18403192a065c0158b252b924884696823e8057002c0cb81730c062b246528515194e19d4650849b16fe100c64a86ab0386175c32881310d6a503c21480330f1e14b42fb85fb11da238c29184cb04ca00ac2cb45239b16246479141978016180c5648ca50a2a329c33a8ca109362dfc2018c950262148c5928197281e10a40c180330f1e5b5c62f8d8b03023b6a291c17f1a3208fa201c00b194e329424d8b7f0c062b2428a8675194215ec0058173194e329424d8b7f0c062b240e185150cea32843288403164a1ab429144038016329c0b985150cea1944a07801b1822317c6c584028af7070c3289477164a1ab40bf85228937002c6528ca70a2a19d465085d70c062b2436885c327c22c9461f823d0d5a177c9ad84f1250a326c36385c1192a187c63d8c8b09b217ac2bd88f311f222d4459849b1419187e08b86dd09e2079420895cd2319177e00585df194d14560058ca70a2a2dfcbf885ca8a471624246971708ee2f4211fc17f0d5a195c2eb86c9047e1a0c29189888a2b002c65286031592070c1348ca70d9e14543ea86b519422c9432b817f1d663b9c307d5c92441181634983290779180e0058ca70cf614542efc6b30b950dfe944837e8b131b240e1865719ba21d43f695748853002c65386b5244a002c6538a610d6a023c652867b0cea2b242c4800b1942170c5bf86c9194e08fc0c1947718be362c3e78c95030234a42148ed28b13002c6538a610d6a023c33a867b0b1233dc00d85cb992a170464d45898016170c5bf8ca51592070c6538a610d6a4e0c910860318bd10a63558588832f002c2e18b7f194e1ad40078011001a172c65285df14c2146c2149205032e317c0cd8ac90a52070c301cd8b0f9e11bc2458f128bbf172c65285c30262005c564852916fe070c0988c9b2c9239ca2e5c00b194e1ad436686e5001619bc65345c38016329c2e185cb240a0364073818b14c1172e0058ca70d6a170c007800d085205cc0278041033606a402390f51822172c6508ac918be362c2a185730ec6177c49588a328be) (q (ReplayFast.packedGroup 6 0x1834ada42bb869248d43e682bb1d9d0d262648407081a182c92d42bda50a13c435980e30da25fc42b4815102365f1c2b3805100a6503c00e83b1076a3afc6d78eaf0ebe0f74aaa9727191616641068d8d246a048c15dc6750e11048e764879f1d9501461228325062e0c8c39c80512bc21bb490b856902a2045c15d4053803a2b2c07186b300a60c9c18b83230a9e500c7fd85ad00a2578434f81230ad2054415dc11b09e20d22091c01d15961acc029832701c616b434f8317076a0f8c1da83b1003a2b2c35980e300a60c9c2d685231ff6500c2b3869f2bc20c5c01095a10ad25442029c605003a2b2c35980e3281e0ec41da8385024621ac2d48ffb13fa1a6c34b831b00a6148c1f182bd0ed6352c33a967b2d9a06cc15d42bd876a007456580e3024627f47fd831b057a0f8e244802109150af61da801d1596038c09183b1281e21ac7fd80530a460cac18d89fd0c0a0e1415e83e30cea06ca1f1c3b100420f8a15ecacb0d6616a429186970d360aec15e889107c756847ce42bd8f9a3fdca5782bd1f390aee56597a5081a00ac5438ad707c629fa029c01d1596048c7fd832b0636038c4fe886b250a4d6c2788179023612cc0b588ab00a619bc25297268247007456580e307620ed41c281232fe2159c2b4815101f2045c08d9285037619bc29e874705761224aaa8a9515162a4454c8a8f09aa1e5c3ec845f092206342114123803a2b2c34c81228d8b1c4485046998ace472a091c605003a2b2c07183b1076a048c36785230d3252bc27586c502a25554667848b0796008490082f70fc60aa422846c5803a2b2c2b491ca8d3312247ce43e387c62ada091c01d15961acc07183b1076a568436286eb0d2253e42d6869906360cac29b85230ad2048a362c3b1003a2b2c07195a10d4a36bc30291cb0dc21af627593788d4b35ac48181508c0b007456587870a763fea2ebc49f2981148e54a8a81151621dc54844a78366175a100ceeb1bba080475b446d9dd2080475a445b88b63cdc3908f2a88b71c943918f8088af2f1c57b8cf117a90cfe57e84bb169e253c5f44221864a0c9cac7421396de07045c2420584263b9a0cfc0891381048675381210402083c77341219bb208146e540359966252c59a401d84421a948e5819f063202dc22b86a30d260ec419f8859006a007426486a5281e0e14090933308da1cfc7088bd908b63202236c46d15fa2c2c5778b1b11622cda0cfc01d067e088435280a1076204840cf44578d4a0884912419f82a2115c67592290dea1cac291401d867e1a94a078221033e02841d883b50d7a129c241801d0475129e11086a5244a0ed41d880a1033e0884352940f067e1af4439868f0d1a129c2758605046610e40ef8e07103518161da86a509d60ec4050819f0442503c19f86bd2cc61814a518151009e4c2409746bd90e61b34a3a868f094e1af424144a7847608e40b293b91a6206da19fc2210d4a02841d897810c364fe420b85430aed048626482210d4a1bac0cf80a107621b34a3a885f286e1a3c34986c503c20ef40a88ceb2232129c11d8121096635fc2c6918b254215c4321881a8243132440486450aa6048419f85ef2d99129e10f88390c8a154c43f84a7111604869c7829b0241222e264833f0bde103a43fc4c9235a206c19f92c725e920e64048643235a15dc41c929e8d8b51d4349868f10be1b3426486eb046644943238871034215544048d208d7b078c3f288708d4b0ed427d868987621b7c2cb85eb076a21dc2214617976e5b942bb45c389ae5a6412a80b702e650240a842218cf619cc10a819f01420ec41da881f09f60e7411085c30dbe17ac43b85968b87170c35e86a50d1222c43624221899211ec1e584eb04422a4c4e0945b0246547430b422189d60f2c23d84c9274e4f6411096a326a21d6c6c3936d0dee367c670929305d636ca1cec6390c0618f443b85de833f19e41ce81a5042a067c1da8859265205ea43ec61d26d246742bc439d873a1ade35886b70b050e761ce80e3112e160a1ced225073a160a22bc45702a121ee4398fc08d231a449a3487582f6362a439c6911add21c66c1947490d71accae8943690b70afc7ce4859876a00aa2c1c5eb0b821b6a05ac2f7019e02d42c18fb490af11bcb2b484d8d9e12a417a82f91b7a4eb2385d47900362b2a0dac5dd0bca06d2373c4cb2792060c9ad86252509196e42683a9073e196a29ac3970e15123e08b935a86b34d6c08b84f10a6a34ca0c6c499091e06341ac4491915e22b444f88c109211b5684787a92111195602581588b7b5ea4a1f45b187260e3431d41d3a50a074c9ad84f1048a16c49708ebe8b63091487987bd27b5066e30d86d10d6a1ed40cd88ab2d4916be3d690908a7f5d449e244fd802a3444b8993e1048a10f440e91b12ec64fdc80797c72fb250fc27e93a710864e2c6b586f72b562b2c0a5892d0c021f2c15084392aaa06cc106870905a25f8c67d4535876a13148058fd089fb4f84bd184d1a3624b74bb144b1830e20749f08c492f8e12c20c3c187087b1b443ea4187830e4f84625418789a213f421e93e1155a00ac94281bb0a6a4f8458594a727c2503c45c8bf7249630bc61b83a30302061a29ac4bb2ec913f69f08c4c89a34f84624802b250a4d6c36884f12a5e188c21e93e109625fc430f972728ee2c2c55691032e75) (ReplayFast.packedGroup 6 0xd63d087a3215500763bb85ac80130f742244005803a0914002821507620ed49ad84f1022e046c0cf800923e100760028688801305e4acb881f01ee4b1c352892d02c5001601a8053281e00741da80050d9e1f5400480e310d63fec4fe87870ada0c6c193929d0ed6352c1f1967b2a265b34253400980120ed41d8940f00a60e1436787d50056014402fd20d1655014667880510b8232ea028cc41195221dc5c1400580120ed41d8801d281e014c01a80050f2a0e143678051029a1f5406480a700be3fec4fe831b07c611d4899405f80be11d413b833f0bde3ff433786188193014404b83b50762007400280c904421da4761422186360c9c469858d07c6216a064c051029a1b3c1d88035000a1e546d78ffb0b221e1c35e9142814f2f243cb8ba680a300143ca83b5281e014c01a86cf00a200241c285790cde175c0154051803a0ec41da8051063256840a884eb2a36206a02fcbd3178e2ea443b8b4480a3560ca888327062e122c24483e30536534c35e4009876200d40028795250a3afc83e935b022e05e427886d10faa00242b88d4b0cde483c30f845e801305e49428ebf20fa15ca002c6cf006a014c00e83b1076a04c400280090442029c7d1805f01921cb479a8d3d057a233c6ef805111ce052c4ea85d28193355c6a584a907c6541a053c01d07620ed41818131258e24b46a9860b25ea3e842c783190d4a392401b8595119e456c06480a71d02052cac184912a2108867bf8f7b02b74b1c49640519f46377c2b28f8c8013001401a805100123dfa028c3b50d9e0ec43ea802b006a04c4963892d0a464d6c74085f7029a240c2028f4708ae123c7c4400987620014029830302623e8c0048ddf029a052c0288097013a15b40ad887b004d002602f830305c63cd4193872d1f564a4c38e94d51e950016367803500a60ec418181310ec60a0c38b8349000a377c30887d50ae62edc7a5805b29aa348c2c382211e690016098814d00a2393400280091cc118466ab83b10262377c42882bd05d63cd47b88325062e0c8c29b95a08c17038c3528591806a00741da8ffb13fa0c6c19383e31f390d261d892c70ec61b3c01a8053281e0ed41c283030faa0d24015852326b617dc0a6840514d6115c2b7866f0b22000a22bc03500a6503c1d883b5070a269c22b45f7a81e014c01a83850af219bc2ebc475067d148e0a585730af21d6433792f886930ec43b18035003a0ed418c86a50692052c2b995832a2233b42484319803a0ed40a68319064a490c69d83e286930ec49d392c70d9e1f543e58763281e00741da86a502a2025c04e85231f3a122c24484c9057613ac8e281b106920be47c1452380a600741da8327062e1bc41f184770f523dba141c6cf006a00741d883b51a9a3dfc96393a70faa1f2c7c085231baa05340a589031c8a101473e8f4105060b2c16a8f2b09223d9a141c715006a014ca0783b5070a0c0c09882831e56164619384579ff6115a291c763006a0ec40408573134e1ea47be448f8b6e1c32202c58725ea09da171ca6b057b205c1718fa280bf163c2c88fab065a3932028c14b029a04c47268e8500a200dc2c880a71dda032402f884922b64ce44104051826205340a5806d1c9a3a1401b8591014e0324424915b23c2233c9698fa30aca467c7a5932d1f1900d615e86cf286e5d049c78405003a503c0d984c90bee480c0b3840908a601441d895c9003e04bc372869302e6014c1da838507c60c640a88081005613fc45f88c110d2218caa98034880f3bb47cc820b1ee1101615e8053281e00741d883b5080a101c367856b0916578402286e52e821bb42538f9d0dea025c15f440b8d1e3f72203c407099210140a682bd10e6052c7e0848f08160f34ae6448f808a48aa203c405057a011400e83b523961224203922b0575101e71f938e880b0ed402882bd00a607ec1d8801d080a38fc8e58489271e123c15d815119d65b5a202c48b03f50af6029940f003a0ed415e86750ad210140d9848b080d10162b48675057a0144029940f076a148c3678405128611d40154405803a013c50596cb2406182c2fb842702ce1cd48ab967b080a038c2eb978e8c17132400e83b12406572400f8167025e102419281508a4715a433a8051281e00741d883b50a46282c90195c9003e04bc0a8860586320f8a291c01d076a122433a83b10a461cd436794af0f95148e00e83b5091215a402982bd023e0aec248c31707c5123e07180db064a5b5c15d442388ea3472203d23512850d2627583dd1afa256a15ec01d281e101c2b4805100a60ec41da86750cde159c0fb8529057a038caea8150857b4e3cb6b854705761bd4253848b27da555215dc4c926e9048e20783cb0911014609182bb00a21b44122801d076a123c244848b0e8e13a426483cb009e516c20785850e6a1af49b686112cf5048e9ad83b5003a503c029814b057a046c24782bb00a20ec433a9285080e13c436882450846117c6a583490cde48d4aad94af23f6048c35086e319ea1d7caaa87091da1048e2c28de30dfe1dcc15f820d2aaa1c24091445f8da2091437c86f723f61614bac900e884713c43a385471a664b1c59642bd8da25d040fd95b525090aee29d801d076a0aec252848885770074a0797f1250a101c07185692f8e159c028805307620ed415e93a7100e1a94aaa82ba880f))) (q (ReplayFast.packedGroup 6 0xc4c01782f3127620a20e9d35b022e1b442d397810d6a09e414281d2867b03045048a1c867304845654337866e11c42358680866f180c2338640834f002c33f8685030a1b02005c00b034e17ea17cc7af1e210b061a3835f1b4a556a155c62b1f1d0a9ea07828084bf1b342058092847f1ebc86f419383261b4c21a8079223608fc94641cb8f9e3e920c9d233251e064c2bb419f89de51020c9c43504465d14b7681f72f52575a04dc09b083905d6155876908c240fc0cf9038814f0f2c26f86268137001492c809b09ca032204dc0a10136029c1a485050a56001426281750326055c07180cf000a04bc00c81cb06721dfc01493fe8397033c097807728d6038c06d8453000a1dd40e592c7054e57c439585710cf219cc3f0894d04bd0a9ea358005108215dc6f4867304bd072e0e595f12d921f3a0e5c45303964a7c4968d450582097c4a687e10fd619e46f6425f8c6618f42ef88110c72508c32941cbad920be20c9c00502b105d604d80a70a5600140ba814f19d647c4afa93970a4905d604d852b272e00147e6852523e1026e1a485050a56001412f84c505ea026c0c982a703960cf406d82a50dea4bbc40580db054a1bdc0678337048e006404884f502d618dc0ba4337800a1192153c005054e05620c9c2f5000a0cdc19c80cf01c61dfc9e8858d00524bbc048880b0f324bd427a81751bce1cc40c986790c39026e17a852b000a026a0dbc1b704650be62a3857284bf0d2426290f7136a0a040028d2506c6522406f852b19be1a3c346825f029e063c1ac8505045a087ca0682f9223201dc3238827258e483c40d43598502139494c4349868227e40dc433f89ca143c40a433189864bb218dc80723a9086603b940527e502d626480050a8a13bc10c82f52872491c05a80132a8e00140ab40138026209218cd28500e64d6a18bc38f0bd502ce05984b2862b13bc1f9863084bb13a46d291b303ca356204dd4fb0136051c78a4095812a0972180c81d04e50b8e2d5860d28050b067d787a10b5d09ce8918272857b2cfc0c28ade8513070c0e28b708427084c5b78c7e84e713841d9853f04630a241d9823104e65d54a2c881d27de1b3cb2d851929f210dc56582bd160a2bf4a3093cb2cb10af63c7817d1f623d447b28ebd05260b149e68f3a85130ecc1189755103a4fbc36794f90f1e33ec7d8410b8cf61bcc050810b02ad08c68f89755049a0ecc14484c50cc2495c14484c52eaa093413983b327964f347498525088a10dc118866d08d6250a144d75504e613841d98511086e10b4144829b0a4a28ac8e78e9285371cb494f428989c2145c12691df0ea24a9cafc82c10cc109cebaa83b32ec609348f88273097e512c263922316e61e3c3ed92090cc109cebb1829b08fa19b4baa84e107660a2433084c504e50a268f8824d08a60c0c1cf8291228a10ec35486db062a495a0d1c1a32a860b14144427385ea09cc0098091233614dc1e8920b06f50a6e1d997550a32421c14d881d23e21984148839f1fa50a6e1d98519103a5d541264293adea2f62146d2b317b10a0eb9f8f3126823ca2139c4e7282908f62738272844f110c23883a90bd604242cb86cb09fe0a4c45e86c321f65b54928869c821317ac07b85c90371040e0848103161908863d08f5e83df08447b441ab8f9e06cc4fa91f71d99069e0bf868283470a34819419fa41e352a0bcc3a701ef5ea4053881f01ee4a2c3ab84fb0f561b5c2788179048a1ff4834819f23861e74950964d05f23f0a0cfc0a709f61eac40f87fd08861b7c26a80f70f2a19840cf88d882f3029c2218385000a198425c81790d86207c27d87ab2f52443436f419fa75e22f20bcc0050cc24f9c0538215034e110c25f911f0db619b494281e5182e221c0f781792b2e0e1440f8cf125161aa43f185e122c6594c90f8572814f029c8f840c9800a44da053c0c926b64a14bd486d709c6067c10a823d0346029c26283590a221b740d58ebf0dde10e42438417014235c411041ab89c6067c10a86d7250a4d6c0d180a7047a0324bd492c7125a088415280430a49068e8bc8d6b1035029e0d1823d033e0854064839326b6045c94280a703ca278cae687db0735029e0d1819f042a03241c980a72a4219920d1c283033e08540648393250a06ec9ad97a90a163f3c6798fd1014e121c35384170d0e199432f80a1044e1b1c0d58de903461962141c19f042a5e8c2de93c4847b5ea411e8d77108603da11ec19f042a4a14bd486d709c608f450281eb1086513c9f68ebf0506354445b4283a6b64a142858fcf1fa21f9a11ec19f042a03249ad811709c61b5c94297a9048a13147e8851119e6354411e81e508560cc4ae69790847b5ea436b84870a8210520cfc0c90726138c36b819f014e1984002823d0ed235447ad423daf5203240cf80a70cc200141c98359082e5312110c0052ece5e420cfc4c326b6045c94297a90dae104487c8da508f21734002959702f20c049c592af1ec6475437b877b006a48648ab91990fb638aa064d7a90dbd029ebd486df06064d6c07c928503765ea436b84e3048a17ac36184d91546227445680a7098647c43b68461084a107c3eb83c32c02206a053c015097e17ac9ad80f90d861364551889b047a0e34bd48935042a09341e288530eda35e2029c39f249d01462c987b0806b00d485a87a92159) (q (ReplayFast.packedGroup 6 0x207419e8651033a0ecc002834b17ee13f45b0886d2ec651646218b0b0f06031435784c1069a31341c48aad28e219dc617825918950e266268bb10ed211dc6b18f6f1f4230bc23c92a8869b19a48de8671189630dc4d88aac86970674002886d0f1d0cf6375819c862f1bf418b90990c5e42a218bc62b0d890bb66e98f6b04123b8a155d2e3069a16b212ad3a126aa254c453422f8bca015a10ac4c128d106762c1819d042a001411780f70b2e09541d983b708fe47c415586c30eda22c4230869d1a863cfa155c66109864f1c8f880f70b2e17343b485eb0f2e0e344508879172606eca5488071f45095610a822f01ee165c0ce8e65097e1ab4002866109820e14015969f0556135c45e88bf11821b7c87d886923d209548f882ed0d86494434e8d990376400c3eb847328790bb6b4f88c123d222f487d8d9b0d3a13bc369881f290a53aa155c0050cc20c5c015422f842a0f3c00d802b0cda06741c284bf19de11c48f841a58e0e429a0cec6a9042a001411783b7033a089c0d2818b103e0bb433c853910f9067611783b7103e06743d58f76833b067410a422f842a0d0c1dc822f08fe0672117c343077203dc10a8005070a08bc15584530a1e0cf43f881f707150cf68df82ed8fb656da155c343045e0ee407b8005070a0aac1a5833d27be0bb429c93a10ad61f6c3c796fe867b00141c280f706860ee411782ab0696350c19e434b81ee18ec31c93e30bbd0cf63e08f9d2a2200140a689832bf61f6caa442ed8bba001410a83b909865afc11793df0cd613943698d4b0f925acc3968d5f0e4e5c0425691f10fb65bfc0a5814d00650aae3f881f705561f041c542ab83ee1fc43198cff0cad08be10a83b9098603dc00285cd08f2137cb5f822f05560bb4a9b95d302ee15ca176c21501ee0ee400284c308f25afc11782ab24fa17345db94ff0ae50aae1dc9301042908be1e593a106962242111d51327be490a0e5c4b9129d062e04a8545103a08bc3758544813317d42fc4095814213dc02880950a8a088c11782290132065c2c88453250a2dfc0c5847b0fca072a0c5cb7515de134c51080bf170d026605084f700a21514111822f135a0264003818b250a1b3cba081cb08f60e243ec87ef16824dac5b6409984464a1411782ed119a10a404c80a1013e13dc02880950a8a088c11783e1241e56ac24186cf286e1e2419e82ab100e20241ef84ad22320bd498b934f0722455c2198f6088530924123861487bf13242598fc31cbe0ee421487028557132436789ad1b220f7c8ab82ab109a164c2778391077210ca2c9d29510310cf6079833c87c3164c23d80a1135a01442a28223045e489491686b107c1164e117856f09ef01442a28223045e08a405085650ad6102cbb689ad02024aa4961847b27f2172c1f0cb4705573e6c1558eee85db157c2b2898e83173e543168ee880a3028402889ad012a151411780810d9e062c50994370a56299c25d84d708a61abc51983a909ee22f445f88c3118243ec434889323d2366c6cc825514ae11ec528876905da0f843ff418b8a8a08bc36794370316114c1178545012a169c36794370b25014604a854508a601442ca85a7964a212c5984595832e062c0cb859389ae47ac05f88bd21f652c46574051814228cc2c980a1045e088c2a282290b22065c36684530a56299c26b84bb075213dc46091e9118620dc45f886926e2252c3b483a900a229c453787950f2e553ca3d8a468b27028404a8a128b231ac4a5586cd0abe102c32344a1990642f204ac545050208a435a85010942481411780cd081602521ccc39914520e4c521439987560e645d34545868202840dc45418ad6187222fd04520d60b147fc4411800a117a202c40508210de68be8378814f11e405344bd8ce221c2029c4bd00a500262758008835306a42e240578da6015a011c4cd004514de09d884689e707fc91a419b831e066a0bdc4f302f50e361c68938830f061c07b4535800a279a295c02b14c113f627e80f6896312c407b445d88ce11745d945238d6a48140208898835f00640d74521a89a2e4a28bc7f50a69089e336822723e1142e675843b036109461288f6e877f418c3d4906087730ee400283be8a0b376c09d8e8089f741743d3909e82031484bb740ff95561a8207ec0fd02022cf207ec0fd01fe2eaa19ec78f067a065472544d9a7362a7a1e9c3d30fbe4724a4a858103e112a64209624892b1bb404744919c261e8c70b448f8ec201f43669162827b04f47a9442d80da541493081f483f708ec0fd8aca809b0014026842d20a50ce6119833888d700141de924702a90976245825d0911104685687a720c10dce20887af06e511963d78f6088bf0ef482b445781620552222c7610eaa15ca21dc01f003204ba216c00501b64624675442b800a50a2081c10307521c22202c7af080910963b484772165108e70b82c92059105620a8f5d083f1ebc7d044158f521eb47ad441195623d6a202c7a320c90de691992f906f10f3e1a081b901ee165c00283b3078b19842f593e30dbd040e0ff8102878715ac2a380e102b10ed626b88648763258419d43a7874e11dc239846115710e9e211967e8737219c7ec43738f463d7a1b1c17d10ad0d664368aca86930dcc7b2431389aa0f3c8a742039a021254101431192c612046e942f3877e125c1e042798622) (ReplayFast.packedGroup 6 0x52c5ad8203170d052e2a58aee8223050c08e854b15de06740a180510a960e146788b910cea04420a1c11d00a200141c2853908ea5a244a7411d870a01440a1811d0a7211d40e5411d828604740288033000a0e140a58bf908ea05465f796d482970e14028814308de052c01980051821052e25b894e8287152c0028b5b023a152c5b5819d000a152c0a1877f032a0384a3b82e302e611620a1c19d0a720474002854b00a211d435a81ff0066122c5a7815d03ba1da47f695931fd504762a5811d00360e4208ec19d030605cc02889a90a71041675881ef1f0d0146082819d0cf60142032cbcb179a2bd412c8bb480a300cc015805100ca047426b81050ca223f4a3e8a9d06ba2302028c065023a135c082865100a200141c28a8908e61da44018933118e13e425a859f2d1101960028aa50fae047426b81050ca206741c284b915a21b2c1c7969f155a22f446190fb106e2a746d4826f26d651bc3e2871b0f021b3c8d3806506ce499c2db85611e8504762a58a868223472c0ce4105833a472c028cacb00a206240f0811103ae06740028105029a15e402580f5003e04740f19329036d047608281d7000a04440a68579009603d405585772db605242c184e726c248cc1c1410580660ee40ce887303ae00cc002810502a2062c26781c8820b04440eb800502960db42bc8577020a047450885471ffa0d2a08ec1d703c607f2082c11d0232052c002814307b6041492341c989ce054438783572b3104460eb8111000a5b6c0a681490066067437583b909ce0724a5181e31ffa201c25e41c98aba1cac0258fe525264b4407a411180660ee4050815102320db408e8ffd2946044439580270286151a088c0330772075c0508151023a0d7c27394a3009e149c0198005099e04442c8418995960284565805108f6078411c81fb2212078c0ef8189246606842bb8e572945062623d819d0472077c0fd94050342075401986eb0772139c92382fb1062465a028cacb039a06240ce80510e1600cc241405183120674565803303921b3405094750d260144099c3b9090613bc8d3882f020f155483e82330a660faa028c19d28ea014400297d90d26102c05084530a9600cc1c28795101a0d440c983b906c2120c1fa802b0f1e0a3409987632d12041c27c959d118501460ce94750d46114c2a58033000a0e1429c81950a865a2427f88bd117e43ec43480510b85024e36692d901265db20e4c1891596001405081c90dea0fbc12f857087df072437a80a1000a1cac12f8576839300cc2a5819d01420fbc0e486ed0b2348940ce43ef801e00347178233280a120a1a5c6f504bf458c97c834a816702cc3504189959602840c441fd82f614e20f0cacb039b19ec0ce4189833a2b2c33d8acb031207340ebc0c30339073611c854b03f605940fe8073000a06640a841899596073401983b9033a19c436693290312102c43984ef014208e40fd859103ae4ee46a5872b02a215c41b68643234d07360198acb07720674338885f039a052c0a6959910e61c3a0e6c0330772067433881fb04720784a0282fb0492217c0d092470d9a0014375825f09de0e0c0e68807137e1e3c14983ee8b2308e40fd857902ca280a2c5d18f2ab603d22c1c0330771153636884e924be46cc0f289e28a9700ccbd483b88a872c143c18b2a8a7300cc015452182fe0604571417d966a05f427bcc6f02fe2c5226cc0332719110e20e8443044e0674928817b08f6207c8f883a92ca90d8e1b1869c89a716049e944c181ee165c0e086c2834f1f3c0d381b30fc23ae2234c6dd12aa150a12ed365096105d65688175031b1724503417582ea2adc565866d10da5ea401597f115a22ab4234935b09aa152c1cb879701f222f445f818d220e228c91b8aa50b7e29fc437867515ad05d6565866d08da281c2528abf0cda1b9c53f8175154a1304565886d2f5200ac5688aad22060e5c9ad89e90f2e162a0bac66d1596065c565866d02ea2afc25284d282eb13242698adb0fb2104c1ac866d0dae13c4bd497f3155a24d4aad825d02ea2a72269ca0708db17245684433abaa055a1acc3590cd908fe3d6823e88534e6c26c8aa687c30bd4273911325010f7e2b185612aa90f3e24f92c0876f16d42db8ea287673d643148f56866f0cdcae743b1876216aa1c6c3ab07190e968958f730fe63e6a1c6c3ad17a10e2e1d68d8a86ab0eac1d283ad173d0cf646888fb0ccd0bc696d8550842b018c2db815b0a9904a6095812900e65c4a0adc8e50ba5017e40f8fe280a702d40dc4033833a21b401981bb067a00141d98053183232bc290838c80a7014c00287830715014e02f815b07660a3401981bb067a06741c28769076e247448f90fb220e22a444a8b932ec646c43eb879506aa0f3c178821500a632041338c64879f001461043b7833a0e148d887950f610ece27e8391970e17045c6438b8b82308202fc19d28b2017a019c19d103a00ca0adc81d033900ce0ce945300660e1419e84fd169e00140ad8ba4871317045ec415b85e24cdc5f04033833a0ecc1c486cf2fb21bac33a91230d221ba434786b50ed2056c0a6814b258e1344133938903661de499e803282b7067489186eb0cea5f640ce83b30d9e53e456586cf0dd21ad40ad84d11c62099c0d9846c871346c40ce434d9ee2377c1038eec86975b6c0a8433d833a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c77d82c523e109061a084c1037108e6063856d0ad61594ac982230a8a0d040dc800504721f6c7ae42398456139408483410372001480e8d971a96191c39487f106b24d2ca6f8f0684570d040dc8005103e1eac244906883b3207c32d81d88447031c2a2822702120d040dc8231078a165a063c0c723e107f61118f2703fa4082111c97505ca0a1a101c58d254d07f616382df1bf1031e1a081b9000a031c40f82031e7a37440fe82c9067e3c9c405872d1ebe1dac109858d0f423d72109c00502b2038c95e42038406373c1628dcd0e5a24b4102c7a71bbd080e16d82cf1e4a1cb449687a71e95031e1a081b9000a031a0fecf3d1ea60b4c6e841ef800a055a0f0c8b72bfa37fa0efcdf1059e3f2a0eec5b50b6e41946b58e9a83b30d040dc80051ec9075e81182c91c19011600280450ca9074e24380c8839b11bc23186d8839702041768207040906fe3c787db1f59056e0ad90d6816302c405488a6837b1cc487541a98bca5db20cdc249048e009a0c4c355056229020bcc1e32439059626d8da6823b12dc430886311462304a2340ff83124f4a07bc28f08850366221848280a300140ac80d902ae08cc3da807700a1039e03b857281ab537c14a8ad8819b0014783892d0e4e1eb478e40b3903a4faa017c0b301fd005600a80f7083a005601780cd050200bc35d80150a0223fc9e480d50a39005601780cd037a1b4435d8015093e128c13f84cb2a5e46cc0b280e71202257cb0f81e70e3e166c0e6848106f215cc1d395f119ca3d4c08e8f7282cb132c017933b093e1b448d98165035209fc25180cd037a43dc35d8015032e06fa066c00501c2167c31a828528ee056424f879300821762017c02f02f20a9c36886b503b2066c902850101b20334200826082f300bc07b8280805f04243738acb002a00bc098838d02f2072c24081cd09e63d4a0e6c01505e5072e565802f02f204c40de8015071a26840ee4179868200be0e98acb002a00bc0bc8005066e037c92080d92f52001400a81cd12be020424081df1ea505e601781d3002a05e407281e082f306e435a81d312be05e4ae181cb2436269413f86b9243a14020bcc51f037100be0e9801503ae05e40dc802f145207bc0fe8497072e28920fec38724365f0a0f7c01502f2074c0eb81b9005e28a407283a3144500be05b801505b60b940f780e5005d07be17282db12be12047b695f51e5105e60eb808103a6005406f80d9248205e435a895f090207bc06c895f2f52088c06686b50da2037c565849f04b634cc6459105052608320f7c63f0a0105e6bd4817883af074c56581d701be5ea40e681798a2e05e20e6c0df24820364bd480150d6a257c0e684811ba6077e111845d0f75075e5658015037206f40eb84cd13420c4451387ba83af06e40de878f2fa637720e9c1df03ae43d40e98acb002a1e3cbe9848b09e63dba0f0c3c12689077e0eb90f503a606f45658015071a07761e0878f1ba23d74043829283af10740e9c0f7000a481435a86d12d4a045c9e4849f07e217620e6c68b04fe16cc3a5850083971ad436882708353465430481a8837f16ac2d4857f17824d642b983c122a106f60de806d133a549c90241bd8da216cc8d9806b093e54b20bcc01502f106761d4839883131acc2a7414da4ea435a0a4c5a12ae5050e0028158823b0e2c8fb4111816a1324002959f02b20554999806b05ee0444951812e82231324002959f26660bdc0ac83cb09d6516c367833b02221d1c1f690bb0e5e156435e4111800a1324acf933305ee05640aa806b016a04ba062cb7b038231da03fc67b216e15c2028c5710aee1cac1e14033a8b21ad46928005005630ac1d18033196a1e3c3c18f5c80671ad46928c2b28b200ac25c8033172a1b3c00280e128ee006ca1b815902e61944115898d01020ed456d403383a64d6c07c86e728b21ad469281310a5626342588397249647bc45e9107185613545518cbc800b001444b819c805f122cb184005806600ac002854b022203145ca4005833a06240179253029a052405b84cb02961ad46c4801b00a2090c0a180c50222152c01980050262047461583b902e619441c284b90ba222fc460889510c6085c10d81bd038206ec25c834300aa0f641c281bf056e50ec0b0807f07f60ffc91385610ab6116c177830d2b961ea41298f46837f07fc2448213137639ec3c185c104f100be01780c5022231c2017c1cd0396135c028819d03121ad40a1865103fe00cc0028385026206042339323117e230444a88a311d2218c10b821b037e05742458f29005e0a44046883f0bfe0f948aa8afb0932558cae541cd818a04440028c2a839703140888cc28313062429c80c5022201442a5838503962e445a5847119dd072e29c84d70312014408880c5070a04741208cc2831304440628b36828703140888cc303ae14e40a180c5022201441c28cef166d03160c48033026214ac0ce86b300a2152c002838507221ad4b4486b10d661a8cb4f88bf10d203149069158818b3f6406241c9995e1e0c6104189833a1b340c486e4836f198c64b41238246122a062c257184e0314659414380a211dc0a141898cde06720a5c6b52705050e028847508a604440ff803307720e9c2798bcd09ce0f2c3f294e71ff9047623a8050822300cc098852b02860474028854b000a0e1423a8111032a) (q (ReplayFast.packedGroup 6 0x38c0d68aa10f4e1eb47bf8ddf1f5600c40009269107e3ecc8aa872123c506b600281ad1ebd024656580d30ace0d642b6800502ae2b2c07180910b0e0ddc10981af036b2a8454483a3152106be00281311e4e3d546e891a51e79024604881af1596159c07b41af80162b2c2c3800501a60d640668f5f239606b600281310ada15846e88f5700ba069e2da874502b5063e005869901ed05e63d1958c829f383c6fc814580d21d3415a40f780161acc3a781d121da1e7206cc005253a0df2069c00b000a05642b6856b10d5033656580e30851024600591cb1595013600586b5099a14040058091099a0bd402684e71f064c12026c091009a4a34380829c8123002ca07828101b233dc011804d056e2abc240807900fa024426682430cea26b407b83168123002c26686b50a02002c026940f0502034c006807d00f233dc0da86692ed90136005940f050208dc005940f050201340118485155e037c06684cd092e090c367809105da13d40fb96411af645d2084d41d001503dea2a809081bf002ca0782810cea036467b80d38016133417a86b509de09947c180d2819b002ca078281099a1ad4066867519821402066c00b009a503c14084cd019a037ca96806b00e2002ca07828100460134240800b0046503c4d68281099a090ca3186cf012206b45578807062d0396038936081bf002c35a808e81b3002c266941c819b002ca078281099a125c35a97bd2a45030e2e08a2c809b002c26686b5009a140205dc57b05c20b1c780404d8016013407290f4809b43dc026405f99ca002a026c00b281e0a04565804d243a017c04dc6750015017e061800a80a74eb4005404d8016008ca0782810916090c27384cd0d6a113422383e1009a1c0c403880f0dd1013600584cd0d6a099401184f3281e0a04245868b0cea0bb2011d4590017033404d81ff02120d040dc8023097e089c11886df0016165c26e805301360d8c126400b801603347fe86d3068206e404d81ff044e08c402992c7295e1f32005c023019a0d040dc809b03fe089c1188ffd00161f9436980bb098a014c002804d035e565489781e9258e0ef497a8df6809b008c00585eb0b8256a436d400b80a6026c0ff805f068206e400281b30f9e1f840058ed90f5e3b1a011c0cd09d6014c05d809b03fe04241a081b9000a133406f80d904625eb4b9086df0b8e008cb3293fb095a03dc3f28ffd22621274026817881ef0d0402987e1013607fc08481b9000a488433e94df20f63c7c1c9884f0ca503660668053013607fc40f925101b21f3c3f0867d29be436206cc3410372599405d40cd80a6026c0ff81cd019a1214a7240cd89ca026c0ff80bb00a60d040e981b88193202c18d405380a647c43b480c907261b7a064c05f068206e40028f5a80a702ec1a080528177198405d91f0818f48cc2b940bb80be0d040dc800529d1026e336809b01760d040dc8005018e3994b1780e121ee0324066814f00be0d040dc80050cb60a7c6b58de923e103361a081b928ee063c87b80e10d7656644b788430a9d032605d83410372031c7328cd901360322063c09b00be0d040dc8005018e03343ed878f103e423c87287a521bd033606380bb01360d040dc8cdf2cca032602f83410372001440f87e10f9e09b487187a521d1031e05d834103720014063948919be133406f8e5513c24b1c37f8826818f0d043c787db013606e400281cf0cb6026e05d83410372512c565800524b20d0405d81b928962b2c04d8d0f0f9e1f840df40bb8cda0d040dc80050176496405d809b0cc2093406383410372001492b91f0818f02ec1a081b9018e08c404d805f000a47c4b6e8e930a49031e05d83410dbe026c2d881b900be0014a6291f08177076449084430176207c3e8805f01b242ca05dc3410372207c05a805f02120d040dc8005073a1ff4aa2405f868206e4063805f2bda2e640f7405f80be0d040dc8005018e1d5411896f92dca055a02fc227018e1d541a081b90192017c118919d254e02ec23d80cd29120362066c3410372207c002865b04da423ca7687da8177032402f8341037208c407b834103720324063805f0462207c93d8545000a05148f890691fe60b6c713405f8a8a03240638755068206e4002805f09b2273c23e82bf27da006400680ba80bf0d040dc881f018e49ec2a280c903fe1d540028bb727da1dac3fe8f0b0e56017c70e907720e247c416f8ef520d210dc84a40c9868206e400280c7173257b40ab40c7819a031c0848341037200140d3835b00861cb42648223013643e427280c9253e24b43b58d4b07d24ddc4bf8097256e1a540fb90010965069e06681a70456110c063834103720334115809d098a025c2088231000a1b7c084843b068a1d3c826422b819a088c04d84c5018e04241a081b9000a1394064856d090e159404e8097082208ac36985e51aa2191c322917325864fca115c10906b21fc40fb8ee7269e537a111c0c70a8a089a0d3c3410372001426680df21ee344a066c223018e15149e08109068206e400280970ada03340fb917522e608e411584e50da6352c39485410482121cbd681a68483130c2074239a3e20e7c33040d5a4ea1542066c2390cb6031c2b68341037215ac2b29593044615149e0810909ca090480e8d971a96191c394920f0fe24d2c40d80d50199090656587db0482) (ReplayFast.packedGroup 6 0x106c546403b80764c1c46888d511f620cc33390a3201a412c16389fa820f1c9438e901480c30984030855f03163da2030c56b0abe3e243fd823f0456157c2b590c7054e270c3fb90c880b703b407980ad06b50166099875326be217409985550ea64a3411582710d2604cc2b2855d0ea6016c3b5919d0e2601841dc951309de041c02c8f371bc20b247a6405980b2376409b8f2e80c308fc11582a703a6013c31181ff03fa37b44a6806127e6043479381d7007a17c419e9306821b04340c4405b826615942ae875303be0e1411f822b054e074c02781ff0ed6467402d82930f8601849f9405b9bba3df47a48f9700b63eb20efc22b2f02074c1388693026615942ae875304c2077c002919d077213bc98b91250c86001c1d2845300c202645c88bcb145e0ff45ed41df83fe46747aa8dd11e7a3d647b0805b80b64eaa086c22d0342077c086422d835e3d542c78f5c845340ac1648e14843f16e469e41df85b60b141838dfd0b1e30620d0c1df05b60b147014191867609dc1848c18826708ac11f830d0c8a3f541158133032256bc0c58570832308fc115830d0c8a074c42f804f05fe18542b84133845608fc0d0830d0c8e08742b8872b066d02ae03e82492251013e138807d040609c413080ab009e08ac2bc8229043a0d2c981822b125d02ae055826104e201f42f740ab8156062c115823504e201f413081bd040615bc3218394815708ac138807d04c208cc11d81e301564e3c39881330aee190c0c882610bde4bd4b47959a832309c4115807d0f1e1cc413091a3271e074c241850f098a3dd2099c0ab0e6208ac186823f0aba4b5a055c22b04e201f41018578809f013c8c54061843e08fc116830d0c8e1554138869306960a9c0d0819107f6202403083eb22321e3a052c6f30152055a030c21f047e08b418686470aaa5014052847b012606440d0847f04e21a4c1a582a704520d44404813307d6041c88c80af0156055c7eb83872fa63854845902b1e4e3a7c1648060871f001498b40b1800a0f02005c0b1001502ce059800a8223044400540338066002a0a5c14b0015024e049800a80ff01fc005425584aa002a1c5d35d00150e0ebb8800a825304a40054379a396002a1bac48f0015065e0cb800a86c7148c005435d885a002a1add35500150d5eb81800a86ab21b400543018602002a085c10b001509ce139800a869712f40054341908a002a19fc86b00150cde24a800a86375f6400543178d22002a188c84d00150c36205800a85f748a400542f790e6002a179c43d00150bbe268800a85db1b9c00541838306002a172d16700150b8e1f6800a857f5fc400542b18956002a153d4370015023e047800a853f500c005429d92e6002a14ad7cb00150a4630d800a851f5d8c005428daf8e002a143d3e500150a16b89800a84ff33d40054279a8f2002a138d475001509be48d800a84db48940054265a81e002a130d3290015097e93b800a84bb1bb4005425984fe002a12bd2170015094e3ea800a84a346c4005424d914e002a11fc6cd001508e6370800a846f19a4005422f8cee002a115c6710015089e337800a844719ec00541f18da2002a0ecc81d0015074e375800a837f1ba400541b58dca002a089c6e30015033635a800a80fb1acc0054079846a062c119400180162b2c0cb8adb00162b2c8e58001000a14b40058acb000200141b98113032e067c0e680cd100e001c31781cf00160014565800106e6065c0cf81cd100e001c3a480790ab2499c034807d0fd2119203ec00b159600040028373036a065c0cf81cd0b0e04c47ad815b0b6e01f4aea8e80836b1294005411380160014565800106e6065c0cf81cd06b2054ca7c8807000e18bc0e781f709620e9c24493651ea503360058acb032e0d64000800506e6024408980cd02a653e44038007033e073431781cf04ba07da0cfc0050ac603fe0e38156819b002c0028acb000202441ac854d0a5a01f406680fe8227002c0028acb000202441ac940301c606d203ec001159600141b9811307a2139c1ac91d300f2201c224848b222606d203cc00b00022b2c359800500fa19bc1ac9233033e06fc370837323a61d6c4038007039a074c2a6809103b218bc0e780792302110421a81f504a205b4a59879d29de12cc91e84c9036907661ac8ac507522a620e9c00b000a2b2c000807d0cde48cc0df81cd06e6201c003875b23a61b84359850325420554089859d0d4205b40e7862f15b5073e77487af1dc1073646e8f88837f00040dcc0050a5906b691e848b0809067e000819e835308fc36a419f800a0dcc3ad88850c9d054e367800a80fb0004002807d06e505260cf800a80fb01f404b809d00022b2c3ad91312b0a25bc0138149045e45720a4c07d012e561404e8acb226225bc01383d1048e08c41ba83710eb614ec2af8edf096605241f9800b048e1f742f383d50d9e002c5658001000a5c0c21385310a6a417c3d687af15423ebc86590cd0c522a6200ec00b0eb61acc92a801d0615052600581f1035101f6005800115961acc2bc85770a7a14ec2478761246601f4686815302920f4cac2414980161acc309830b0eee05242d64153801648cc247800115961acc00284a90b4616640a98a4f248e3ff48af40919eba1ea47ad400180162b2c8e5800b01222b2c2c381310ada19d42b3835901a6))) (q (ReplayFast.packedGroup 6 0x12a2065c07d0195042e03e87530aba1cb418580cb8afe43b44a9824c80a3042c0288005024e038c06590090abe0cfa093c2f704a9032e0288047000a042c07183b10f0a1d846ff82f70195014608583550a9201f40bd80710abe010cb22803b04ae48cc07291630dea0a8c0668051033a0df4005812682f7042c2bc97390a7614f46ff8da11b020a7a0aec3070069042e1aa85630ab6089c9198dff000a0f04066c3272d75032e12a80710abe0ac4b2240b78a1e06fa052cde913361ebc41d4017848e032c283801681430284b6f8f2705be0b8470940a1814237ac79382e91fd502860508e2105ba382a050c2db2be502561008023073a06cc55b817d03b23af203fc94d00fe248c8fb407f8a4a01fc0ae82e480ff080c953842b03d501e60d9806585a21c2475c402185ea333401040619dc208247ac4059808e08cc14d40578766001a028c223073a15e404a856f0a9200ec4c7905e808f088c050800502ae1bcc02385770af22ee411780cd016e0294186839d04da01f49c796d700a2016402b923310ea05ec032405984460e74136807d00a2120c08540518446001437980a102ae011c2bb8579177208bc06680a501ea5b5c9c791a30431011e1118061044601fc03c80a100a20014379804706f20bfa023c0590446028403f8079000a1bcc023815701c642dc72c405980fe042c1ce834b00b20e8203fc10b073a01fc0f18059090501fe1c98223021601fc23d8279000a1bcc05081570c4a09b403e827b040638bc0cc93f31a16396203fc0a1000a055c039810b014a0e7424181d5004e011403f43c3877213bc11a43bd83e25d5a1dac07d074b054c0df439d84460b921c9c3930e5208bc3e54399854e0a6a1cac045115504a603e8382815f0014057835f02510e4e37c95b88723444c0c4422f8d6e08bc136410b800a042a144c289190900ce01989ac870f0be478243858ada0a9a059c4c501650d466b58156869f40d482e82cf1c3d0d3604d91a2853b03d4b6d9192819b0334070808f05390d2613f8e3300a50cf697f918b22b90a461f581b284f70014379822301420294148827b06770114a5142938526001a184d01d03690c1e239846114a50bfe0798047000a029407a429d9c724be214dc29b14ce1724657429b8b82173c5374293aeb63b8213bc17f15c509ce12282430c1d03f627480fd236509c62f492b084cb138c0fb417d89ee0f640c0817c823f026c11c81130456089c11195c9023e545212dc58d0ed508ee69e914926a501d603a8126846b0f0438283b884274ecc9ad41918e5a0642100c1d9026d06462d5819082cf088c04d816702ba15b43e782010f5200143d6908484030b440008477040200140ec834884030b44002848b1b160ea41df415d844600040b38227013600140a181570402084c0d98047069e0334019826501c200540ae87ad1e4e0a4c0ca82c903863bf46b587a11e11084e002822302ce084c245923d0f5a3d4a109c201028600140ab80a9044600040b3822709fa1eb48dd81f704620aa2100c22302ce080400287ad03b23872100c005091648f43d68e0a82cf059c100402d826215840164201800a3d720b3cfb10402088c04d8cf70366084c0a1851b02ce05a412d80e1019a355411c81d9046a1214275802e846b088c04d82010366084c0a180e1000a055c6aa823919ee146c0b480cd0d42378c1158227008e0d3c3d3834c84030804115420d8a7616aa100c2010426088c245820c8403084c1138223000a076427e820104e610ca115c2230001084e04d856d0f9e107c10982d1000a515a109c00521b900b67c5822b042600b2045d2bd29e100b6016858701160004119c22306f1022e41f91550466159c7be8d3d1e6500b602e802d02e60014046823b011508ae7c5805d005a05cc002822b159608d4046823b9eba080410682cf251e3d2211acacb0466089c0b98005107a04b40a181571eba0804106928f0f4e3d247d582cf1a6e378c9488343082657540f8827519160334089858b1aee2542119c1732bb108ae00282230de615c4395804b05f5089625d8b36843b122c6be848883bf4bcc61d41378136074a099c2250d4249bc0b6810d86ba22ac0bb41079a4e24fc02080fd89d207944a340659bea0192061c005220a115ca46409f8f461ebc8374093a0d61e9c86240618d6e09b2012c69b279e0092027c4a1009e18a43158f1a809f249c78b403b80c200ec11582f7009e0d6c0508769020e173c061403b80c200ec7bd822b061a08fc049856505361912049c565045608fc186806104c2062c3228647212e3fd48bc97b3043a410c85f840d058e0b4201dc22b047e01841868261031600ec2b286452f663e1c7b487f91f1d00ee01d822b0ade027c11f81b50d260bdc027835b04c2062c0508093053a08d4579864301fa0e5439b90070fa650ac9df40fd85ee04ac09980fd021a299a099c3bb064a3f0207ece8101fa0eac0484093845600ec9c3818b125d00ee01d81e30fca0d2a01dc04f045615bc17b835b03a60c340c580a1012600ec32181df026604dc81d8fc91df2163c20c8a670b9231f20efc807006904de09982c72076201c3d090508267041c086c58f1f41041e53385c917a500ee115830d0126013c083823f036a062c31181ff1b0608740868eb50be600ea086d0a3201a412c86890cd058e) (q (ReplayFast.packedGroup 6 0x964add86be809f001412281550b5609d41824043821a4aaa001c37900fa0e94027800b0006201c0ec83b906e5000e0058043032e000c4d680592bae05dc005803b00fa09bc0ce8292808707641dc400380b2065c2b4804f001600ec2c38131000a01c4a7f83b5100e014434584a912a6010c0014071876a0d540384043812634f446788e70ba6010c0bc8e9d0b76420a038c00b0ad20144002804f0122016404b850701c608e40028017001601f42d289530b3a07acb7c86a100e222da028c00509a60932027c56d06f1010e74782c51d323a5c2dd9048801701f40478043269a0164345800b000a399c29e824d00d6188414a90fd2c8a0d7c1b6804309da0054122804f077a591c18b8ebf087e4c0c259840d0a1a0cac26740438016001402c957d06aa01640058005008615a42b6804f00a200fc73a80b1019a3e72028c0430ad2093418b8059001600142b485ab1306014c2b6809b009e575c1b180b10b4a55a43c2832b1f3a103415c83d722fd010e0058005008615ac02880750b5602c43c281150eaa0f0a03ac00500fa4c2c184405180b215ac0058005075e138417b824d06b600fcabd872711a6045473a84c70e0607ac12740438076002c0278059000a575c0bb856f1e1e39d429d89ad0086260c6d0829e809f002c02880750162014403e825700b2002c03d8197009d01ee00296491249013e02c800b000a575c0bb805100ea01ec01d804f06d6240c403821c809f001403a89ad0606161c04f856b019a1224245800309ce0f6411d8235119a013a04fc075000a3c3c73a83c280f701440e940758a1e074a028c00b00fa01440a980b680a30164005856900a2014e34f8a6306b5014624584890796139c88880b08017002c2b48378801f5784a1c93a0801701f413780530076016407d856f044e01f4005901d0b5600fc3459527269a39d41be807b001e042c11e400f89120e9c1df89ad071a27dc17c400b80a600ec02c80fb0686003c03780750d1601ac00580512c8a13b40ed88b70912104c05184a307f20dec2c381891e4e027c69e88cb025a0314165902f1292201c3f49030818b038483940a38076016407d856f001e014c03a806b2c8a22dc310809b024e048a03ac059007603ec2b7800f00de014c04d83cf00ea12241e580c5014642ec093c72f0f95031602c80fb001e01d4244837d00de01f403d8161100e203c0df4075801e0df402c80fb116e1ccc1f9406f89160782007c8d30076016407d856f044e014c4d6800f00ea016401d80fb0ade014c037848b044e5914b9f800280eb01bc310964500ea10344b8872f2f9e526471b4075919a122421a911303120a4a007c05900a601bca93824d0d2e39d400786212c8a03ec03a8d6b06de0314093848905720b0a093c40d29921932062c0590359014e1aa803b00b203ec2b782272f52014c09383a7091207dc0008387106a0312093c05900a603ec1d384892861014e02c8097002e25bcae6809d01f6139c11883d100a60c14048c091075200aa029c05901f6014c8ef40e1828a40a204fc09f08bd014e01d805901f615bc115807d00a623340a981bf100e049a029c03b00b203ec2b7809702c6089c345800301c2038c4b795cd07a208c42738017013a01f42c3814906e212cc0a983f300a6133c1ec81690b3a04cc09881cf000e0734033874902b616dc73e8e79073e08ea0b4c73b0a625cfa0b1c05901f6058c0a4837702a9058e00088cd024e201c212412788ee1012085c807037d03ee2b580fb07e6042c1be8b990eaa139c1bf410b8d16093434b838481f71c9c80e83848177054c6a5405180164402021c57b00860b8416a8fc701f63f12021c04301760b1c825862b208d010e80690050c563be201dc0510076042c021824d13fa1a5c09382f70ec201f4111856307be058c244848b014a02c488983b8824f00ec12686970b56042c021807d0f0a049c19f856307be05c40b1c0b70149049e0cb9232813f0b2c8114093813e024a085c7530aba4a9c2d54071891205b40b4904f024500ee08580710076010c0588163024e089c91980a4824f01c4021803b0216049a0b8c0b10149058e2b1812781620a9c1ba91de821701c401d810b0abe158c153819704c64072085c0710086042c0ec82272466058a085c0710086074c15383752aaa143c05240718ea61dac2b0855d0e4e049a01dc05100761d4c3c28561024d00ee02880e30086152408580710ac6549c0c5803b246622dc1968127a03a0a9a085c051008601f42bc82272466042c80e9555199e088c05280b70c09042e19680a4819701f418587852e1d010e02180518ab60de2021c10b00a2049c37a85530aae1ecc0bd877f12a612bc126869b0b02032c2bc818b0086028c9df95cd2bfa0afc1e681712a6a10c40fb40cb8dea154c2ab817b0f661d740658223033254320eac6bd091106664a9824d0b021a6c3bf84af051e122c24482992a6a10c499e802682f71ecc03e85ab203a0d6c6cb8049036a220c2c082a50546088c01383e9105a05c421882650911049e065810b00a201f418587330b5640741ad832f0d3e06d41118563044e458c97c8127246605eca5f8881142d05ee39985ab065e05ea093c07d02160144065830b0e6616ac80e81b5044e4be48b18563065e049c0bdd65f07f607bc084969c824f1ccc06580cd0f3a) (ReplayFast.packedGroup 6 0x66027856706aa002c010805900121224021800309d602ec393805d003a03dc0298f2704521e8400c405d886e001a027c22706aa26b402c8009091612241e585670016008401d87d702a613aca8c881b01ee4db400e8189251e0a4a021c72d0ace1dac021970d019a07ac6b440438e5a1dac3a8805d0086013c147800880871cb43b5875124f6159c02e800312a6050c2578043051e00740ce405d8efe0174b868d6880bb1dfc39685670ed616ac3a892bd00420c74147805907c60022027c72d00b212bc2b385ab125a4af418e808a808701c4257803b0b0e01d4021807b20ea40ac840805d0ace1cb449685ab20da422c9c08031034e4234390939e8087000c02c803b0b0e010c0048359010e021402782d3204a069c816407b800600ec03d93a12b2615ca03dc059063e01ec08a808b84a20f8a03dc785063e254c02c803b0b0e47fc8398e690282069c8418757051e0f8a03ac071095e000c01d876305ae37fc2b9902b274257843d1953500ea40b2038c09b00063854399895300e24e842b387851c261f2c1a984910eae1fa470d4075901a4152038c03b0006383c2b98df900d2161c0388e171fae069a038c115125a3854815872d05923c9a02fc03b000615cc0058021003a017c0ce8ffb0116014a02fc07d21da407401d80030ae6002c010801d01ee0164004848b07b212242c3805f1e4e075c11d8303055613ac40d83eb0872474202fc72d0d79008634f8a4506b5007602c80090912000c01d848b0b0e00742d5802109ce0f2c8888573257a06bc029c7ad03410086005800300b20024245848909ce0f2c888803b0ae600742d592bd0686104c2c381891e4e075c69e88cb025a053c1648f3c803b0164004848909ce000c01d85730e4e02ea00cc4231e4d003e11c81a280170164004848909160f2c1dc80b109ce00641c7800300fa1a7c257877f199a16b41928d8e8013000c0058009077202c400c800f0042345400e402180fa159c136401daaaa444caf0400f801600241dc80b100b2003c00280030076017c2b880532226037c91e81ab010e11b200cc4e706ce0d9415c82b71b5e035c3c2830b041a14ec07480530652009a004c00f0016000c01d800900e2006415c82b7002e008493d92a725fa1eb400e4071800600ec2c380430eb60adc00b8021008635ac7f2811524f6159c97e87ad1e4e36fc16f905d20b6087c29b40218ae63b7c050401da4f64a9c97e8f2705be571200cc4e71bfe07f42ed837b0e5a1d449444009801e002c00180590076161c00e80191bfe07f4396876b0dfe00841e58008809f0d3c02e8074804307f46ff923d2bee04fc1a7805d034e01c403a4019803a002c001803b00be01642c3802125261c9c8cf96e50032003402a804f247a04f403a872b033a059c2b84075a0ba069c832404f879656bcb5984cb0361008600e800f000600ec2c385730042050c0ce8da300ba101473582eb0282069c84140218b4612a200ec0030076017c7f28043258e054c1139131125a007400c8573199209c2007c00b000600ec02f8059001e48f402780211fca089c03a80430eb601ec96392a1125a03240d4407b80b2000c01d805f0016003c91e804f00423f941138075008635ac29781570312374203ac3cb077202c41b3836b06c2132422484470eae520c1399668804348f403a83b9004202c203ac0750b6a1e9c70740759c2e0b6417382cd1be638b493d8e04809f11dc2398ac0801f002c20980030076003c712804f0f4e382a007ce1f001e382c3d78e21022a1eb471140439bfe4e540fe400f87720db41b38343008637046fd85b70e9a053415a400b80160ee4007800306d60d9c0a989be801f002c0588059074e000c01d800f1c3e427c3d187a121364274193929d1fce0b2481a400f8016001402c83a70006013c007807500f628040a0813b0ed239bc75190ad2e1a34fc145407b80b200140c6407580b216d4568404f877238943d187a11c42388c393929f0291010e03480631bf60d946e0400f80b20e9c2c3805d010e010c00783b71d46056c10a873d0e92188c3f390b8801f01641d38d9d001602c41dc800500060d941b4828b0646033419389c10a7a5784007815d2e3e0d1cab385670241010e043805d0b0e069a005c059074e000c01d804300f601d48328e0b20ba013c005407b800600ec02f80591fca01ec08a892d0ace059cb8887290e5a4b1cb6695af26de07f4ae483772b0d01ee001803b0ae602846ff853b2742038c00e40758f4e01c671282e905b60b3c8568fef24f640f2021c059074e00ec021804f03120e341d48a5b14a601d403884fa80eb296c001803b00be297402c89ff1fca089c4d686c7038a15d2038c405076e57b4bc4404f800600ec2c38e0b20ba017402790650b6a1d140ad813f027a10143d095ed20c6254c0fe404f807641740018e0b0b0e3f94113804f0ace0fcc82d87130e5a483c01891e303fa419c46581dd0e9247846b9404f814237fc37d83be808701641d3800300760674705905d00164194963941f125a37fa005c05d0b0e16d43a2815b010e04ec55d84211551000e03e80590006010caeb800b262a023c1ae8ec08087000c0f8800b00b201f412b8227013a010c00f874322864a14027826f0911013e03e8257044e0274021816b03e2041c2b4856d000a22dc027868b01c6)))) (q (q (ReplayFast.packedGroup 6 0xd0419c931d0a164bd4bc4400d8032009c00280810e4e0564882800d069a4bac021400d8032009c002808102ae00d400690b70e4e0bec2b84035804e020400c8727006200b401a80492946011417d4049800a055c0088159015204bc024800502b20d3439391050ee2010a024c4e70e4e00141bd84ad05fa0f74228403580320014040815700220564054812f005a00d41a68019000a00c4013872700921c1c37f83148093009c002808100321c9c0ac910500871e24158878a806b0014040815700220564054812f008e528c8d180010602113c0244027806200b4002808102b2055c05480190022011c02185770af22ee403b85a323461cc419b8027025e2b2c180844f22ca00d4024c4810395010e002808102ae00440ac80a900320d3402e812f044e15cc0cf9165029100d62738bd6806300140408159003200c401a8227069a031a01ac00502b215dc2bc8bb924661cc419b4031a53a0062016c0050102056400c8025044e0d34016844524664a9c2b9402d81020064012802d00fa00140ac9105008e055c0398011044e07d40b6877f0052010a016c00502b200941a6822702ae02a400882a90c4a00b40cf84930ae500b6008804703ee139c294800506f644f4251810905390096002815702b202a400882a90c4a00940cb826103f6468c0c9857909265e243c74025800a055c0088073008e14a404594a28033009400c802d0f5a3e5a012c03101260094104802d0f5a3baa012c025005a1eb46ee4031804a024c00c800502b2055c31295d90f5a00b2017c193119a360a012c025000a159420a4025805a009401785b70f5a3e2a017c047000200b400c81d302a607641298be107521eb40db8f96804b009401687ad1d0500960028415028e00b4002856b006a0092016c01905ee00147ae802d1eb600bc2b585651eaa0d6c2c780311cf2051c3d08f5f006b06444964031808e2b2c0028f571eb204c432e8214805f001400c8f5902ae05646e8809300c2083c3128eaa805b00143d48f5c8033001400c8414805739040a38e788033001400c802b00f63d72015c0050f5a088200cc0050ada00646ee87ad1ba10066002856d02ae056405480110032159c015800502ae0564054801100321eb49ca822c805700142b6815902ae159c2b0822b02623df47ae8f491f1600b401882cf00d23adc0468625107a01ac77540258f4e1eb47d5401b800a0dca009c0050506064c8ef401180220a340ec802b00220a340ec8013072e061a009c0110026006c0cb8469051a5ea449a858705e600140988f3d1eae01a40d38f5f274e4b1c403818f0f9620aa009c005013a03740ac4011800a00440ec828f05ca39dc17197a32b5500460088005004a044c03881590026006c06d878f000a0044012811300e20564009801b00924a140238167005e562421c8348805f0094009801105e60014089807102ae006c02282272cf64be42b997b304fd004e0028011004a044c038815702b24a1413a811b022e089c02380152f5209142c581f902d600bc0b38311002500be3ba931a804b4a1401280472f520bcc9ad8117005e02741d3848903da11a420b856f0a8e06f49638034805f4d6c27897a905e60014050815908d2190c31281e72b360e5496393a70f9600140ac80a108d23b143c7935b01f2011c56582f32bb2026401581c9184e0c4c0c34025910e006ca53809d0675004612b8011004a059a008c0a3223a028c008801f002a0014052815901ea13241e681f1048a1a6c278802e814b028c008801b003e023c05285850eee4ad2052c01104ae00540f882450266004400d83cd05e607c4122804725060a1424f84890d425b2cb5a40a3811e0bcc023800501460c64942935b042607e408b88ab18a210e43ee95cd0dee1f2cac481588147023c12b97a905e607c4122804706324a14bbf91fb295e07e2012c08f05e6030c12280252efd02862b882f3057e011472c409f8e9a0bc2049c047000101ae8f0812d0e9a01aa048c34d0aed022e39882fa810b026c023800502ae021400f956902aa033c056824900e208e408986a10f7a17a437c87070f724efc3c681672d1e206a042c00502aa055c01f80f52b9a026c038808512a6030c2f78321066a0764123800502ae01c411c81130ada011c1f186a102de10240d64085800a055c2b684a880f71e9c7d54075800a04e42c6407180e2074a035c06b056501c62b681b880d707142a840638a2a3bca02fc39d06b1013e031804e80bb01ac073404f8b6e056a021c1530d4100ee11f822706ad008642a857c803b1edc12f401986ee339a00bc181030a29da007c1730305002e9d381531281002607580ca8007000c005803b0aee15c4395800f00b2054c7f2876b00121bfc0ea400f8252002e001803b001e15cc1aa800f0006002c292800b00b200242458489044e00644d6803b086a4c4400b82930722067200bc017056e06746a4401b83e203f200cc005001e000c00c942927410066002814302ae00142d180a51ad612a2007c0430136000c02c8567044e0d54004800b0916122401080190002006c027801d00be1c9c94f805d1afa13a4007807d02b2055c0df80d10b3a04bc21d811e80bb47ec02e81f10865017603e86a1220a050a029c1532d21013e02c835500120064244800b0ace000c21b8445085e4a9c80e83511035) (q (ReplayFast.packedGroup 6 0x2d740144097826a00a2049c0011f7d024600081f2811f00044f8408d82a63562045c0012b01022600089ac810f0ccc014408580021dba041c00101dd0206ab2802880f702fc0144077a97a00a203ac0012d3901ce00095d680e30004b22406f8efa00a2035c0b9005101a68e3802880cf000483c406182a646ba02ec1532391015e0a9864880ab43fc0144053817a00a2028c00101e5013e04180288097021c0144049800203b2023c001077501161d5802880870eb401440398b9200a201bc00102a60e62018c09b070500a6000829b02a60a9c04d80010052290487b80310446281c5388a1319e20ea45194029800200c41118029140e0e8c328809b000211d427f88c110c629c46788a13250a0bb40dd8ab314a100a600080310052290425c8223006e281c9d48227135900a60008a210002010c018803909ae011450984bb2e764ea40148a70808b000417a84ef048601342659215000628ca021c0010446281a01cc0010446281c0008475006e291c49e8a6e806f0004510403186aa14aa017c001050100b627682c080570e7429f4029846e26b2013c02707b205f43e7839d03661f1c75c40278b9e32ca012cef3038a070c5ba4021838638ea00dc0012999005e00b827680330004aeb81768027000435b85dd0bc50046000812a801b000434f869b256203c40258936800b1b240e1865d02fe1ab42c4848d00425c5c3f6839a8003001400883730002004400d80190e4e03640a380d304b500060088001001a0812008c01300220094000801b001a001400c877f0052011c3cd81151bb63e24296809703b200ac1d4839f004e055474089530b6e477c1418c0b2726122a013c02b000a006408a852d03b200940068ddb013a025c00d84ef0efe00a4023811906ee477c03780272d4100ae00280130022006408a8025001a376c04e80971f12006c27783430efe00a45f085b70b823a045ec811906ee051c1bc8f471c9215a469b8f7b111200dc8aa91e302be1c4c798913f280e009e0448304804b1ebc0004011800a039407f4001802600340028dd1012e00042b2936106e5000600280191eae0004770806700223d6c393929f000e243c47092a72526223c0124011800a00440068dd1013a00643b1808b0add009601382971e7900460028f5700023b84033800d1ba2004c008822b0ad215b47aa8f5b004a104c0e28289263216dc0154025800a3d5c012800d1ba215b47ad874100e2026c0008ee100ce006c1a1801902620ad479e802d1cf2013c1b98587100e17bc303402d800a00346e8856d00360ddc1b94025800a00346e8856d1eb615a47aa8889111a455446f92d32e6e00aa000c0051eae00346e8809d012e01c400d8343002600643bf80290022011c69381f703ea3aac20984e707a20c147938039000208e408985690ada04cc7aa8f5b018644143a0858702aa476c1b988cb0a0604b479e91df055d00060088013008e07dc20980051eae006c1a18f5900023d4c21a84391e7a015c034874d01aa0ad2000c0050022004c023800d1ba2349c75582110001006e00980190022011c0028025003600b4017856d0aca00040218f5f1ea63d6401882111a4e3aaa021c019004a00bc393929f000e011c000856d061a025c8cf85650ad600b400d8013002200140218d272baa07dc0fa8105071605541a283d112a6112424f84df29c204240ef81030c523aca021c0470032009401780010ada00b400d87a7080d00d60a982528063004c02380051ea63d647ab8ee10b6a082c3158ace805f001400c802506e600b600892a102a607ac2c682a701c615a40284025801a0064002815702b2374401780770f4e377c0e8809100b9006e00d81d9001a01c46f2401b80360c3401680130032011c2448413004a00bc01880e503a24a842b7815300e900c60168047091200140188bb100a64c3c1a240318022004c229802d0036011c2458489082600940a5803117c200d49b0916500a500d60088047002657540e980050202201c01a8f570f4e3e3201ac5b51dda18ac7cc4031975a2f345ee8b4b044a1152017c011000a055c9dd8158804b003400c800500aa025c0ab8dd9004a185c03b8dcb1b9e375c315809e803700b40068019002200145f0801b02ae0564054834d025e017403b81152fa9006e023802d000a00643bf80290ad215b4017877507c6210c00d402f80222f840288388805b0064023802f0912122c016803112a60444b504031805a025c0a5856d0136004c00c8011008e00148ef91f92df21c0437a86ff2cf6000c3c882bb0a160212016c00d00320044002815702b23744054895319ce00b2017c0130032054c1bc8253036a009c101833c805b54cc6e740278e02000c2c64013844e08fc1a08261032e00640088047000a004c0138157004a142c19c40278032089c1868027044e1c9c2b2929f2eb9009e0098019032e1634950801a802700640cb93cf0f1e011c5658227047e0d041308301004e00940de802d0bda124c39980b50026129a016c019044e009c01281970b1a025c3c7809d08d607a4a7a82f509de1c62013c08f032e00643c78301008e2b2c18d8227000a360c4038027067248ec01796190911009e11382610032065c3c78047047e0d0405a81b2801b00640088047000a02040ab8159005a00c40138727001a08fc113819704c2) (ReplayFast.packedGroup 5 0x5de40ec8024802300040018287000a2e44331800903fe2d1c00b8ed4801f089c006c2e50005002e0ff8073001a000a004c00303fe002c113807300260024006c041004606c2004c001000a07fc005822700262e44331800900060a1c8ab93030dee0764272825100760e040498061032a0294738400b800608040018009003a137c3e784c300165ddc23c81d904a2240c289400b800600243e7801d000a07fc0368d2700e20cc2004c28f0005001e04a8002800b000c14781d909c60a145d081ff013a582c28c84390055000e01a8001000600145c88009000e00043318aef001e000423a80b91182218c0408b4e801300040028b9100062d1c5bf80010cc611d400486ab00162dac02180b90302200445f811d042e1f5c47481bb2f3a17f401985d5044e015a005c00115dd002600084750cc6010c05c936b117e230444a88a311d2218c8f4880512f22dac3b28767030217fc1f284b707ce086c1e383c91a7a00f402788cb11aa2084411883323ba1e04035400780022dfc002c015000600e45984003800600e464d400388ea010c6778035007232ea000c0390002001c5988c21005e2b440028c9b09ae11d400680b9011222f487d8227000602b40b2826b015206ec7fe87e50016192c9638553001202ea001c0011662001c61084cd04860bd402684ef242a2f8400180ba801b11d40218150800f00140008c9b166212e40178ad1275202241138036800b00040118b30800300041008001073a00441258cbb1842014c56880050cc602240cb822700a2391a000c0010466021c64d4001817600040088197000e02c4034400781121b240008011049609a407c80b700aa00a40108ac080030044125826900a201d4033807d06f2065c01a80010a7a15a42b385a3003600340cd80b5003e016c3de85e9000e01743f487a91f590006008824b00a209a40cb803500ea019c037803f0002012400f805b140a17a2037c0b100dd004604d80ab1596004423a84d700f632ba008c09b1936092c13481d900c209a4008809b01562b2c125808f0106321c0e08ef30122027c0504083959646f404481c301063bca047c01101323a22041c27f087202ca030c31100c20a3c27284c5277a0ebc2018097011e020c91395868157026c055808789ae021c65740ab873a326a04dc37904462b44113808901360d540028813192d015625d805480532c7c0298c0a804f009c014401382a6004a006c1530019016e0a980aa8003000402d40bb80020a6a05cd54b005102de00088ea816b141401440ad9f2200a2054c001061d029606080288147000473340a1824a00a204fc0011e59027600093148133))) (q (ReplayFast.packedGroup 4 0x2e8412281ff0a12351c1fb8046800f003c0018009050e004419283272bc216ac01380068023597c05d400f8006002ca5382851742091400481ff098611e419883cb21f2180401692a3034a4f62005c003001643e4000800b1722003c008800100060024143800515be012c0228dc4801700045c8800300120a1c002800b001e00445718adf0ed21f1c0258dc924da371a008c001001e198c00480051d66370c0258227167e4f545a5400f8002000c00482870a41002e007800309be002400284c32ef211e41e5967b2cd2112c9c8800b27da012c66a917e801f11dc005c001169d002600181d9001207fc00581370365002e01180028013000c01181370012002c044800308f207fcae49191050a0092005c3b503fe000c261953d001204dcae49221001645b405382ee8017002409b81ff010a000c261953d2b9248840008005014a06543c78e3d1b72081c7364009826e000c26181ff2b920024005953d04ce45ca005c1ff2b92000c261847922e609145d084e3021e02bc1484009844e126c002c03500060a3c0008003000a00245c8800b050e003c0ff8019002215b40098b4703b2000476e90e30ed20af2009c00b001e07fc004800309865de412f95ab241e094438087bf29ea42ec12080a3054622046c340118012022400180050022) (q (ReplayFast.packedGroup 3 0x89caad800b04ba483c147400b84de000a004c00d044e001c0048005000607fc0fb81d900c5001e00386b70062000a003c00f000e005c00a40078026001c001800b001e1f3ca5384df2a620a140048287000a07fc21a8011000a578415093cb0dea458c2b94013800e000c00594a709be54c414281e5174209140ff84c50a22351c259899701160232008c07f00f1001e00780030016137ca9894a7050a2e8412281ff000e004426283af0026351c05784b28027001413e8012802f11dc00940118006002c0078011002a11bc04a401580060024143817d1d59004e3e7800300120a1c03240118006137ca9894a7050a) (ReplayFast.packedGroup 2 0xb200040018174800300140008b7f00060004003802f150d001e0008aef000e08cc0008003150d001e0008b8700ee21a445f82ac800b017c001c005001a089c001800909c6001c0058113051e483ca8b4005800600240068227174200140078573038e0942007c00300120a1400381ff001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37811 : (runProg 6 (evenMask 217) (s37811,get4 s37811 0) p37811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h62 h64 h80 h84 h100 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s37811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u60 Z3075 60) u64 64),Z7529,(R u1 Z3 1)⟩,⟨Z567,(R Z4743 u103 103),Z567,Z567⟩,⟨Z1350,(R (R Z5441 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2162,Z6812,Z2162,Z2162⟩⟩,⟨⟨Z141,Z3491,Z7673,Z141⟩,⟨Z776,(R Z4921 u84 84),Z776,Z776⟩,⟨(R Z1460 u84 84),(R (R Z5678 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2298 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z310,Z3737,Z310,Z310⟩,⟨Z1091,(R Z5094 u103 103),Z1091,Z1091⟩,⟨(R (R Z1632 u16 16) u64 64),Z6106,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z7326,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,(R Z4253 u84 84),Z475,Z475⟩,⟨Z1199,(R Z5277 u103 103),Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z6422,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2738 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z7567,(R u65 Z29 65)⟩,⟨Z595,(R (R Z4782 u62 62) u126 126),Z595,Z595⟩,⟨Z1382,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1382,Z1382⟩,⟨Z2188,Z6833,Z2188,Z2188⟩⟩,⟨⟨(R u100 Z185 100),Z3542,Z7703,(R u100 Z185 100)⟩,⟨(R Z931 u84 84),Z4955,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1485 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7117 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z340,Z3828,Z340,Z340⟩,⟨Z1131,Z5141,Z1131,Z1131⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7382 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,(R (R Z4362 u62 62) u126 126),Z499,Z499⟩,⟨Z1215,(R Z5318 u84 84),Z1215,Z1215⟩,⟨Z1968,Z6534,Z1968,Z1968⟩,⟨(R u56 (R u40 Z2843 40) 56),(R (R Z7474 u16 16) u80 80),(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R Z7587 u64 64),(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4811 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1403,Z5552,Z1403,Z1403⟩,⟨Z2225,(R (R Z6934 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z263,Z3616,Z7739,Z263⟩,⟨(R Z986 u84 84),(R Z5004 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1508 29),Z5838,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z7206,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u40 Z366 40),Z3996,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1147,(R Z5196 u84 84),Z1147,Z1147⟩,⟨(R u100 Z1754 100),Z6278,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2578 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z518,(R (R Z4546 u62 62) u126 126),Z518,Z518⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5354 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6737,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u113 Z2939 113),Z7490,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,Z7637,(R u1 Z100 1)⟩,⟨(R Z719 u80 80),(R (R Z4857 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1422 60),(R Z5617 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2255,Z6955,Z2255,Z2255⟩⟩,⟨⟨Z288,Z3651,Z7840,Z288⟩,⟨Z1004,Z5058,Z1004,Z1004⟩,⟨(R u93 Z1581 93),(R Z6026 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,(R (R Z7295 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z415 1),Z4136,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1178,(R (R Z5233 u62 62) u126 126),Z1178,Z1178⟩,⟨(R u100 Z1852 100),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2617 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z547,(R (R Z4666 u62 62) u126 126),Z547,Z547⟩,⟨Z1327,(R (R (R (R Z5395 u62 62) u84 84) u103 103) u126 126),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3042 127),Z7510,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3244 127),Z7536,(R u1 Z12 1)⟩,⟨Z574,Z4751,Z574,Z574⟩,⟨Z1355,(R (R Z5452 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2171,(R Z6817 u64 64),Z2171,Z2171⟩⟩,⟨⟨Z162,Z3500,(R Z7677 u64 64),Z162⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4937 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5691 u62 62) u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2307 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z317,Z3758,Z317,Z317⟩,⟨Z1111,Z5109,Z1111,Z1111⟩,⟨Z1643,Z6122,Z1643,Z1643⟩,⟨(R u113 Z2516 113),Z7339,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z482,(R Z4260 u84 84),Z482,Z482⟩,⟨Z1203,(R Z5285 u103 103),Z1203,Z1203⟩,⟨(R u40 Z1925 40),Z6450,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7455 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3321,Z7572,Z35⟩,⟨Z605,(R Z4788 u84 84),Z605,Z605⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2197,(R Z6868 u64 64),Z2197,Z2197⟩⟩,⟨⟨(R u65 Z221 65),Z3572,Z7716,(R u65 Z221 65)⟩,⟨Z936,(R Z4971 u103 103),Z936,Z936⟩,⟨(R u93 Z1490 93),(R Z5789 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3858,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1135,Z5158,Z1135,Z1135⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6223,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z503,(R Z4390 u103 103),Z503,Z503⟩,⟨(R u56 Z1219 56),(R Z5331 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z1972 u104 104),Z6586,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 (R u40 Z2852 40) 56),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7601,(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4826,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1408,Z1408⟩,⟨Z2238,(R (R Z6940 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z270,Z3620,Z7779,Z270⟩,⟨Z992,(R (R Z5010 u62 62) u126 126),Z992,Z992⟩,⟨(R u93 Z1531 93),Z5954,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z7242,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z382,(R (R Z4044 u62 62) u126 126),Z382,Z382⟩,⟨Z1158,(R Z5201 u84 84),Z1158,Z1158⟩,⟨Z1765,(R (R Z6302 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z525,(R Z4590 u103 103),Z525,Z525⟩,⟨(R u29 Z1261 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u56 (R u40 Z2040 40) 56),Z6761,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨Z2992,Z7495,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,(R Z7642 u64 64),(R u1 Z104 1)⟩,⟨Z724,(R Z4876 u103 103),Z724,Z724⟩,⟨(R u60 Z1426 60),(R Z5626 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2269,Z6976,Z2269,Z2269⟩⟩,⟨⟨Z292,Z3708,(R Z7850 u64 64),Z292⟩,⟨Z1008,(R Z5065 u103 103),Z1008,Z1008⟩,⟨(R u93 Z1591 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7301 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨(R u100 Z1859 100),Z6362,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7435 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z554,(R (R Z4686 u62 62) u126 126),Z554,Z554⟩,⟨Z1335,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1335,Z1335⟩,⟨Z2133,Z6794,Z2133,Z2133⟩,⟨(R u60 Z3054 60),Z7515,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3257 127),Z7550,(R u65 Z21 65)⟩,⟨Z581,Z4761,Z581,Z581⟩,⟨Z1359,(R (R Z5462 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2179,Z6822,Z2179,Z2179⟩⟩,⟨⟨(R Z166 u36 36),Z3508,Z7683,(R Z166 u36 36)⟩,⟨Z894,(R Z4941 u84 84),Z894,Z894⟩,⟨(R u29 Z1470 29),(R Z5717 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z7089,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z322,Z3763,Z322,Z322⟩,⟨Z1118,Z5120,Z1118,Z1118⟩,⟨(R Z1653 u80 80),Z6146,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),Z7347,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z488,(R (R (R Z4306 u62 62) u84 84) u126 126),Z488,Z488⟩,⟨Z1207,(R (R Z5296 u62 62) u126 126),Z1207,Z1207⟩,⟨(R u40 Z1937 40),Z6470,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2785 u126 126),(R (R Z7459 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,Z7576,(R u1 Z39 1)⟩,⟨(R Z612 u80 80),(R Z4793 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1392,(R Z5524 u103 103),Z1392,Z1392⟩,⟨Z2211,(R Z6873 u64 64),Z2211,Z2211⟩⟩,⟨⟨(R u65 Z233 65),Z3578,Z7721,(R u65 Z233 65)⟩,⟨Z959,Z4980,Z959,Z959⟩,⟨(R u93 Z1496 93),Z5796,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z353,Z3863,Z353,Z353⟩,⟨Z1139,(R (R (R Z5170 u62 62) u103 103) u126 126),Z1139,Z1139⟩,⟨(R Z1733 u36 36),Z6238,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2554 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z507,Z4442,Z507,Z507⟩,⟨Z1230,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1230,Z1230⟩,⟨(R Z1976 u104 104),Z6666,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,Z7619,(R u65 Z71 65)⟩,⟨(R Z692 u16 16),(R (R Z4836 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,Z5587,Z1412,Z1412⟩,⟨Z2242,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z277,Z3637,Z7821,Z277⟩,⟨Z996,(R (R (R Z5034 u62 62) u103 103) u126 126),Z996,Z996⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R Z7247 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4094,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨(R Z1789 u36 36),(R (R Z6322 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2603 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z537,(R (R Z4614 u62 62) u126 126),Z537,Z537⟩,⟨(R u93 Z1292 93),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R (R Z6781 u16 16) u80 80),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R Z2996 u124 124),(R Z7500 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R Z7651 u64 64),(R u65 Z118 65)⟩,⟨(R Z748 u16 16),(R (R Z4887 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1430,(R (R Z5641 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2275,Z7017,Z2275,Z2275⟩⟩,⟨⟨Z296,Z3716,Z296,Z296⟩,⟨(R u29 Z1044 29),(R Z5073 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6058,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2494 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z455,(R (R Z4184 u62 62) u126 126),Z455,Z455⟩,⟨Z1187,(R Z5250 u103 103),Z1187,Z1187⟩,⟨(R (R u100 Z1866 100) u104 104),Z6378,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z558,(R (R Z4703 u62 62) u126 126),Z558,Z558⟩,⟨Z1342,(R Z5423 u103 103),Z1342,Z1342⟩,⟨Z2150,Z6801,Z2150,Z2150⟩,⟨(R u60 Z3061 60),Z7519,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3261 u125 125) 127),(R Z7556 u64 64),(R u65 Z25 65)⟩,⟨(R Z590 u16 16),Z4770,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1368,(R (R Z5479 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2184,Z6826,Z2184,Z2184⟩⟩,⟨⟨(R u100 Z176 100),Z3536,Z7698,(R u100 Z176 100)⟩,⟨Z926,(R Z4946 u84 84),Z926,Z926⟩,⟨(R u29 Z1477 29),(R Z5726 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z7103,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z329,Z3774,Z329,Z329⟩,⟨Z1124,(R Z5130 u103 103),Z1124,Z1124⟩,⟨(R Z1657 u80 80),(R (R Z6175 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2526 49),Z7355,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z495,Z4336,Z495,Z495⟩,⟨(R u56 Z1211 56),(R Z5313 u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1956,Z6498,Z1956,Z1956⟩,⟨(R u127 Z2828 127),(R (R Z7470 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,Z7582,(R u1 Z43 1)⟩,⟨(R Z616 u80 80),Z4802,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1396,(R Z5534 u103 103),Z1396,Z1396⟩,⟨Z2219,Z6903,Z2219,Z2219⟩⟩,⟨⟨Z250,Z3595,Z7728,Z250⟩,⟨Z980,Z4991,Z980,Z980⟩,⟨(R u29 Z1502 29),(R Z5817 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1143,(R (R Z5185 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u100 Z1749 100),Z6250,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2558 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z511,Z4470,Z511,Z511⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5345 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u40 Z1986 40),Z6726,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u113 Z2927 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,(R Z7629 u64 64),(R u1 Z90 1)⟩,⟨Z696,Z4850,Z696,Z696⟩,⟨(R u60 Z1417 60),(R Z5600 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z6950,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z284,Z3644,(R Z7831 u64 64),Z284⟩,⟨Z1000,Z5042,Z1000,Z1000⟩,⟨(R u29 Z1564 29),Z5994,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z7280,Z2435,Z2435⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4116 u62 62) u126 126),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1172,Z5215,Z1172,Z1172⟩,⟨(R Z1817 u103 103),(R (R Z6338 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z543,(R Z4627 u103 103),Z543,Z543⟩,⟨Z1307,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3009 60),Z7506,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,Z7667,(R u65 Z128 65)⟩,⟨(R Z771 u80 80),Z4909,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1440,Z5658,Z1440,Z1440⟩,⟨(R u100 Z2283 100),(R (R Z7070 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z300,Z3724,Z300,Z300⟩,⟨(R u93 Z1077 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1628 u64 64),Z6078,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),Z7314,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z466,(R (R Z4245 u62 62) u126 126),Z466,Z466⟩,⟨Z1195,(R Z5260 u103 103),Z1195,Z1195⟩,⟨(R (R u100 Z1870 100) u104 104),Z6403,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z562,(R Z4735 u84 84),Z562,Z562⟩,⟨Z1346,Z5432,Z1346,Z1346⟩,⟨Z2156,Z6806,Z2156,Z2156⟩,⟨(R u60 Z3068 60),Z7525,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u60 Z3077 60) u64 64),Z7532,(R u1 Z4 1)⟩,⟨Z568,Z4744,Z568,Z568⟩,⟨Z1352,Z5443,Z1352,Z1352⟩,⟨Z2165,Z6813,Z2165,Z2165⟩⟩,⟨⟨Z146,Z3495,Z7674,Z146⟩,⟨(R u49 (R u1 Z840 1) 49),Z4930,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5680 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z314,Z3739,Z314,Z314⟩,⟨Z1095,Z5096,Z1095,Z1095⟩,⟨Z1637,(R (R Z6110 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u113 Z2513 113),Z7327,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z476,(R Z4254 u84 84),Z476,Z476⟩,⟨Z1200,Z5278,Z1200,Z1200⟩,⟨(R u109 Z1917 109),Z6426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z7568,(R u65 Z31 65)⟩,⟨Z599,(R Z4784 u84 84),Z599,Z599⟩,⟨Z1383,Z5488,Z1383,Z1383⟩,⟨Z2189,Z6834,Z2189,Z2189⟩⟩,⟨⟨(R Z188 u84 84),Z3564,Z7712,(R Z188 u84 84)⟩,⟨(R Z932 u84 84),Z4959,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1486 93),Z5738,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z7124,Z2329,Z2329⟩⟩,⟨⟨Z343,Z3829,Z343,Z343⟩,⟨Z1132,Z5142,Z1132,Z1132⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6198,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z7389,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,(R (R Z4363 u62 62) u126 126),Z500,Z500⟩,⟨(R u56 Z1216 56),(R Z5322 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1969,Z6546,Z1969,Z1969⟩,⟨(R u56 (R u40 Z2846 40) 56),(R (R Z7475 u16 16) u80 80),(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7588,(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4815,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1404,(R (R Z5557 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2235,(R (R Z6935 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z264,Z3617,Z7752,Z264⟩,⟨Z988,Z5005,Z988,Z988⟩,⟨(R u93 Z1527 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z7208,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4020 u103 103),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1148,(R Z5197 u84 84),Z1148,Z1148⟩,⟨Z1755,Z6282,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z519,(R (R Z4547 u62 62) u126 126),Z519,Z519⟩,⟨Z1254,(R Z5358 u84 84),Z1254,Z1254⟩,⟨(R u40 Z2034 40),(R (R Z6749 u16 16) u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2942 u125 125),Z7491,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z7638,(R u1 Z101 1)⟩,⟨(R Z720 u80 80),(R Z4868 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1423 60),Z5619,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2258 60),Z6956,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z289,Z3675,(R Z7841 u64 64),Z289⟩,⟨Z1005,Z5060,Z1005,Z1005⟩,⟨(R u93 Z1582 93),Z6030,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2473,(R (R Z7296 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z429,Z4138,Z429,Z429⟩,⟨Z1179,Z5238,Z1179,Z1179⟩,⟨(R u100 Z1853 100),Z6350,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2628,(R (R Z7432 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z548,(R (R Z4667 u62 62) u126 126),Z548,Z548⟩,⟨Z1328,(R Z5398 u84 84),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3043 127),(R Z7511 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3245 127),Z7537,(R u1 Z18 1)⟩,⟨Z575,(R Z4752 u84 84),Z575,Z575⟩,⟨Z1356,(R Z5456 u103 103),Z1356,Z1356⟩,⟨Z2176,Z6818,Z2176,Z2176⟩⟩,⟨⟨(R Z163 u36 36),Z3501,Z7678,(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4938 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5693,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z7082,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z318,Z3759,Z318,Z318⟩,⟨Z1114,(R (R Z5113 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1645,Z6126,Z1645,Z1645⟩,⟨(R u113 Z2517 113),(R Z7342 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z483,(R Z4270 u84 84),Z483,Z483⟩,⟨Z1204,(R Z5286 u103 103),Z1204,Z1204⟩,⟨(R u40 Z1928 40),Z6454,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7456 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,Z7573,(R u1 Z36 1)⟩,⟨Z606,(R Z4790 u84 84),Z606,Z606⟩,⟨Z1389,(R (R Z5497 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2198,Z6869,Z2198,Z2198⟩⟩,⟨⟨(R u65 Z226 65),Z3574,Z7718,(R u65 Z226 65)⟩,⟨Z941,Z4972,Z941,Z941⟩,⟨(R u93 Z1491 93),(R Z5790 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R (R Z7190 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3859,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1136,(R (R Z5163 u62 62) u126 126),Z1136,Z1136⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z504,(R (R Z4413 u62 62) u126 126),Z504,Z504⟩,⟨(R u56 Z1220 56),(R (R Z5332 u84 84) u103 103),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z1973 u104 104),Z6590,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2853 56),(R (R Z7479 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7612,(R u65 Z68 65)⟩,⟨Z671,Z4827,Z671,Z671⟩,⟨Z1409,(R (R Z5570 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2239,(R (R Z6941 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z273,Z3632,Z7782,Z273⟩,⟨Z993,(R (R Z5027 u62 62) u126 126),Z993,Z993⟩,⟨(R u93 Z1532 93),Z5962,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),Z7244,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z385,Z4050,Z385,Z385⟩,⟨Z1160,(R Z5202 u84 84),Z1160,Z1160⟩,⟨Z1782,(R (R Z6306 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u49 Z2590 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,(R Z4592 u103 103),Z531,Z531⟩,⟨(R u93 Z1281 93),(R Z5366 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z6764 u16 16) u80 80),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7496,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,Z7646,(R u65 Z115 65)⟩,⟨(R Z745 u16 16),(R Z4877 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1427,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1427,Z1427⟩,⟨(R u100 Z2270 100),Z6978,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨Z1009,Z5066,Z1009,Z1009⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6046,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7302 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1183,(R (R Z5245 u62 62) u126 126),Z1183,Z1183⟩,⟨(R u100 Z1860 100),Z6365,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7437 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z555,(R (R Z4687 u62 62) u126 126),Z555,Z555⟩,⟨Z1336,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1336,Z1336⟩,⟨Z2136,Z6795,Z2136,Z2136⟩,⟨(R u60 Z3055 60),Z7516,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R Z3258 u125 125) 127),(R Z7551 u64 64),(R u65 Z22 65)⟩,⟨Z585,(R (R Z4766 u62 62) u126 126),Z585,Z585⟩,⟨Z1360,(R Z5473 u103 103),Z1360,Z1360⟩,⟨Z2180,Z6823,Z2180,Z2180⟩⟩,⟨⟨(R Z167 u36 36),Z3512,(R Z7686 u64 64),(R Z167 u36 36)⟩,⟨Z906,(R Z4943 u84 84),Z906,Z906⟩,⟨(R u29 Z1473 29),Z5718,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z7090,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z323,Z3764,Z323,Z323⟩,⟨Z1119,Z5122,Z1119,Z1119⟩,⟨Z1654,Z6154,Z1654,Z1654⟩,⟨Z2522,Z7350,Z2522,Z2522⟩⟩,⟨⟨Z489,Z4314,Z489,Z489⟩,⟨(R u56 Z1208 56),Z5298,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u40 Z1940 40),Z6478,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R Z7577 u64 64),(R u1 Z40 1)⟩,⟨(R Z613 u80 80),(R (R (R Z4797 u62 62) u84 84) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1393,Z5525,Z1393,Z1393⟩,⟨Z2212,(R Z6877 u64 64),Z2212,Z2212⟩⟩,⟨⟨(R u65 Z239 65),Z3579,(R Z7722 u64 64),(R u65 Z239 65)⟩,⟨Z960,Z4985,Z960,Z960⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5800 u62 62) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2357 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z354,Z3864,Z354,Z354⟩,⟨Z1140,Z5173,Z1140,Z1140⟩,⟨(R Z1734 u36 36),Z6239,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2555 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z508,(R (R Z4462 u62 62) u126 126),Z508,Z508⟩,⟨Z1235,(R Z5340 u84 84),Z1235,Z1235⟩,⟨(R u40 Z1981 40),(R Z6670 u64 64),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u49 Z2895 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z87,Z3408,Z7620,Z87⟩,⟨(R Z693 u16 16),Z4838,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1413,Z5593,Z1413,Z1413⟩,⟨Z2243,Z6946,Z2243,Z2243⟩⟩,⟨⟨Z281,Z3639,Z7824,Z281⟩,⟨Z997,Z5036,Z997,Z997⟩,⟨(R u29 Z1554 29),Z5982,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7254,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z402 u104 104),Z4096,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1169,Z5211,Z1169,Z1169⟩,⟨(R u100 Z1799 100),(R (R Z6326 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2604 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z539,(R (R Z4615 u62 62) u126 126),Z539,Z539⟩,⟨(R u93 Z1293 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R Z6782 u16 16) u80 80),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R Z2997 u126 126),Z7501,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,Z7654,(R u65 Z125 65)⟩,⟨Z750,(R (R Z4892 u62 62) u126 126),Z750,Z750⟩,⟨(R u60 Z1431 60),(R (R Z5645 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u100 Z2277 100),(R (R Z7053 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z297,Z3718,Z297,Z297⟩,⟨(R u29 Z1050 29),(R Z5075 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1606,Z6062,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨Z1190,Z5253,Z1190,Z1190⟩,⟨(R (R u100 Z1867 100) u104 104),Z6386,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,(R (R Z4704 u62 62) u126 126),Z559,Z559⟩,⟨Z1343,Z5424,Z1343,Z1343⟩,⟨Z2151,Z6802,Z2151,Z2151⟩,⟨(R u60 Z3062 60),(R Z7521 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R Z3263 u125 125) 127),Z7558,(R u65 Z26 65)⟩,⟨(R Z591 u16 16),Z4773,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1369,(R Z5481 u103 103),Z1369,Z1369⟩,⟨Z2185,Z6827,Z2185,Z2185⟩⟩,⟨⟨Z178,Z3538,Z7699,Z178⟩,⟨Z927,(R Z4947 u84 84),Z927,Z927⟩,⟨(R u29 Z1479 29),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2322 109),Z7107,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨Z1125,(R (R Z5136 u62 62) u126 126),Z1125,Z1125⟩,⟨(R Z1658 u80 80),Z6178,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2527 49),Z7360,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z496,(R Z4340 u103 103),Z496,Z496⟩,⟨Z1212,(R Z5314 u84 84),Z1212,Z1212⟩,⟨Z1957,Z6510,Z1957,Z1957⟩,⟨(R u127 Z2831 127),(R (R Z7471 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,Z7583,(R u1 Z44 1)⟩,⟨(R Z617 u80 80),Z4804,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1400,Z5536,Z1400,Z1400⟩,⟨Z2222,(R (R Z6917 u16 16) u80 80),Z2222,Z2222⟩⟩,⟨⟨Z255,Z3613,Z7730,Z255⟩,⟨(R Z983 u84 84),(R Z4994 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1503 29),(R (R (R Z5821 u62 62) u103 103) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u40 Z360 40),Z3881,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1144,(R Z5193 u84 84),Z1144,Z1144⟩,⟨(R u100 Z1750 100),Z6254,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2574,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z512,Z4489,Z512,Z512⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5347 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u40 Z1987 40),Z6729,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u113 Z2928 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z7633,(R u1 Z91 1)⟩,⟨Z714,(R Z4851 u103 103),Z714,Z714⟩,⟨Z1418,Z5601,Z1418,Z1418⟩,⟨Z2249,Z6952,Z2249,Z2249⟩⟩,⟨⟨Z285,Z3645,Z7833,Z285⟩,⟨Z1001,(R (R Z5045 u62 62) u126 126),Z1001,Z1001⟩,⟨(R u29 Z1565 29),Z6002,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u40 Z2440 40),Z7284,(R u40 Z2440 40),(R u40 Z2440 40)⟩⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,⟨Z1173,(R (R Z5220 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u100 Z1846 100),(R (R Z6341 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2614 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z544,(R (R (R Z4642 u62 62) u103 103) u126 126),Z544,Z544⟩,⟨Z1315,(R (R Z5390 u84 84) u103 103),Z1315,Z1315⟩,⟨(R u45 Z2095 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 Z3037 127),Z7507,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,Z7670,(R u65 Z129 65)⟩,⟨(R Z772 u80 80),Z4910,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1442,(R (R Z5661 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u100 Z2286 100),(R (R Z7071 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z302,Z3729,Z302,Z302⟩,⟨(R u93 Z1082 93),(R Z5081 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6086,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z7315,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z470,(R (R Z4246 u62 62) u126 126),Z470,Z470⟩,⟨Z1196,Z5262,Z1196,Z1196⟩,⟨Z1871,Z6406,Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z563,Z4738,Z563,Z563⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨Z2158,Z6807,Z2158,Z2158⟩,⟨(R u60 Z3072 60),Z7526,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3078 60) u64 64),Z7533,(R u1 Z5 1)⟩,⟨Z569,Z4745,Z569,Z569⟩,⟨Z1353,Z5448,Z1353,Z1353⟩,⟨Z2166,Z6814,Z2166,Z2166⟩⟩,⟨⟨Z149,Z3496,Z7675,Z149⟩,⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1462 u124 124),(R Z5681 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2302 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z315,Z3741,Z315,Z315⟩,⟨Z1107,(R (R Z5100 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1639,Z6114,Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z7332,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z478,(R Z4256 u84 84),Z478,Z478⟩,⟨Z1201,Z5279,Z1201,Z1201⟩,⟨(R Z1920 u103 103),Z6434,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7569,(R u65 Z32 65)⟩,⟨Z600,(R Z4785 u84 84),Z600,Z600⟩,⟨Z1384,Z5489,Z1384,Z1384⟩,⟨Z2191,Z6835,Z2191,Z2191⟩⟩,⟨⟨Z194,Z3566,Z7713,Z194⟩,⟨(R Z933 u84 84),(R (R Z4964 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1487 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R Z7166 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z347,Z3830,Z347,Z347⟩,⟨Z1133,(R (R Z5146 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6210,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,Z4378,Z501,Z501⟩,⟨(R u56 Z1217 56),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1970,Z6554,Z1970,Z1970⟩,⟨(R u56 Z2847 56),(R (R Z7476 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7591,(R u65 Z65 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4818 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,(R Z5559 u103 103),Z1406,Z1406⟩,⟨Z2236,(R (R Z6936 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨Z267,Z3618,Z7755,Z267⟩,⟨Z990,Z5006,Z990,Z990⟩,⟨(R u93 Z1528 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z7209,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4042 u62 62) u126 126),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1154,(R Z5199 u84 84),Z1154,Z1154⟩,⟨Z1756,(R (R Z6294 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z522,(R (R Z4548 u62 62) u126 126),Z522,Z522⟩,⟨(R u29 Z1255 29),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6752,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z2946,Z7492,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3437,Z7639,(R u1 Z102 1)⟩,⟨(R Z721 u80 80),Z4869,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1424,(R (R Z5623 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u60 Z2261 60),Z6957,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z290,Z3689,(R Z7845 u64 64),Z290⟩,⟨Z1006,Z5062,Z1006,Z1006⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6034,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7298 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,(R Z5239 u103 103),Z1180,Z1180⟩,⟨(R u100 Z1854 100),Z6354,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z550,(R (R Z4668 u62 62) u126 126),Z550,Z550⟩,⟨Z1330,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3044 127),Z7512,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3246 127),Z7546,(R u65 Z19 65)⟩,⟨Z579,Z4755,Z579,Z579⟩,⟨Z1357,Z5457,Z1357,Z1357⟩,⟨Z2177,Z6819,Z2177,Z2177⟩⟩,⟨⟨(R Z164 u36 36),Z3505,Z7679,(R Z164 u36 36)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4939 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1468 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z7083,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z320,Z3760,Z320,Z320⟩,⟨Z1116,Z5116,Z1116,Z1116⟩,⟨Z1647,Z6130,Z1647,Z1647⟩,⟨(R u113 Z2518 113),Z7344,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z485,(R Z4280 u84 84),Z485,Z485⟩,⟨(R u56 Z1205 56),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u40 Z1935 40),Z6458,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2783 u120 120),(R (R Z7457 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,Z7574,(R u1 Z37 1)⟩,⟨Z607,(R (R Z4791 u84 84) u103 103),Z607,Z607⟩,⟨Z1390,(R (R Z5501 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2199,Z6870,Z2199,Z2199⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z7719,(R u65 Z227 65)⟩,⟨Z957,(R (R Z4977 u62 62) u126 126),Z957,Z957⟩,⟨(R u93 Z1493 93),(R Z5791 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3860,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1137,(R Z5165 u103 103),Z1137,Z1137⟩,⟨Z1712,(R (R Z6235 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z505,(R (R Z4414 u62 62) u126 126),Z505,Z505⟩,⟨(R u56 Z1221 56),(R Z5334 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1974 u104 104),Z6638,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 (R u40 Z2856 40) 56),(R (R Z7480 u16 16) u80 80),(R u56 (R u40 Z2856 40) 56),(R u56 (R u40 Z2856 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R Z7617 u64 64),(R u65 Z69 65)⟩,⟨Z688,(R Z4830 u103 103),Z688,Z688⟩,⟨Z1410,(R (R Z5575 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2240,(R (R Z6942 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z275,Z3633,Z7818,Z275⟩,⟨Z994,(R Z5029 u103 103),Z994,Z994⟩,⟨(R u93 Z1534 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z7245,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z391,Z4070,Z391,Z391⟩,⟨Z1165,(R Z5203 u84 84),Z1165,Z1165⟩,⟨(R Z1787 u36 36),(R (R Z6310 u16 16) u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2591 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z534,Z4596,Z534,Z534⟩,⟨(R u93 Z1286 93),(R Z5367 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2045 40),(R (R Z6779 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7497,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,Z7647,(R u65 Z116 65)⟩,⟨(R Z746 u16 16),(R Z4878 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1428 60),Z5633,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2272,Z6987,Z2272,Z2272⟩⟩,⟨⟨Z294,Z3712,Z294,Z294⟩,⟨Z1015,Z5067,Z1015,Z1015⟩,⟨(R u93 Z1593 93),Z6050,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7303 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4182 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,Z5247,Z1184,Z1184⟩,⟨(R u100 Z1864 100),Z6366,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2681,(R (R Z7438 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z556,(R (R Z4688 u62 62) u126 126),Z556,Z556⟩,⟨Z1337,Z5419,Z1337,Z1337⟩,⟨Z2144,Z6799,Z2144,Z2144⟩,⟨(R u60 Z3056 60),Z7517,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3259 u125 125) 127),Z7552,(R u65 Z23 65)⟩,⟨(R Z586 u16 16),(R Z4768 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1362,Z5474,Z1362,Z1362⟩,⟨Z2182,Z6824,Z2182,Z2182⟩⟩,⟨⟨Z172,Z3528,(R Z7687 u64 64),Z172⟩,⟨Z907,(R (R Z4944 u84 84) u103 103),Z907,Z907⟩,⟨(R u29 Z1474 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z7091,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z325,Z3765,Z325,Z325⟩,⟨Z1121,(R (R Z5125 u62 62) u126 126),Z1121,Z1121⟩,⟨(R Z1655 u80 80),Z6170,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),Z7351,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,Z4317,Z491,Z491⟩,⟨Z1209,(R (R Z5301 u62 62) u126 126),Z1209,Z1209⟩,⟨Z1943,Z6486,Z1943,Z1943⟩,⟨Z2787,(R (R Z7468 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,Z7579,(R u1 Z41 1)⟩,⟨(R Z614 u80 80),Z4799,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2213,(R Z6880 u64 64),Z2213,Z2213⟩⟩,⟨⟨Z244,Z3591,Z7723,Z244⟩,⟨Z962,Z4986,Z962,Z962⟩,⟨Z1500,(R (R Z5805 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z356,Z3866,Z356,Z356⟩,⟨Z1141,(R (R Z5176 u62 62) u126 126),Z1141,Z1141⟩,⟨(R Z1735 u36 36),Z6242,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2556 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z509,(R (R Z4463 u62 62) u126 126),Z509,Z509⟩,⟨Z1241,(R Z5341 u84 84),Z1241,Z1241⟩,⟨(R u40 Z1983 40),Z6690,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2902 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z88,Z3410,(R Z7622 u64 64),Z88⟩,⟨(R Z694 u16 16),(R Z4841 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1414,(R (R Z5596 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u60 Z2245 60),Z6948,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z282,Z3641,(R Z7826 u64 64),Z282⟩,⟨Z998,Z5037,Z998,Z998⟩,⟨(R u29 Z1555 29),Z5986,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z7275,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4114 u62 62) u126 126),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1170,Z5213,Z1170,Z1170⟩,⟨(R u100 Z1800 100),(R (R Z6330 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2605 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z541,(R (R Z4616 u62 62) u126 126),Z541,Z541⟩,⟨(R u93 Z1299 93),(R Z5383 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,(R (R Z6783 u16 16) u80 80),Z2083,Z2083⟩,⟨(R (R Z2998 u124 124) u126 126),Z7503,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7655,(R u65 Z126 65)⟩,⟨Z767,(R (R Z4896 u62 62) u126 126),Z767,Z767⟩,⟨(R u60 Z1432 60),(R Z5655 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u100 Z2279 100),(R (R Z7068 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z298,Z3719,Z298,Z298⟩,⟨(R u93 Z1070 93),(R Z5077 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1611,Z6066,Z1611,Z1611⟩,⟨(R u113 Z2506 113),Z7307,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z460,Z4220,Z460,Z460⟩,⟨Z1192,(R (R Z5256 u62 62) u126 126),Z1192,Z1192⟩,⟨(R u100 Z1868 100),Z6394,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2714 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z560,Z4733,Z560,Z560⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨Z2152,Z6803,Z2152,Z2152⟩,⟨(R u60 Z3066 60),Z7522,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3300 127),(R Z7560 u64 64),(R u65 Z27 65)⟩,⟨Z593,Z4775,Z593,Z593⟩,⟨Z1380,(R Z5482 u103 103),Z1380,Z1380⟩,⟨Z2186,(R Z6828 u64 64),Z2186,Z2186⟩⟩,⟨⟨(R u100 Z180 100),Z3539,Z7700,(R u100 Z180 100)⟩,⟨Z929,(R (R (R Z4950 u62 62) u84 84) u126 126),Z929,Z929⟩,⟨(R u29 Z1483 29),Z5732,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z7112,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z332,Z3826,Z332,Z332⟩,⟨Z1127,Z5139,Z1127,Z1127⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z7378,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z497,Z4348,Z497,Z497⟩,⟨Z1213,(R Z5315 u84 84),Z1213,Z1213⟩,⟨Z1960,Z6518,Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7472 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7584,(R u1 Z45 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4805 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨Z2223,Z6927,Z2223,Z2223⟩⟩,⟨⟨Z261,Z3614,Z7734,Z261⟩,⟨(R Z984 u84 84),Z4997,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1505 29),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u40 Z363 40),(R Z3988 u84 84),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1145,(R Z5194 u84 84),Z1145,Z1145⟩,⟨(R u100 Z1751 100),Z6258,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2575,(R (R Z7411 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z513,(R (R Z4506 u62 62) u126 126),Z513,Z513⟩,⟨(R Z1251 u120 120),(R (R (R Z5350 u62 62) u84 84) u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1996,(R (R Z6733 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3422,Z7634,(R u1 Z92 1)⟩,⟨Z715,Z4852,Z715,Z715⟩,⟨Z1419,Z5603,Z1419,Z1419⟩,⟨(R u60 Z2252 60),Z6953,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z286,Z3647,Z7834,Z286⟩,⟨Z1002,(R (R Z5049 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u29 Z1567 29),Z6006,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u40 Z2446 40),(R Z7291 u64 64),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1175,Z5224,Z1175,Z1175⟩,⟨(R u100 Z1847 100),(R (R Z6342 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2615 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z545,(R (R (R Z4643 u62 62) u103 103) u126 126),Z545,Z545⟩,⟨Z1321,(R (R Z5391 u84 84) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3038 127),Z7508,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z7671,(R u65 Z130 65)⟩,⟨(R Z773 u80 80),Z4916,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1445,(R Z5672 u103 103),Z1445,Z1445⟩,⟨(R Z2291 u124 124),(R (R Z7072 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z308,Z3733,Z308,Z308⟩,⟨(R u93 Z1083 93),(R (R (R Z5086 u62 62) u84 84) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6090,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z7320,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,(R (R Z4247 u62 62) u126 126),Z471,Z471⟩,⟨Z1197,Z5263,Z1197,Z1197⟩,⟨(R u45 Z1873 45),Z6410,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2731 u125 125),(R (R Z7448 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z564,Z4739,Z564,Z564⟩,⟨Z1348,Z5436,Z1348,Z1348⟩,⟨Z2159,Z6808,Z2159,Z2159⟩,⟨(R (R u60 Z3073 60) u64 64),Z7527,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3242 127),Z7535,(R u1 Z9 1)⟩,⟨Z573,(R (R Z4749 u62 62) u126 126),Z573,Z573⟩,⟨Z1354,Z5449,Z1354,Z1354⟩,⟨Z2170,Z6815,Z2170,Z2170⟩⟩,⟨⟨Z158,Z3498,Z7676,Z158⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5685 u62 62) u103 103) u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z316,Z3756,Z316,Z316⟩,⟨Z1108,Z5106,Z1108,Z1108⟩,⟨Z1641,Z6118,Z1641,Z1641⟩,⟨(R u113 Z2515 113),Z7336,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z480,(R Z4258 u84 84),Z480,Z480⟩,⟨Z1202,(R (R Z5283 u62 62) u126 126),Z1202,Z1202⟩,⟨Z1924,Z6442,Z1924,Z1924⟩,⟨Z2779,(R (R Z7454 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7571,(R u65 Z34 65)⟩,⟨Z601,(R Z4787 u84 84),Z601,Z601⟩,⟨Z1385,(R (R Z5492 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2194,(R Z6838 u64 64),Z2194,Z2194⟩⟩,⟨⟨(R u1 Z195 1),Z3570,Z7715,(R u1 Z195 1)⟩,⟨Z934,Z4968,Z934,Z934⟩,⟨(R u93 Z1489 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z348 u103 103),Z3854,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1134,(R Z5157 u103 103),Z1134,Z1134⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6218,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z502,Z4386,Z502,Z502⟩,⟨Z1218,(R Z5329 u84 84),Z1218,Z1218⟩,⟨(R Z1971 u104 104),Z6578,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 (R u40 Z2850 40) 56),(R (R Z7477 u16 16) u80 80),(R u56 (R u40 Z2850 40) 56),(R u56 (R u40 Z2850 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7599,(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4824 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,(R Z5560 u103 103),Z1407,Z1407⟩,⟨Z2237,(R (R Z6939 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z269,Z3619,Z7776,Z269⟩,⟨Z991,Z5007,Z991,Z991⟩,⟨(R u93 Z1529 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2393 45),Z7235,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z380,(R (R Z4043 u62 62) u126 126),Z380,Z380⟩,⟨Z1155,(R (R Z5200 u84 84) u103 103),Z1155,Z1155⟩,⟨Z1763,(R (R Z6298 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z524,(R Z4589 u103 103),Z524,Z524⟩,⟨(R u29 Z1260 29),(R Z5364 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2039 40),Z6758,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u60 Z2962 60),Z7494,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,Z7641,(R u1 Z103 1)⟩,⟨Z722,(R (R Z4874 u62 62) u126 126),Z722,Z722⟩,⟨Z1425,(R Z5625 u103 103),Z1425,Z1425⟩,⟨(R Z2264 u36 36),(R Z6958 u64 64),(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨Z291,Z3691,(R Z7847 u64 64),Z291⟩,⟨Z1007,Z5064,Z1007,Z1007⟩,⟨(R u93 Z1590 93),Z6038,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),(R (R Z7300 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4160 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1181,Z5240,Z1181,Z1181⟩,⟨(R u100 Z1858 100),Z6358,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7434 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z551,(R (R Z4685 u62 62) u126 126),Z551,Z551⟩,⟨Z1333,(R Z5403 u84 84),Z1333,Z1333⟩,⟨(R u109 Z2128 109),Z6793,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3049 u124 124),Z7513,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3254 127),Z7548,(R u65 Z20 65)⟩,⟨Z580,(R Z4760 u103 103),Z580,Z580⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨Z2178,Z6820,Z2178,Z2178⟩⟩,⟨⟨(R Z165 u36 36),Z3506,(R Z7681 u64 64),(R Z165 u36 36)⟩,⟨Z883,(R Z4940 u84 84),Z883,Z883⟩,⟨(R u29 Z1469 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z7086,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z321,Z3762,Z321,Z321⟩,⟨Z1117,(R Z5119 u103 103),Z1117,Z1117⟩,⟨Z1650,Z6134,Z1650,Z1650⟩,⟨(R u113 Z2519 113),Z7346,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z486,(R (R Z4284 u84 84) u103 103),Z486,Z486⟩,⟨Z1206,Z5292,Z1206,Z1206⟩,⟨(R u40 Z1936 40),Z6466,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7458 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,Z7575,(R u1 Z38 1)⟩,⟨Z611,(R Z4792 u84 84),Z611,Z611⟩,⟨Z1391,(R (R Z5519 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2209,Z6871,Z2209,Z2209⟩⟩,⟨⟨(R u65 Z232 65),Z3577,Z7720,(R u65 Z232 65)⟩,⟨Z958,Z4979,Z958,Z958⟩,⟨(R u93 Z1494 93),(R (R (R Z5794 u62 62) u103 103) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3861,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1138,(R Z5166 u103 103),Z1138,Z1138⟩,⟨Z1729,Z6237,Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z506,(R (R Z4415 u62 62) u126 126),Z506,Z506⟩,⟨Z1229,(R Z5335 u84 84),Z1229,Z1229⟩,⟨Z1975,Z6658,Z1975,Z1975⟩,⟨(R u56 (R u40 Z2859 40) 56),(R (R Z7481 u16 16) u80 80),(R u56 (R u40 Z2859 40) 56),(R u56 (R u40 Z2859 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,Z7618,(R u65 Z70 65)⟩,⟨Z689,Z4831,Z689,Z689⟩,⟨Z1411,(R (R Z5579 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2241,(R (R Z6944 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z276,Z3635,Z7820,Z276⟩,⟨Z995,(R Z5030 u103 103),Z995,Z995⟩,⟨(R Z1552 u126 126),Z5974,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7246,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z400 u80 80),Z4088,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1166,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1166,Z1166⟩,⟨(R Z1788 u36 36),(R (R Z6314 u16 16) u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2602 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z536,Z4600,Z536,Z536⟩,⟨(R u93 Z1287 93),(R Z5368 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z6780 u16 16) u80 80),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7498,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,Z7648,(R u65 Z117 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4881 u62 62) u103 103) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1429 60),(R (R Z5636 u62 62) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u100 Z2273 100),Z6988,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z295,Z3715,Z295,Z295⟩,⟨Z1042,(R (R Z5071 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6054,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2490 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4183 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1186,Z5249,Z1186,Z1186⟩,⟨(R (R u100 Z1865 100) u104 104),Z6367,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z557,(R (R Z4702 u62 62) u126 126),Z557,Z557⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2145,Z6800,Z2145,Z2145⟩,⟨(R u60 Z3060 60),Z7518,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3260 u125 125) 127),Z7554,(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z4769,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1365,Z5475,Z1365,Z1365⟩,⟨Z2183,Z6825,Z2183,Z2183⟩⟩,⟨⟨(R u100 Z174 100),Z3531,Z7688,(R u100 Z174 100)⟩,⟨Z908,(R Z4945 u84 84),Z908,Z908⟩,⟨(R u29 Z1476 29),(R Z5725 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z7098,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z328,Z3773,Z328,Z328⟩,⟨Z1122,Z5127,Z1122,Z1122⟩,⟨(R Z1656 u80 80),(R (R Z6174 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2525 49),Z7353,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,Z4334,Z492,Z492⟩,⟨(R u56 Z1210 56),(R (R Z5305 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1949,Z6494,Z1949,Z1949⟩,⟨(R u56 Z2797 56),(R (R Z7469 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,Z7581,(R u1 Z42 1)⟩,⟨Z615,Z4800,Z615,Z615⟩,⟨Z1395,(R (R Z5530 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2214,(R (R Z6886 u16 16) u80 80),Z2214,Z2214⟩⟩,⟨⟨Z247,Z3594,Z7724,Z247⟩,⟨Z979,(R (R Z4989 u62 62) u126 126),Z979,Z979⟩,⟨(R u29 Z1501 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u40 Z357 40),Z3868,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1142,(R (R Z5181 u62 62) u126 126),Z1142,Z1142⟩,⟨(R Z1736 u36 36),Z6246,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2557 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z510,(R (R Z4464 u62 62) u126 126),Z510,Z510⟩,⟨(R Z1248 u84 84),(R Z5343 u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u40 Z1984 40),(R (R Z6716 u16 16) u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2921 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R Z7626 u64 64),(R u1 Z89 1)⟩,⟨(R Z695 u16 16),(R (R Z4847 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,Z5599,Z1416,Z1416⟩,⟨Z2246,Z6949,Z2246,Z2246⟩⟩,⟨⟨Z283,Z3642,Z7830,Z283⟩,⟨Z999,(R (R Z5040 u62 62) u126 126),Z999,Z999⟩,⟨(R u29 Z1556 29),Z5990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7277 u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4115 u62 62) u126 126),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1171,(R Z5214 u103 103),Z1171,Z1171⟩,⟨(R u100 Z1801 100),(R (R Z6334 u16 16) u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2612 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z542,(R Z4621 u103 103),Z542,Z542⟩,⟨Z1304,(R Z5384 u84 84),Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z7505,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R Z7659 u64 64),(R u65 Z127 65)⟩,⟨Z768,Z4904,Z768,Z768⟩,⟨(R u60 Z1433 60),Z5657,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2281,(R (R Z7069 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z299,Z3722,Z299,Z299⟩,⟨(R u93 Z1076 93),(R Z5079 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1627 u16 16),Z6074,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z7309,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z465,(R Z4224 u103 103),Z465,Z465⟩,⟨Z1193,Z5259,Z1193,Z1193⟩,⟨(R (R u100 Z1869 100) u104 104),Z6402,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2719 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z561,Z4734,Z561,Z561⟩,⟨Z1345,(R (R Z5429 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2154,(R Z6805 u64 64),Z2154,Z2154⟩,⟨(R u60 Z3067 60),Z7524,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7563 u64 64),(R u65 Z28 65)⟩,⟨Z594,(R Z4776 u103 103),Z594,Z594⟩,⟨Z1381,(R Z5483 u103 103),Z1381,Z1381⟩,⟨Z2187,Z6830,Z2187,Z2187⟩⟩,⟨⟨(R u100 Z182 100),Z3540,Z7701,(R u100 Z182 100)⟩,⟨(R Z930 u84 84),Z4952,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1484 93),Z5733,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z7113,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z334,Z3827,Z334,Z334⟩,⟨Z1128,(R Z5140 u103 103),Z1128,Z1128⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6186,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z7380,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z498,(R (R Z4361 u62 62) u126 126),Z498,Z498⟩,⟨(R u56 Z1214 56),(R Z5316 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1967,(R Z6530 u64 64),Z1967,Z1967⟩,⟨(R u56 Z2841 56),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7586,(R u65 Z62 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4806,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,(R (R Z5540 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2224,(R (R Z6932 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z262,Z3615,Z7738,Z262⟩,⟨(R Z985 u84 84),(R (R Z5000 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1506 29),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z7205,Z2382,Z2382⟩⟩,⟨⟨Z365,Z3994,Z365,Z365⟩,⟨Z1146,(R Z5195 u84 84),Z1146,Z1146⟩,⟨(R u100 Z1753 100),Z6270,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2576 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z517,Z4520,Z517,Z517⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5352 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u40 Z2032 40),Z6736,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2934 113),Z7489,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3427,Z7636,(R u1 Z99 1)⟩,⟨(R Z718 u80 80),Z4854,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z5606 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2254 60),Z6954,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z287,Z3649,(R Z7836 u64 64),Z287⟩,⟨Z1003,(R Z5057 u84 84),Z1003,Z1003⟩,⟨(R u93 Z1580 93),Z6014,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7293 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4134,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1177,(R Z5227 u103 103),Z1177,Z1177⟩,⟨(R u100 Z1848 100),(R (R Z6343 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2616 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z546,(R (R (R Z4644 u62 62) u103 103) u126 126),Z546,Z546⟩,⟨Z1322,(R (R Z5392 u84 84) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3041,Z7509,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z139,Z3489,(R Z7672 u64 64),Z139⟩,⟨(R Z774 u80 80),(R (R Z4919 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1451,Z5674,Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨(R u93 Z1088 93),Z5089,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6102,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z7321,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,(R (R Z4248 u62 62) u126 126),Z472,Z472⟩,⟨Z1198,(R (R Z5266 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u109 Z1905 109),Z6414,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R (R Z7449 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z565,Z4740,Z565,Z565⟩,⟨Z1349,Z5438,Z1349,Z1349⟩,⟨Z2160,Z6811,Z2160,Z2160⟩,⟨(R (R u60 Z3074 60) u64 64),Z7528,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37811 ok37811)
